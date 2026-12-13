/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.PcLowerNonBacktracking

/-!
# 4-cycle-free self-avoiding walk lower bound on the percolation critical probability

A self-avoiding lattice path in `ℤ^d` avoids both immediate backtracking (`(d₀, -d₀)`) and
unit-square 4-cycles (`(d₀, d₁, -d₀, -d₁)` with `d₁ ∉ {d₀, -d₀}`). Grouping a path of length
`3m + 1` into its initial step (`2d` choices) followed by `m` consecutive 3-step continuations,
each 3-step block after `d₀` has at most `(2d - 1) ^ 3 - (2d - 2)` valid continuations.

Consequently:
* `θ_d(p) ≤ (2dp) · (((2d - 1)^3 - (2d - 2)) p^3)^m` for every `m : ℕ`;
* `1 ≤ ((2d - 1)^3 - (2d - 2)) · p_c(d)^3` for every `d ≥ 1`;
* for `d = 3`: `1 ≤ 121 · p_c(3)^3`, hence `20218 / 100000 ≤ p_c(3)` (`> 0.20218`, strictly
  sharpening `1 / 5 = 0.20000` from `PcLowerNonBacktracking`);
* for `d = 2`: `1 ≤ 25 · p_c(2)^3`, hence `34199 / 100000 ≤ p_c(2)`;
* for `d = 4`: `1 ≤ 337 · p_c(4)^3`, hence `14369 / 100000 ≤ p_c(4)`.

## Main results

* `StatMech.Percolation.card_validTriples`: exact count `(2d - 1)^3 - (2d - 2)` of non-backtracking
  4-cycle-free 3-step continuations after a fixed direction `d₀` in `ℤ^d`.
* `StatMech.Percolation.card_saw4Free`: exact count `(2d) · ((2d - 1)^3 - (2d - 2))^m`.
* `StatMech.Percolation.theta_le_saw4Free`: exponential upper bound on `θ_d(p)`.
* `StatMech.Percolation.one_le_saw4Free_mul_pc_cube`: `1 ≤ ((2d - 1)^3 - (2d - 2)) · p_c(d)^3`.
* `StatMech.Percolation.pc_three_ge_20218_div_100000`: certified `0.20218 ≤ p_c(3)`.

## References

* J. M. Hammersley, *Percolation processes: lower bounds for the critical probability*, Ann. Math.
  Statist. 28 (1957), 790–795.
* G. Grimmett, *Percolation*, 2nd ed., Springer, 1999, Chapter 1.
-/

@[expose] public section

open MeasureTheory Set Finset
open scoped NNReal ENNReal

namespace StatMech
namespace Percolation

open StatMech.Lattice

/-! ## A. Reversal and 4-cycle closure identities -/

@[simp]
lemma revDir_revDir {d : ℕ} (dir : Fin d × Bool) : revDir (revDir dir) = dir := by
  rcases dir with ⟨i, b⟩
  simp [revDir]

lemma revDir_ne_self {d : ℕ} (dir : Fin d × Bool) : revDir dir ≠ dir := by
  rcases dir with ⟨i, b⟩
  intro h
  have hb := congrArg Prod.snd h
  cases b <;> simp [revDir] at hb

lemma revDir_injective {d : ℕ} : Function.Injective (revDir (d := d)) := by
  intro a b hab
  have h := congrArg revDir hab
  simpa using h

private lemma coordShift_apply_eq {d : ℕ} (x : Site d) (i : Fin d) (s : ℤ) (j : Fin d) :
    coordShift x i s j = x j + if j = i then s else 0 := by
  by_cases h : j = i <;> simp [coordShift, h]

/-- Taking the four steps `(d₀, d₁, -d₀, -d₁)` returns to the starting site `x`. -/
lemma coordShift_fourCycle {d : ℕ} (x : Site d) (d₀ d₁ : Fin d × Bool) :
    coordShift
      (coordShift
        (coordShift
          (coordShift x d₀.1 (stepSign d₀.2))
          d₁.1 (stepSign d₁.2))
        (revDir d₀).1 (stepSign (revDir d₀).2))
      (revDir d₁).1 (stepSign (revDir d₁).2) = x := by
  rcases d₀ with ⟨i₀, b₀⟩
  rcases d₁ with ⟨i₁, b₁⟩
  funext j
  have hs0 : stepSign (!b₀) = -stepSign b₀ := by cases b₀ <;> rfl
  have hs1 : stepSign (!b₁) = -stepSign b₁ := by cases b₁ <;> rfl
  simp only [revDir, hs0, hs1, coordShift_apply_eq]
  split_ifs <;> ring

/-! ## B. Counting 4-cycle-free 3-step continuations in `ℤ^d` -/

/-- The finite set of non-backtracking 3-step continuations `(d₁, d₂, d₃)` after `d₀`. -/
def nbTriples (d : ℕ) (d₀ : Fin d × Bool) :
    Finset ((Fin d × Bool) × (Fin d × Bool) × (Fin d × Bool)) :=
  Finset.univ.filter fun t =>
    t.1 ≠ revDir d₀ ∧ t.2.1 ≠ revDir t.1 ∧ t.2.2 ≠ revDir t.2.1

/-- The finite set of 3-step continuations after `d₀` that close a unit 4-cycle
`(d₀, d₁, -d₀, -d₁)` without backtracking. -/
def fourCycles (d : ℕ) (d₀ : Fin d × Bool) :
    Finset ((Fin d × Bool) × (Fin d × Bool) × (Fin d × Bool)) :=
  ((Finset.univ.erase d₀).erase (revDir d₀)).image fun d₁ => (d₁, revDir d₀, revDir d₁)

/-- Non-backtracking 3-step continuations after `d₀` that do not close a 4-cycle. -/
def validTriples (d : ℕ) (d₀ : Fin d × Bool) :
    Finset ((Fin d × Bool) × (Fin d × Bool) × (Fin d × Bool)) :=
  nbTriples d d₀ \ fourCycles d d₀

/-- Exact count `(2d - 1)^3` of non-backtracking 3-step continuations. -/
lemma card_nbTriples (d : ℕ) (d₀ : Fin d × Bool) :
    (nbTriples d d₀).card = (2 * d - 1) ^ 3 := by
  let S : Finset (Σ d₁ : Fin d × Bool, Σ _d₂ : Fin d × Bool, Fin d × Bool) :=
    (Finset.univ.erase (revDir d₀)).sigma fun d₁ =>
      (Finset.univ.erase (revDir d₁)).sigma fun d₂ =>
        Finset.univ.erase (revDir d₂)
  have hbij : (nbTriples d d₀).card = S.card := by
    refine Finset.card_bij (fun t _ => ⟨t.1, ⟨t.2.1, t.2.2⟩⟩) ?_ ?_ ?_
    · intro t ht
      simp only [nbTriples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp only [S, Finset.mem_sigma, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨ht.1, ht.2.1, ht.2.2⟩
    · intro t₁ _ t₂ _ heq
      rcases t₁ with ⟨a₁, b₁, c₁⟩
      rcases t₂ with ⟨a₂, b₂, c₂⟩
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      rfl
    · rintro ⟨a, b, c⟩ hmem
      simp only [S, Finset.mem_sigma, Finset.mem_erase, Finset.mem_univ, and_true] at hmem
      exact ⟨(a, b, c), by simp [nbTriples, hmem], rfl⟩
  rw [hbij]
  have herase : ∀ x : Fin d × Bool, (Finset.univ.erase x).card = 2 * d - 1 := by
    intro x
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  simp only [S, Finset.card_sigma, herase, Finset.sum_const, smul_eq_mul]
  ring

lemma fourCycles_subset_nbTriples (d : ℕ) (d₀ : Fin d × Bool) :
    fourCycles d d₀ ⊆ nbTriples d d₀ := by
  intro t ht
  rcases Finset.mem_image.mp ht with ⟨d₁, hd₁, rfl⟩
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hd₁
  simp only [nbTriples, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hd₁.1, ?_, ?_⟩
  · intro heq
    exact hd₁.2 (revDir_injective heq).symm
  · intro heq
    rw [revDir_revDir] at heq
    have h := congrArg revDir heq
    rw [revDir_revDir] at h
    exact hd₁.1 h

lemma card_fourCycles (d : ℕ) (d₀ : Fin d × Bool) :
    (fourCycles d d₀).card = 2 * d - 2 := by
  rw [fourCycles, Finset.card_image_of_injective]
  · have hmem1 : revDir d₀ ∈ (Finset.univ : Finset (Fin d × Bool)).erase d₀ :=
      Finset.mem_erase.mpr ⟨revDir_ne_self d₀, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hmem1, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  · intro a b hab
    exact (Prod.mk.inj hab).1

/-- Exact count `(2d - 1)^3 - (2d - 2)` of non-backtracking 4-cycle-free 3-step continuations. -/
theorem card_validTriples (d : ℕ) (d₀ : Fin d × Bool) :
    (validTriples d d₀).card = (2 * d - 1) ^ 3 - (2 * d - 2) := by
  rw [validTriples, Finset.card_sdiff_of_subset (fourCycles_subset_nbTriples d d₀),
    card_nbTriples, card_fourCycles]

lemma mem_validTriples_iff {d : ℕ} {d₀ : Fin d × Bool}
    {t : (Fin d × Bool) × (Fin d × Bool) × (Fin d × Bool)} :
    t ∈ validTriples d d₀ ↔
      t.1 ≠ revDir d₀ ∧ t.2.1 ≠ revDir t.1 ∧ t.2.2 ≠ revDir t.2.1 ∧
        ¬ (t.2.1 = revDir d₀ ∧ t.2.2 = revDir t.1) := by
  simp only [validTriples, Finset.mem_sdiff, nbTriples, Finset.mem_filter, Finset.mem_univ,
    true_and, fourCycles, Finset.mem_image, Finset.mem_erase, and_true]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, hnot⟩
    refine ⟨h1, h2, h3, ?_⟩
    rintro ⟨h20, h31⟩
    apply hnot
    refine ⟨t.1, ⟨h1, ?_⟩, ?_⟩
    · intro hd10
      rw [hd10] at h2
      exact h2 h20
    · exact Prod.ext rfl (Prod.ext h20.symm h31.symm)
  · rintro ⟨h1, h2, h3, hnot⟩
    refine ⟨⟨h1, h2, h3⟩, ?_⟩
    rintro ⟨d₁, _, heq⟩
    rcases t with ⟨a, b, c⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    exact hnot ⟨rfl, rfl⟩

/-! ## C. Block-wise 4-cycle-free words of length `3m + 1` -/

/-- Direction words of length `3m + 1` in `ℤ^d` whose `m` consecutive 3-step blocks are all
non-backtracking and 4-cycle-free. -/
def saw4Free (d m : ℕ) : Finset (Fin (3 * m + 1) → Fin d × Bool) :=
  Finset.univ.filter fun w =>
    ∀ j : Fin m,
      (w ⟨3 * j.1 + 1, by omega⟩, w ⟨3 * j.1 + 2, by omega⟩, w ⟨3 * j.1 + 3, by omega⟩) ∈
        validTriples d (w ⟨3 * j.1, by omega⟩)

/-- Exact count of block-wise 4-cycle-free length-`(3m + 1)` words in `ℤ^d`. -/
theorem card_saw4Free (d m : ℕ) :
    (saw4Free d m).card = (2 * d) * ((2 * d - 1) ^ 3 - (2 * d - 2)) ^ m := by
  induction m with
  | zero =>
    have huniv : saw4Free d 0 = Finset.univ := by
      ext w
      simp only [saw4Free, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro j
      exact Fin.elim0 j
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Fintype.card_fin]
    ring
  | succ m ih =>
    let T : Finset (Σ _u : Fin (3 * m + 1) → Fin d × Bool,
        (Fin d × Bool) × (Fin d × Bool) × (Fin d × Bool)) :=
      (saw4Free d m).sigma fun u => validTriples d (u (Fin.last (3 * m)))
    let splitWord : (Fin (3 * (m + 1) + 1) → Fin d × Bool) →
        Σ _u : Fin (3 * m + 1) → Fin d × Bool,
          (Fin d × Bool) × (Fin d × Bool) × (Fin d × Bool) := fun w =>
      ⟨fun i => w ⟨i.1, by omega⟩,
        (w ⟨3 * m + 1, by omega⟩, w ⟨3 * m + 2, by omega⟩, w ⟨3 * m + 3, by omega⟩)⟩
    have hbij : (saw4Free d (m + 1)).card = T.card := by
      refine Finset.card_bij (fun w _ => splitWord w) ?_ ?_ ?_
      · intro w hw
        simp only [saw4Free, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        simp only [T, splitWord, Finset.mem_sigma, saw4Free, Finset.mem_filter, Finset.mem_univ,
          true_and]
        refine ⟨fun j => hw ⟨j.1, by omega⟩, ?_⟩
        simpa [Fin.last] using hw ⟨m, by omega⟩
      · intro w₁ _ w₂ _ heq
        have hpref : (fun i : Fin (3 * m + 1) => w₁ ⟨i.1, by omega⟩) =
            (fun i : Fin (3 * m + 1) => w₂ ⟨i.1, by omega⟩) := by
          simpa [splitWord] using congrArg Sigma.fst heq
        have htail : (w₁ ⟨3 * m + 1, by omega⟩, w₁ ⟨3 * m + 2, by omega⟩,
            w₁ ⟨3 * m + 3, by omega⟩) =
            (w₂ ⟨3 * m + 1, by omega⟩, w₂ ⟨3 * m + 2, by omega⟩,
            w₂ ⟨3 * m + 3, by omega⟩) := by
          simpa [splitWord] using congrArg Sigma.snd heq
        rcases Prod.mk.inj htail with ⟨ht1, htail2⟩
        rcases Prod.mk.inj htail2 with ⟨ht2, ht3⟩
        funext i
        by_cases hi : i.1 < 3 * m + 1
        · exact congrFun hpref ⟨i.1, hi⟩
        · have hcases : i.1 = 3 * m + 1 ∨ i.1 = 3 * m + 2 ∨ i.1 = 3 * m + 3 := by omega
          rcases hcases with h1 | h2 | h3
          · convert ht1 using 2 <;> exact Fin.ext h1
          · convert ht2 using 2 <;> exact Fin.ext h2
          · convert ht3 using 2 <;> exact Fin.ext h3
      · rintro ⟨u, a, b, c⟩ hp
        simp only [T, Finset.mem_sigma, saw4Free, Finset.mem_filter, Finset.mem_univ, true_and]
          at hp
        let w : Fin (3 * (m + 1) + 1) → Fin d × Bool := fun i =>
          if h : i.1 < 3 * m + 1 then u ⟨i.1, h⟩
          else if i.1 = 3 * m + 1 then a
          else if i.1 = 3 * m + 2 then b
          else c
        refine ⟨w, ?_, ?_⟩
        · simp only [saw4Free, Finset.mem_filter, Finset.mem_univ, true_and]
          intro j
          by_cases hjm : j.1 < m
          · have h0 : 3 * j.1 < 3 * m + 1 := by omega
            have h1 : 3 * j.1 + 1 < 3 * m + 1 := by omega
            have h2 : 3 * j.1 + 2 < 3 * m + 1 := by omega
            have h3 : 3 * j.1 + 3 < 3 * m + 1 := by omega
            simp only [w, h0, h1, h2, h3, ↓reduceDIte]
            exact hp.1 ⟨j.1, hjm⟩
          · have hj : j.1 = m := by omega
            have h0 : 3 * j.1 < 3 * m + 1 := by omega
            have hlast : (⟨3 * j.1, h0⟩ : Fin (3 * m + 1)) = Fin.last (3 * m) := by
              ext; simp [Fin.last, hj]
            simp only [w, h0, ↓reduceDIte, hlast]
            have h1 : ¬ (3 * j.1 + 1 < 3 * m + 1) := by omega
            have h2 : ¬ (3 * j.1 + 2 < 3 * m + 1) := by omega
            have h3 : ¬ (3 * j.1 + 3 < 3 * m + 1) := by omega
            have he1 : 3 * j.1 + 1 = 3 * m + 1 := by omega
            have he2 : 3 * j.1 + 2 = 3 * m + 2 := by omega
            have he21 : 3 * j.1 + 2 ≠ 3 * m + 1 := by omega
            have he31 : 3 * j.1 + 3 ≠ 3 * m + 1 := by omega
            have he32 : 3 * j.1 + 3 ≠ 3 * m + 2 := by omega
            rw [dite_eq_right h1, ite_eq_left he1, dite_eq_right h2, ite_eq_right he21,
              ite_eq_left he2, dite_eq_right h3, ite_eq_right he31, ite_eq_right he32]
            exact hp.2
        · apply Sigma.ext
          · funext i
            dsimp only [splitWord, w]
            rw [dite_eq_left i.isLt]
          · apply heq_of_eq
            simp [splitWord, w]
    rw [hbij]
    simp only [T, Finset.card_sigma, card_validTriples, Finset.sum_const, smul_eq_mul, ih]
    ring

/-- Every self-avoiding path of length `3m + 1` belongs to `saw4Free d m`. -/
lemma mem_saw4Free_of_goodWord {d m : ℕ} (hd : 0 < d)
    (w : Fin (3 * m + 1) → Fin d × Bool)
    (hg : goodWord (fun k => if hk : k < 3 * m + 1 then w ⟨k, hk⟩ else (⟨0, hd⟩, false))
      (3 * m + 1)) :
    w ∈ saw4Free d m := by
  let ext : ℕ → Fin d × Bool :=
    fun k => if hk : k < 3 * m + 1 then w ⟨k, hk⟩ else (⟨0, hd⟩, false)
  have hnb : ∀ k (hk : k + 1 < 3 * m + 1), w ⟨k + 1, hk⟩ ≠ revDir (w ⟨k, by omega⟩) := by
    intro k hk hback
    have hv : vertOf ext (k + 2) = vertOf ext k := by
      rw [vertOf_succ, vertOf_succ]
      have he1 : ext (k + 1) = revDir (w ⟨k, by omega⟩) := by
        simp only [ext, dite_eq_left hk, hback]
      have he0 : ext k = w ⟨k, by omega⟩ := by
        simp only [ext, dite_eq_left (by omega : k < 3 * m + 1)]
      rw [he1, he0]
      exact coordShift_revDir (vertOf ext k) (w ⟨k, by omega⟩)
    have hmem0 : k ∈ ((Finset.range (3 * m + 2) : Finset ℕ) : Set ℕ) := by
      simp only [Finset.coe_range, Set.mem_Iio]; omega
    have hmem2 : k + 2 ∈ ((Finset.range (3 * m + 2) : Finset ℕ) : Set ℕ) := by
      simp only [Finset.coe_range, Set.mem_Iio]; omega
    have heq : k + 2 = k := hg hmem2 hmem0 hv
    omega
  simp only [saw4Free, Finset.mem_filter, Finset.mem_univ, true_and]
  intro j
  rw [mem_validTriples_iff]
  refine ⟨hnb (3 * j.1) (by omega), hnb (3 * j.1 + 1) (by omega), hnb (3 * j.1 + 2) (by omega), ?_⟩
  rintro ⟨h20, h31⟩
  dsimp only at h20 h31
  have hv : vertOf ext (3 * j.1 + 4) = vertOf ext (3 * j.1) := by
    rw [vertOf_succ, vertOf_succ, vertOf_succ, vertOf_succ]
    have he0 : ext (3 * j.1) = w ⟨3 * j.1, by omega⟩ := by
      simp only [ext, dite_eq_left (by omega : 3 * j.1 < 3 * m + 1)]
    have he1 : ext (3 * j.1 + 1) = w ⟨3 * j.1 + 1, by omega⟩ := by
      simp only [ext, dite_eq_left (by omega : 3 * j.1 + 1 < 3 * m + 1)]
    have he2 : ext (3 * j.1 + 2) = revDir (w ⟨3 * j.1, by omega⟩) := by
      simp only [ext, dite_eq_left (by omega : 3 * j.1 + 2 < 3 * m + 1), h20]
    have he3 : ext (3 * j.1 + 3) = revDir (w ⟨3 * j.1 + 1, by omega⟩) := by
      simp only [ext, dite_eq_left (by omega : 3 * j.1 + 3 < 3 * m + 1), h31]
    rw [he3, he2, he1, he0]
    exact coordShift_fourCycle (vertOf ext (3 * j.1))
      (w ⟨3 * j.1, by omega⟩) (w ⟨3 * j.1 + 1, by omega⟩)
  have hmem0 : 3 * j.1 ∈ ((Finset.range (3 * m + 2) : Finset ℕ) : Set ℕ) := by
    simp only [Finset.coe_range, Set.mem_Iio]; omega
  have hmem4 : 3 * j.1 + 4 ∈ ((Finset.range (3 * m + 2) : Finset ℕ) : Set ℕ) := by
    simp only [Finset.coe_range, Set.mem_Iio]; omega
  have heq : 3 * j.1 + 4 = 3 * j.1 := hg hmem4 hmem0 hv
  omega

/-! ## D. Exponential bound on `θ_d(p)` and sharpened lower bounds on `p_c(d)` -/

/-- Branching factor `(2d - 1)^3 - (2d - 2)` per 3-step block in `ℤ^d`. -/
def saw4Branch (d : ℕ) : ℕ := (2 * d - 1) ^ 3 - (2 * d - 2)

/-- 4-cycle-free union bound for the percolation event on `ℤ^d`. -/
theorem measure_percolationEvent_le_saw4Free {d : ℕ} (hd : 0 < d)
    (p : ℝ≥0) (hp : p ≤ 1) (m : ℕ) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) p hp) (percolationEvent d) ≤
      ((2 * d : ℝ≥0) * p) * ((saw4Branch d : ℝ≥0) * p ^ 3) ^ m := by
  classical
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  set ext : (Fin (3 * m + 1) → Fin d × Bool) → (ℕ → Fin d × Bool) :=
    fun w k => if hk : k < 3 * m + 1 then w ⟨k, hk⟩ else (⟨0, hd⟩, false) with hext
  set S : Finset (Fin (3 * m + 1) → Fin d × Bool) :=
    (Finset.univ : Finset (Fin (3 * m + 1) → Fin d × Bool)).filter
      (fun w => goodWord (ext w) (3 * m + 1))
  have hsubset : percolationEvent d ⊆ ⋃ w ∈ S, wordEvent (ext w) (3 * m + 1) := by
    refine (percolationEvent_subset_iUnion_wordEvent hd (3 * m + 1)).trans ?_
    refine Set.iUnion_subset fun g => Set.iUnion_subset fun hg => ?_
    set w : Fin (3 * m + 1) → Fin d × Bool := fun i => g i.1 with hw
    have hvert : ∀ j ≤ 3 * m + 1, vertOf g j = vertOf (ext w) j := by
      intro j hj
      induction j with
      | zero => rfl
      | succ k ih =>
        have hk : k < 3 * m + 1 := by omega
        rw [vertOf_succ, vertOf_succ, ih (by omega)]
        congr 1 <;> simp only [hext, dite_eq_left hk, hw]
    have hgood' : goodWord (ext w) (3 * m + 1) := by
      intro a ha b hb hab
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      rw [← hvert a (by omega), ← hvert b (by omega)] at hab
      exact hg (by simp only [Finset.coe_range, Set.mem_Iio]; omega)
        (by simp only [Finset.coe_range, Set.mem_Iio]; omega) hab
    have hwe : wordEvent g (3 * m + 1) = wordEvent (ext w) (3 * m + 1) := by
      apply Set.ext
      intro ω
      simp only [wordEvent, Set.mem_ofPred_eq, Finset.mem_range]
      have hedge : ∀ k < 3 * m + 1, edgeOf g k = edgeOf (ext w) k := by
        intro k hk
        unfold edgeOf
        rw [hvert k (by omega), hvert (k + 1) (by omega)]
      constructor
      · intro h k hk; rw [← hedge k hk]; exact h k hk
      · intro h k hk; rw [hedge k hk]; exact h k hk
    rw [hwe]
    exact Set.subset_iUnion₂_of_subset w (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgood'⟩)
      (le_refl _)
  have hSsub : S ⊆ saw4Free d m := fun w hw =>
    mem_saw4Free_of_goodWord hd w (Finset.mem_filter.1 hw).2
  calc μ (percolationEvent d)
      ≤ ∑ w ∈ S, μ (wordEvent (ext w) (3 * m + 1)) :=
        le_trans (measure_mono hsubset) (measure_biUnion_finset_le _ _)
    _ = ∑ _w ∈ S, (p : ℝ≥0∞) ^ (3 * m + 1) :=
        Finset.sum_congr rfl fun w hw =>
          wordEvent_prob_good p hp _ (3 * m + 1) (Finset.mem_filter.1 hw).2
    _ = (S.card : ℝ≥0∞) * (p : ℝ≥0∞) ^ (3 * m + 1) := by
        rw [Finset.sum_const]; ring
    _ ≤ ((saw4Free d m).card : ℝ≥0∞) * (p : ℝ≥0∞) ^ (3 * m + 1) := by
        gcongr
    _ = ((2 * d : ℝ≥0) * p) * ((saw4Branch d : ℝ≥0) * p ^ 3) ^ m := by
        rw [card_saw4Free]
        change (((2 * d) * (saw4Branch d) ^ m : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞) ^ (3 * m + 1) = _
        push_cast
        rw [pow_succ, pow_mul, mul_pow]
        ring

/-- 4-cycle-free upper bound on the percolation probability `θ_d(p)`. -/
theorem theta_le_saw4Free {d : ℕ} (hd : 0 < d) (p : ℝ≥0) (hp : p ≤ 1) (m : ℕ) :
    theta d p hp ≤ ((2 * d : ℝ≥0) * p : ℝ) * (((saw4Branch d : ℝ≥0) * p ^ 3 : ℝ) ^ m) := by
  rw [theta, Measure.real]
  set rhs : ℝ≥0 := ((2 * d : ℝ≥0) * p) * ((saw4Branch d : ℝ≥0) * p ^ 3) ^ m
  have hrhs : ((2 * d : ℝ≥0) * p : ℝ) * (((saw4Branch d : ℝ≥0) * p ^ 3 : ℝ) ^ m) =
      ((rhs : ℝ≥0∞)).toReal := by
    rw [ENNReal.coe_toReal]
    simp [rhs]
  rw [hrhs]
  apply ENNReal.toReal_mono ENNReal.coe_ne_top
  simpa [rhs] using measure_percolationEvent_le_saw4Free hd p hp m

/-- Subcriticality whenever `saw4Branch d * p^3 < 1`. -/
theorem theta_eq_zero_of_saw4Branch_mul_cube_lt {d : ℕ} (hd : 0 < d) (p : ℝ≥0) (hp : p ≤ 1)
    (hsmall : ((saw4Branch d : ℝ≥0) * p ^ 3 : ℝ) < 1) : theta d p hp = 0 := by
  have hbase_nonneg : (0 : ℝ) ≤ ((saw4Branch d : ℝ≥0) * p ^ 3 : ℝ) := by positivity
  have htend :
      Filter.Tendsto
        (fun m => ((2 * d : ℝ≥0) * p : ℝ) * (((saw4Branch d : ℝ≥0) * p ^ 3 : ℝ) ^ m))
        Filter.atTop (nhds 0) := by
    simpa [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hbase_nonneg hsmall).const_mul ((2 * d : ℝ≥0) * p : ℝ)
  have hle : theta d p hp ≤ 0 :=
    ge_of_tendsto htend (Filter.Eventually.of_forall (fun m => theta_le_saw4Free hd p hp m))
  exact le_antisymm hle (theta_nonneg d p hp)

/-- Any `q ≤ 1` with `saw4Branch d * q^3 < 1` satisfies `q ≤ p_c(d)`. -/
theorem le_pc_of_saw4Branch_mul_cube_lt {d : ℕ} (hd : 0 < d) (q : ℝ≥0) (hq1 : q ≤ 1)
    (hsmall : ((saw4Branch d : ℝ≥0) * q ^ 3 : ℝ) < 1) : q ≤ pc d :=
  le_pc_of_mem_subcriticalSet ⟨hq1, theta_eq_zero_of_saw4Branch_mul_cube_lt hd q hq1 hsmall⟩

/-- **4-cycle-free cubic lower bound on `p_c(d)`:** for all `d ≥ 1`,
`1 ≤ ((2d - 1)^3 - (2d - 2)) · p_c(d)^3`. -/
theorem one_le_saw4Branch_mul_pc_cube {d : ℕ} (hd : 0 < d) :
    (1 : ℝ) ≤ (saw4Branch d : ℝ) * (pc d : ℝ) ^ 3 := by
  by_contra hlt
  push Not at hlt
  have h1N : 1 ≤ saw4Branch d := by
    unfold saw4Branch
    cases d with
    | zero => omega
    | succ d' =>
      have hsub1 : 2 * (d' + 1) - 1 = 2 * d' + 1 := by omega
      have hsub2 : 2 * (d' + 1) - 2 = 2 * d' := by omega
      rw [hsub1, hsub2]
      have hge : 2 * d' + 1 ≤ (2 * d' + 1) ^ 3 := by
        have hsq : 1 ≤ (2 * d' + 1) ^ 2 := by nlinarith
        nlinarith
      omega
  have hB1 : (1 : ℝ) ≤ (saw4Branch d : ℝ) := by exact_mod_cast h1N
  have hpc_lt_one : (pc d : ℝ) < 1 := by
    by_contra hge
    push Not at hge
    have hcu : (1 : ℝ) ≤ (pc d : ℝ) ^ 3 := one_le_pow₀ hge
    nlinarith
  -- Choose `q > pc d` still satisfying `q ≤ 1` and `saw4Branch d * q^3 < 1`
  have hcont : Continuous fun x : ℝ => (saw4Branch d : ℝ) * x ^ 3 := by fun_prop
  have hopen : IsOpen {x : ℝ | (saw4Branch d : ℝ) * x ^ 3 < 1} :=
    isOpen_lt hcont continuous_const
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hopen (pc d : ℝ) hlt
  let δ : ℝ := min (ε / 2) ((1 - (pc d : ℝ)) / 2)
  have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
  let qR : ℝ := (pc d : ℝ) + δ
  have hqR_nonneg : 0 ≤ qR := by linarith [(pc d).coe_nonneg]
  let q : ℝ≥0 := ⟨qR, hqR_nonneg⟩
  have hq1 : q ≤ 1 := by
    change qR ≤ 1
    have hδle : δ ≤ (1 - (pc d : ℝ)) / 2 := min_le_right _ _
    linarith
  have hqsmall : ((saw4Branch d : ℝ≥0) * q ^ 3 : ℝ) < 1 := by
    have hdist : dist qR (pc d : ℝ) < ε := by
      rw [Real.dist_eq]
      have hsub : qR - (pc d : ℝ) = δ := by simp [qR]
      rw [hsub, abs_of_pos hδpos]
      have hδle : δ ≤ ε / 2 := min_le_left _ _
      linarith
    have hq_val : (q : ℝ) = qR := rfl
    rw [NNReal.coe_natCast, hq_val]
    exact hball hdist
  have hqle : q ≤ pc d := le_pc_of_saw4Branch_mul_cube_lt hd q hq1 hqsmall
  have hqleR : qR ≤ (pc d : ℝ) := hqle
  linarith

/-- Certified cubic lower bound for 3D bond percolation: `1 ≤ 121 · p_c(3)^3`. -/
theorem one_le_121_mul_pc_three_cube : (1 : ℝ) ≤ 121 * (pc 3 : ℝ) ^ 3 := by
  have h := one_le_saw4Branch_mul_pc_cube (d := 3) (by omega)
  have hB : saw4Branch 3 = 121 := by decide
  rw [hB] at h
  norm_num at h ⊢
  exact h

/-- Certified rational lower bound for 3D bond percolation: `0.20218 ≤ p_c(3)`
(strictly sharpening `1 / 5 = 0.20000` from `one_fifth_le_pc_three`). -/
theorem pc_three_ge_20218_div_100000 : ((20218 : ℝ≥0) / 100000) ≤ pc 3 := by
  apply le_pc_of_saw4Branch_mul_cube_lt (d := 3) (by omega) _
    (NNReal.coe_le_coe.mp (by norm_num))
  have hB : saw4Branch 3 = 121 := by decide
  rw [hB]
  norm_num

/-- Certified rational lower bound for 2D bond percolation: `0.34199 ≤ p_c(2)`
(strictly sharpening `1 / 3 = 0.33333` from `one_div_two_mul_sub_one_le_pc`). -/
theorem pc_two_ge_34199_div_100000 : ((34199 : ℝ≥0) / 100000) ≤ pc 2 := by
  apply le_pc_of_saw4Branch_mul_cube_lt (d := 2) (by omega) _
    (NNReal.coe_le_coe.mp (by norm_num))
  have hB : saw4Branch 2 = 25 := by decide
  rw [hB]
  norm_num

/-- Certified rational lower bound for 4D bond percolation: `0.14369 ≤ p_c(4)`
(strictly sharpening `1 / 7 = 0.14285` from `one_div_two_mul_sub_one_le_pc`). -/
theorem pc_four_ge_14369_div_100000 : ((14369 : ℝ≥0) / 100000) ≤ pc 4 := by
  apply le_pc_of_saw4Branch_mul_cube_lt (d := 4) (by omega) _
    (NNReal.coe_le_coe.mp (by norm_num))
  have hB : saw4Branch 4 = 337 := by decide
  rw [hB]
  norm_num

end Percolation
end StatMech
