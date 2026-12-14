/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Filter
public import MathlibExt.Combinatorics.Additive.GDifferenceBases
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic
import MathlibExt.Combinatorics.GDifferenceBasesExistsBoundedDiffSetCardDivSqrtTendsto

/-!
# Singer product construction and upper-bound asymptotics for `g`-difference sets

Proves the three remaining results from Schmutz and Tait (2025) in
`WantedExt.Combinatorics.GDifferenceBasesWanted`:

1. `singer_product_diffBasis` (Lemma 4): lifting a `g`-difference basis for `[1, v]` by a Singer
   difference set modulo `q^2 + q + 1` gives a `g`-difference basis for `[1, (q^2 + q + 1) v]`.
2. `boundedDiffSetNumber_le_one_add_mul_sqrt` (Proposition 1): for `g ≥ 1` and `ε > 0`,
   eventually `α_g(n) ≤ (1 + ε) √(g n)`, via Erdős–Turán sliding-window Cauchy–Schwarz.
3. `tendsto_boundedDiffSetNumber_div_sqrt` (Theorem 3): `α_g(n) / √(g n) → 1`.

## References

* Eric Schmutz and Michael Tait, *Cardinalities of g-Difference Sets*, INTEGERS 25 (2025),
  Article A77, Lemma 4, Proposition 1, and Theorem 3.
-/

set_option autoImplicit false

namespace MetaMathlibExt

open Filter Topology

@[expose] public section

private theorem le_subRepCount_zero_of_one {B : Finset ℤ} {g : ℕ} (h : g ≤ subRepCount B 1) :
    g ≤ subRepCount B 0 := by
  rw [subRepCount_zero]
  refine h.trans (Finset.card_le_card_of_injOn Prod.snd ?_ ?_)
  · intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  · intro p hp r hr he
    have hp' := (Finset.mem_filter.mp hp).2
    have hr' := (Finset.mem_filter.mp hr).2
    exact Prod.ext (by omega) he

/-- **Singer product construction of difference bases.** Let $g, q, v \in \mathbb{N}$ and
$m = q^2 + q + 1$. Let $a_0, \dots, a_q$ be integers in $\{1, \dots, m\}$ such that every
$r \in \{1, \dots, m - 1\}$ is congruent modulo $m$ to $a_i - a_j$ for exactly one ordered pair
$(i, j)$ with $i \ne j$ (a Singer difference set modulo $m$). Let $B$ be a finite set of
integers such that every $x \in \{1, \dots, v\}$ equals $b - b'$ for at least $g$ ordered pairs
$(b, b') \in B \times B$. Then, with $F = \{a_i + mb : 0 \le i \le q,\ b \in B\}$, every
$s \in \{1, \dots, mv\}$ equals $f - f'$ for at least $g$ ordered pairs $(f, f') \in F \times F$.

All $q + 1$ Singer elements are used; the paper prints $1 \le i \le q$, for which the statement
fails.

Source: Eric Schmutz and Michael Tait, *Cardinalities of g-Difference Sets*, INTEGERS 25
(2025), Article A77, Lemma 4 (`integers-2025-A77-lem-4`). -/
public theorem singer_product_diffBasis (g q v : ℕ) (a : Fin (q + 1) → ℤ)
    (ha : ∀ i, a i ∈ Finset.Icc (1 : ℤ) (q ^ 2 + q + 1))
    (hsinger : ∀ r ∈ Finset.Icc (1 : ℤ) (q ^ 2 + q),
      ∃! ij : Fin (q + 1) × Fin (q + 1),
        ij.1 ≠ ij.2 ∧ a ij.1 - a ij.2 ≡ r [ZMOD (q ^ 2 + q + 1 : ℤ)])
    (B : Finset ℤ) (hB : ∀ x ∈ Finset.Icc (1 : ℤ) v, g ≤ subRepCount B x) :
    ∀ s ∈ Finset.Icc (1 : ℤ) ((q ^ 2 + q + 1) * v),
      g ≤ subRepCount
        ((Finset.univ ×ˢ B).image fun ib : Fin (q + 1) × ℤ =>
          a ib.1 + (q ^ 2 + q + 1) * ib.2) s := by
  intro s hs
  set m : ℤ := (q : ℤ) ^ 2 + (q : ℤ) + 1
  have hm_pos : 0 < m := by dsimp only [m]; positivity
  obtain ⟨hs1, hsmv⟩ := Finset.mem_Icc.mp hs
  have hv_pos : 1 ≤ v := by
    by_contra hv0
    have hvz : v = 0 := by omega
    subst hvz
    simp only [Nat.cast_zero, mul_zero] at hsmv
    omega
  have hB0 : g ≤ subRepCount B 0 :=
    le_subRepCount_zero_of_one (hB 1 (Finset.mem_Icc.mpr ⟨le_rfl, by exact_mod_cast hv_pos⟩))
  obtain ⟨i, j, hij_mod⟩ : ∃ i j : Fin (q + 1), a i - a j ≡ s [ZMOD m] := by
    by_cases hr0 : s % m = 0
    · refine ⟨0, 0, ?_⟩
      rw [sub_self]
      exact Int.modEq_iff_dvd.mpr (by rw [sub_zero]; exact Int.dvd_of_emod_eq_zero hr0)
    · have hr_lo : 1 ≤ s % m := by
        have h0 := Int.emod_nonneg s hm_pos.ne'
        omega
      have hr_hi : s % m ≤ (q : ℤ) ^ 2 + (q : ℤ) := by
        have hlt : s % m < m := Int.emod_lt_of_pos s hm_pos
        have hmeq : m = (q : ℤ) ^ 2 + (q : ℤ) + 1 := rfl
        omega
      obtain ⟨⟨i, j⟩, ⟨_, hmod⟩, _⟩ := hsinger (s % m) (Finset.mem_Icc.mpr ⟨hr_lo, hr_hi⟩)
      exact ⟨i, j, hmod.trans (Int.mod_modEq s m)⟩
  obtain ⟨t, ht_eq⟩ : ∃ t : ℤ, s - (a i - a j) = m * t := Int.modEq_iff_dvd.mp hij_mod
  have hai := Finset.mem_Icc.mp (ha i)
  have haj := Finset.mem_Icc.mp (ha j)
  have ht0 : 0 ≤ t := by
    by_contra! h
    have hmul : m * t ≤ m * (-1) := mul_le_mul_of_nonneg_left (by omega) hm_pos.le
    omega
  have htv : t ≤ v := by
    by_contra! h
    have hmul : m * ((v : ℤ) + 1) ≤ m * t := mul_le_mul_of_nonneg_left (by omega) hm_pos.le
    rw [mul_add, mul_one] at hmul
    omega
  have hBt : g ≤ subRepCount B t := by
    rcases ht0.eq_or_lt with rfl | ht_pos
    · exact hB0
    · exact hB t (Finset.mem_Icc.mpr ⟨by omega, htv⟩)
  refine hBt.trans ?_
  let F := (Finset.univ ×ˢ B).image fun ib : Fin (q + 1) × ℤ => a ib.1 + m * ib.2
  change subRepCount B t ≤ subRepCount F s
  apply Finset.card_le_card_of_injOn (fun p : ℤ × ℤ => (a i + m * p.1, a j + m * p.2))
  · intro p hp
    obtain ⟨hpB, hpt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpB
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_image_of_mem _ (Finset.mk_mem_product (Finset.mem_univ i) hp1)
    · exact Finset.mem_image_of_mem _ (Finset.mk_mem_product (Finset.mem_univ j) hp2)
    · change a i + m * p.1 - (a j + m * p.2) = s
      have hdiff : a i + m * p.1 - (a j + m * p.2) = a i - a j + m * (p.1 - p.2) := by ring
      rw [hdiff, hpt, ← ht_eq]
      ring
  · intro p _ r _ h
    have h1 := mul_left_cancel₀ hm_pos.ne' (add_left_cancel (congrArg Prod.fst h))
    have h2 := mul_left_cancel₀ hm_pos.ne' (add_left_cancel (congrArg Prod.snd h))
    exact Prod.ext h1 h2

private theorem sum_abs_sub_weight (L : ℕ) (hL : 1 ≤ L) :
    (∑ d ∈ (Finset.Icc (-((L : ℤ) - 1)) ((L : ℤ) - 1)).erase 0, (L - d.natAbs)) =
      L * (L - 1) := by
  let pos := Finset.Icc (1 : ℤ) ((L : ℤ) - 1)
  let neg := Finset.Icc (-((L : ℤ) - 1)) (-1 : ℤ)
  have hdisj : Disjoint neg pos := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_Icc.mp hx1).2
    have h2 := (Finset.mem_Icc.mp hx2).1
    omega
  have hunion : (Finset.Icc (-((L : ℤ) - 1)) ((L : ℤ) - 1)).erase 0 = neg ∪ pos := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, neg, pos]
    omega
  rw [hunion, Finset.sum_union hdisj]
  have hneg : ∑ d ∈ neg, (L - d.natAbs) = ∑ d ∈ pos, (L - d.natAbs) := by
    refine Finset.sum_bij (fun d _ => -d) (fun d hd => ?_) (fun _ _ _ _ h => neg_inj.mp h)
      (fun d hd => ⟨-d, ?_, neg_neg d⟩) (fun d _ => by rw [Int.natAbs_neg])
    · have hd' := Finset.mem_Icc.mp hd
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · have hd' := Finset.mem_Icc.mp hd
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [hneg, ← two_mul]
  have hpos : ∑ d ∈ pos, (L - d.natAbs) = ∑ j ∈ Finset.range L, j := by
    rw [show Finset.range L = Finset.range (L - 1 + 1) by congr 1; omega, Finset.sum_range_succ',
      add_zero]
    refine Finset.sum_bij (fun d _ => L - d.natAbs - 1) (fun d hd => ?_) (fun a ha b hb h => ?_)
      (fun j hj => ⟨((L - 1 - j : ℕ) : ℤ), ?_, ?_⟩) (fun d hd => ?_)
    · have hd' := Finset.mem_Icc.mp hd
      have hda : 1 ≤ d.natAbs ∧ d.natAbs ≤ L - 1 := by omega
      exact Finset.mem_range.mpr (by omega)
    · have ha' := Finset.mem_Icc.mp ha
      have hb' := Finset.mem_Icc.mp hb
      omega
    · have hj' := Finset.mem_range.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · have hj' := Finset.mem_range.mp hj
      rw [Int.natAbs_natCast]
      omega
    · have hd' := Finset.mem_Icc.mp hd
      omega
  rw [hpos, mul_comm, Finset.sum_range_id_mul_two]

private theorem card_le_sliding_window (g n L : ℕ) (hL : 1 ≤ L) (A : Finset ℤ)
    (hA : A ⊆ Finset.Icc (1 : ℤ) n) (hrep : ∀ x : ℤ, x ≠ 0 → subRepCount A x ≤ g) :
    (A.card : ℝ) ≤ ((n : ℝ) + L) / L + Real.sqrt ((g : ℝ) * ((n : ℝ) + L)) := by
  let K : Finset ℤ := Finset.Icc (1 : ℤ) ((n : ℤ) + L)
  let W : ℤ → Finset ℤ := fun k => Finset.Icc (k - (L : ℤ) + 1) k
  let c : ℤ → ℕ := fun k => (A ∩ W k).card
  have hKcard : K.card = n + L := by
    simp only [K, Int.card_Icc]
    omega
  have hsum1 : ∑ k ∈ K, c k = L * A.card := by
    have h1 : ∀ k ∈ K, c k = ∑ a ∈ A, if a ∈ W k then 1 else 0 := fun k _ => by
      simp only [c, Finset.sum_boole, Nat.cast_id]
      congr 1
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ a ∈ A, (∑ k ∈ K, if a ∈ W k then 1 else 0) = L := by
      intro a ha
      have ha' := Finset.mem_Icc.mp (hA ha)
      rw [Finset.sum_boole, Nat.cast_id]
      have hf : K.filter (fun k => a ∈ W k) = Finset.Icc a (a + (L : ℤ) - 1) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc, K, W]
        omega
      rw [hf, Int.card_Icc]
      omega
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum2 : ∑ k ∈ K, c k ^ 2 ≤ L * A.card + g * (L * (L - 1)) := by
    have hsq : ∀ k ∈ K, c k ^ 2 = ∑ p ∈ A ×ˢ A, if p.1 ∈ W k ∧ p.2 ∈ W k then 1 else 0 := by
      intro k _
      rw [sq, ← Finset.card_product]
      simp only [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext ⟨a, b⟩
      simp only [Finset.mem_product, Finset.mem_inter, Finset.mem_filter]
      tauto
    rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
    let D : Finset ℤ := Finset.Icc (-((L : ℤ) - 1)) ((L : ℤ) - 1)
    have hpair_zero : ∀ p ∈ A ×ˢ A, p.1 - p.2 ∉ D →
        (∑ k ∈ K, if p.1 ∈ W k ∧ p.2 ∈ W k then 1 else 0) = 0 := by
      intro p _ hpD
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [ite_eq_right_iff]
      intro hW
      exfalso
      apply hpD
      simp only [W, D, Finset.mem_Icc] at hW ⊢
      omega
    have hsub_sum :
        (∑ p ∈ A ×ˢ A, ∑ k ∈ K, if p.1 ∈ W k ∧ p.2 ∈ W k then 1 else 0) =
          ∑ p ∈ (A ×ˢ A).filter (fun p => p.1 - p.2 ∈ D),
            ∑ k ∈ K, if p.1 ∈ W k ∧ p.2 ∈ W k then 1 else 0 := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp hpnot
      exact hpair_zero p hp (fun hD => hpnot (Finset.mem_filter.mpr ⟨hp, hD⟩))
    rw [hsub_sum]
    have hpair_le : ∀ p ∈ (A ×ˢ A).filter (fun p => p.1 - p.2 ∈ D),
        (∑ k ∈ K, if p.1 ∈ W k ∧ p.2 ∈ W k then 1 else 0) ≤ L - (p.1 - p.2).natAbs := by
      intro p hp
      have hpD := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).2
      rw [Finset.sum_boole, Nat.cast_id]
      have hsub : K.filter (fun k => p.1 ∈ W k ∧ p.2 ∈ W k) ⊆
          Finset.Icc (max p.1 p.2) (min p.1 p.2 + (L : ℤ) - 1) := by
        intro k hk
        have hkW := (Finset.mem_filter.mp hk).2
        simp only [W, Finset.mem_Icc] at hkW ⊢
        omega
      calc
        (K.filter (fun k => p.1 ∈ W k ∧ p.2 ∈ W k)).card
            ≤ (Finset.Icc (max p.1 p.2) (min p.1 p.2 + (L : ℤ) - 1)).card :=
              Finset.card_le_card hsub
        _ = L - (p.1 - p.2).natAbs := by
              rw [Int.card_Icc]
              omega
    calc
      (∑ p ∈ (A ×ˢ A).filter (fun p => p.1 - p.2 ∈ D),
          ∑ k ∈ K, if p.1 ∈ W k ∧ p.2 ∈ W k then 1 else 0)
          ≤ ∑ p ∈ (A ×ˢ A).filter (fun p => p.1 - p.2 ∈ D), (L - (p.1 - p.2).natAbs) :=
            Finset.sum_le_sum hpair_le
      _ = ∑ d ∈ D, ∑ p ∈ ((A ×ˢ A).filter (fun p => p.1 - p.2 ∈ D)).filter
            (fun p => p.1 - p.2 = d), (L - (p.1 - p.2).natAbs) := by
            symm
            exact Finset.sum_fiberwise_of_maps_to (fun p hp => (Finset.mem_filter.mp hp).2) _
      _ = ∑ d ∈ D, (L - d.natAbs) * subRepCount A d := by
            refine Finset.sum_congr rfl fun d hd => ?_
            have hfilt : ((A ×ˢ A).filter (fun p => p.1 - p.2 ∈ D)).filter
                (fun p => p.1 - p.2 = d) = (A ×ˢ A).filter (fun p => p.1 - p.2 = d) := by
              ext p
              simp only [Finset.mem_filter]
              exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hd⟩, h.2⟩⟩
            rw [hfilt]
            calc
              (∑ p ∈ (A ×ˢ A).filter (fun p => p.1 - p.2 = d), (L - (p.1 - p.2).natAbs))
                  = ∑ _p ∈ (A ×ˢ A).filter (fun p => p.1 - p.2 = d), (L - d.natAbs) :=
                    Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
              _ = (L - d.natAbs) * subRepCount A d := by
                    rw [Finset.sum_const, smul_eq_mul, mul_comm]; rfl
      _ = L * A.card + ∑ d ∈ D.erase 0, (L - d.natAbs) * subRepCount A d := by
            have h0 : (0 : ℤ) ∈ D := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            rw [← Finset.add_sum_erase _ _ h0, Int.natAbs_zero, Nat.sub_zero, subRepCount_zero]
      _ ≤ L * A.card + ∑ d ∈ D.erase 0, (L - d.natAbs) * g := by
            gcongr with d hd
            exact hrep d (Finset.mem_erase.mp hd).1
      _ = L * A.card + g * (L * (L - 1)) := by
            rw [← Finset.sum_mul, mul_comm _ g, sum_abs_sub_weight L hL]
  have hcs : ((∑ k ∈ K, (c k : ℝ)) ^ 2) ≤ (K.card : ℝ) * ∑ k ∈ K, (c k : ℝ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hsum1R : (∑ k ∈ K, (c k : ℝ)) = (L : ℝ) * (A.card : ℝ) := by
    exact_mod_cast hsum1
  have hsum2R : (∑ k ∈ K, (c k : ℝ) ^ 2) ≤ (L : ℝ) * (A.card : ℝ) + (g : ℝ) * (L : ℝ) ^ 2 := by
    have h1 : (∑ k ∈ K, (c k : ℝ) ^ 2) ≤
        (L : ℝ) * (A.card : ℝ) + (g : ℝ) * ((L : ℝ) * ((L - 1 : ℕ) : ℝ)) := by
      exact_mod_cast hsum2
    have hLm : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L 1
    have hg0 : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
    have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    have hprod : (g : ℝ) * ((L : ℝ) * ((L - 1 : ℕ) : ℝ)) ≤ (g : ℝ) * (L : ℝ) ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLm hL0) hg0
    linarith
  have hKcardR : (K.card : ℝ) = (n : ℝ) + (L : ℝ) := by exact_mod_cast hKcard
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hquad : (A.card : ℝ) ^ 2 ≤
      (((n : ℝ) + L) / L) * (A.card : ℝ) + (g : ℝ) * ((n : ℝ) + L) := by
    have hmul : (L : ℝ) ^ 2 * (A.card : ℝ) ^ 2 ≤
        (L : ℝ) ^ 2 * ((((n : ℝ) + L) / L) * (A.card : ℝ) + (g : ℝ) * ((n : ℝ) + L)) := by
      have hrhs : (L : ℝ) ^ 2 * ((((n : ℝ) + L) / L) * (A.card : ℝ) + (g : ℝ) * ((n : ℝ) + L)) =
          ((n : ℝ) + L) * ((L : ℝ) * (A.card : ℝ) + (g : ℝ) * (L : ℝ) ^ 2) := by
        field_simp
      rw [hrhs, ← hKcardR]
      calc
        (L : ℝ) ^ 2 * (A.card : ℝ) ^ 2 = (∑ k ∈ K, (c k : ℝ)) ^ 2 := by rw [← mul_pow, hsum1R]
        _ ≤ (K.card : ℝ) * ∑ k ∈ K, (c k : ℝ) ^ 2 := hcs
        _ ≤ (K.card : ℝ) * ((L : ℝ) * (A.card : ℝ) + (g : ℝ) * (L : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hsum2R (Nat.cast_nonneg _)
    exact le_of_mul_le_mul_left hmul (pow_pos hLpos 2)
  set B : ℝ := ((n : ℝ) + L) / L
  set C : ℝ := (g : ℝ) * ((n : ℝ) + L)
  have hC0 : 0 ≤ C := by positivity
  by_contra! hgt
  have hsqC : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC0
  have hsqrt0 : 0 ≤ Real.sqrt C := Real.sqrt_nonneg C
  have hB0 : 0 ≤ B := by positivity
  nlinarith

/-- **Upper bound for sets with bounded difference multiplicities.** For natural numbers $g$ and
$n$, let $\alpha_g(n)$ be the largest size of a set $A \subseteq \{1, \dots, n\}$ such that every
nonzero integer $x$ is the difference $a - a'$ of at most $g$ ordered pairs
$(a, a') \in A \times A$. If $g \ge 1$, then for every real $\varepsilon > 0$ we have
$\alpha_g(n) \le (1 + \varepsilon)\sqrt{gn}$ for all sufficiently large $n$; that is,
$\alpha_g(n) \le (1 + o(1))\sqrt{gn}$.

Source: Eric Schmutz and Michael Tait, *Cardinalities of g-Difference Sets*, INTEGERS 25
(2025), Article A77, Proposition 1 (`integers-2025-A77-prop-1`). -/
public theorem boundedDiffSetNumber_le_one_add_mul_sqrt (g : ℕ) (hg : 0 < g) (ε : ℝ)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (boundedDiffSetNumber g n : ℝ) ≤ (1 + ε) * Real.sqrt (g * n) := by
  let N₀ : ℕ := Nat.ceil (12 / ε) + 2
  filter_upwards [eventually_ge_atTop (N₀ ^ 4)] with n hn
  let s : ℕ := Nat.sqrt n
  let r : ℕ := Nat.sqrt s
  let L : ℕ := s * r + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  have hs_ge : N₀ ^ 2 ≤ s := by
    rw [Nat.le_sqrt]
    simpa [pow_succ, pow_two, mul_assoc] using hn
  have hr_ge : N₀ ≤ r := Nat.le_sqrt.mpr (by simpa [sq] using hs_ge)
  have hr2 : 2 ≤ r := le_trans (by dsimp [N₀]; omega) hr_ge
  have hr2_le_s : r ^ 2 ≤ s := by simpa [sq] using Nat.sqrt_le s
  have hs2_le_n : s ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
  have hn_lt : n < (s + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt n
  have hr_le_s : r ≤ s := le_trans (by nlinarith) hr2_le_s
  have hs_pos : 1 ≤ s := by nlinarith
  have hr_eps : 12 / ε ≤ (r : ℝ) := by
    have h1 : (Nat.ceil (12 / ε) : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast le_trans (Nat.le_add_right _ 2) hr_ge
    exact (Nat.le_ceil _).trans h1
  have hεr : 12 ≤ ε * (r : ℝ) := by linarith [(div_le_iff₀ hε).mp hr_eps]
  have hbd : (boundedDiffSetNumber g n : ℝ) ≤
      ((n : ℝ) + L) / L + Real.sqrt ((g : ℝ) * ((n : ℝ) + L)) := by
    have hS : ∀ k ∈ {k | ∃ A : Finset ℤ, A ⊆ Finset.Icc (1 : ℤ) n ∧ A.card = k ∧
        ∀ x : ℤ, x ≠ 0 → subRepCount A x ≤ g},
        (k : ℝ) ≤ ((n : ℝ) + L) / L + Real.sqrt ((g : ℝ) * ((n : ℝ) + L)) := by
      rintro k ⟨A, hA, rfl, hrep⟩
      exact card_le_sliding_window g n L hL A hA hrep
    have hne : {k | ∃ A : Finset ℤ, A ⊆ Finset.Icc (1 : ℤ) n ∧ A.card = k ∧
        ∀ x : ℤ, x ≠ 0 → subRepCount A x ≤ g}.Nonempty :=
      ⟨0, ∅, by simp, by simp, by simp [subRepCount]⟩
    have hbdd : BddAbove {k | ∃ A : Finset ℤ, A ⊆ Finset.Icc (1 : ℤ) n ∧ A.card = k ∧
        ∀ x : ℤ, x ≠ 0 → subRepCount A x ≤ g} :=
      ⟨n, by rintro k ⟨A, hA, rfl, -⟩; simpa using Finset.card_le_card hA⟩
    have hmem : boundedDiffSetNumber g n ∈ {k | ∃ A : Finset ℤ, A ⊆ Finset.Icc (1 : ℤ) n ∧
        A.card = k ∧ ∀ x : ℤ, x ≠ 0 → subRepCount A x ≤ g} :=
      Nat.sSup_mem hne hbdd
    exact hS _ hmem
  have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hs_le_sqrt : (s : ℝ) ≤ Real.sqrt ((g : ℝ) * n) := by
    rw [Real.le_sqrt (Nat.cast_nonneg s) (by positivity)]
    have hsn : (s : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hs2_le_n
    nlinarith
  have hterm1 : ((n : ℝ) + L) / L ≤ (ε / 2) * Real.sqrt ((g : ℝ) * n) := by
    have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
    have hn_le : (n : ℝ) ≤ 4 * (s : ℝ) ^ 2 := by
      have h1 : n ≤ (s + 1) ^ 2 := hn_lt.le
      have h2 : (s + 1) ^ 2 ≤ 4 * s ^ 2 := by nlinarith
      exact_mod_cast h1.trans h2
    have hL_le : (L : ℝ) ≤ 2 * (s : ℝ) ^ 2 := by
      have h1 : L ≤ 2 * s ^ 2 := by dsimp [L]; nlinarith
      exact_mod_cast h1
    have hsL_ge : (r : ℝ) * (s : ℝ) ^ 2 ≤ (s : ℝ) * (L : ℝ) := by
      have h1 : r * s ^ 2 ≤ s * L := by dsimp [L]; nlinarith
      exact_mod_cast h1
    have hstep : (n : ℝ) + L ≤ (ε / 2) * (s : ℝ) * L := by
      have h6 : 6 * (s : ℝ) ^ 2 ≤ (ε / 2) * (r : ℝ) * (s : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hdiv : ((n : ℝ) + L) / L ≤ (ε / 2) * (s : ℝ) :=
      (div_le_iff₀ hLpos).mpr hstep
    exact hdiv.trans (by nlinarith)
  have hterm2 : Real.sqrt ((g : ℝ) * ((n : ℝ) + L)) ≤ (1 + ε / 2) * Real.sqrt ((g : ℝ) * n) := by
    have hrpos : (0 : ℝ) < r := by positivity
    have hrL : (r : ℝ) * (L : ℝ) ≤ 2 * (n : ℝ) := by
      have h1 : r * L ≤ 2 * s ^ 2 := by dsimp [L]; nlinarith
      exact_mod_cast h1.trans (Nat.mul_le_mul_left 2 hs2_le_n)
    have hL_eps : (L : ℝ) ≤ (ε + ε ^ 2 / 4) * (n : ℝ) := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have h12n : 12 * (n : ℝ) ≤ ε * (r : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hεr hn0
      have hsq_term : 0 ≤ (r : ℝ) * (ε ^ 2 / 4 * (n : ℝ)) := by positivity
      have hmul : (r : ℝ) * (L : ℝ) ≤ (r : ℝ) * ((ε + ε ^ 2 / 4) * (n : ℝ)) := by linarith
      exact le_of_mul_le_mul_left hmul hrpos
    have hsq_le : (g : ℝ) * ((n : ℝ) + L) ≤ ((1 + ε / 2) * Real.sqrt ((g : ℝ) * n)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    have hrhs_nonneg : 0 ≤ (1 + ε / 2) * Real.sqrt ((g : ℝ) * n) := by positivity
    rw [← Real.sqrt_sq hrhs_nonneg]
    exact Real.sqrt_le_sqrt hsq_le
  linarith

/-- **Asymptotics of the largest sets with bounded difference counts.** For a finite set $A$ of
integers and an integer $x$, write $r_{A-A}(x)$ for the number of ordered pairs
$(a, a') \in A \times A$ with $a - a' = x$. For every integer $g \ge 1$, let $\alpha_g(n)$ be the
largest size of a set $A$ of integers in the interval $[1, n]$ with $r_{A-A}(x) \le g$ for every
nonzero integer $x$. Then $\alpha_g(n) / \sqrt{gn} \to 1$ as $n \to \infty$, that is,
$\alpha_g(n) = (1 + o_g(1)) \sqrt{gn}$.

Source: Eric Schmutz and Michael Tait, *Cardinalities of g-Difference Sets*, INTEGERS 25
(2025), Article A77, Theorem 3 (`integers-2025-A77-thm-3`). -/
public theorem tendsto_boundedDiffSetNumber_div_sqrt (g : ℕ) (hg : 0 < g) :
    Tendsto (fun n : ℕ => (boundedDiffSetNumber g n : ℝ) / Real.sqrt (g * n)) atTop (𝓝 1) := by
  obtain ⟨A, hA, htend⟩ := exists_boundedDiffSet_card_div_sqrt_tendsto g hg
  have hle : ∀ n, ((A n).card : ℝ) ≤ (boundedDiffSetNumber g n : ℝ) := by
    intro n
    have hbdd : BddAbove {k | ∃ B : Finset ℤ, B ⊆ Finset.Icc (1 : ℤ) n ∧ B.card = k ∧
        ∀ x : ℤ, x ≠ 0 → subRepCount B x ≤ g} :=
      ⟨n, by rintro k ⟨B, hB, rfl, -⟩; simpa using Finset.card_le_card hB⟩
    have hmem : (A n).card ∈ {k | ∃ B : Finset ℤ, B ⊆ Finset.Icc (1 : ℤ) n ∧ B.card = k ∧
        ∀ x : ℤ, x ≠ 0 → subRepCount B x ≤ g} :=
      ⟨A n, (hA n).1, rfl, (hA n).2⟩
    exact_mod_cast le_csSup hbdd hmem
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro c hc
    filter_upwards [htend.eventually (eventually_gt_nhds hc), eventually_gt_atTop 0] with n hn hnpos
    have hspos : 0 < Real.sqrt ((g : ℝ) * n) := by positivity
    exact hn.trans_le (div_le_div_of_nonneg_right (hle n) hspos.le)
  · intro c hc
    let ε := (c - 1) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    filter_upwards [boundedDiffSetNumber_le_one_add_mul_sqrt g hg ε hε,
      eventually_gt_atTop 0] with n hn hnpos
    have hspos : 0 < Real.sqrt ((g : ℝ) * n) := by positivity
    have hdiv : (boundedDiffSetNumber g n : ℝ) / Real.sqrt ((g : ℝ) * n) ≤ 1 + ε :=
      (div_le_iff₀ hspos).mpr hn
    dsimp [ε] at hdiv
    linarith

end

end MetaMathlibExt
