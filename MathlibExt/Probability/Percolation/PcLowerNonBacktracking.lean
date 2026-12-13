/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.PcNontrivial
import Mathlib.Tactic.Linarith.NNRealPreprocessor

/-!
# Non-backtracking lower bound on the percolation critical probability

A self-avoiding lattice path of length `m + 1` starting from the origin in `ℤ^d` cannot take a step
immediately reversing the preceding step. Consequently, there are at most `(2d)(2d - 1)^m` such
paths, yielding `θ_d(p) ≤ (2dp) · ((2d - 1)p)^m` for every `m : ℕ` and therefore
`p_c(d) ≥ 1 / (2d - 1)` for all `d ≥ 1`.

In particular:
* `p_c(1) = 1` (combined with `p_c(1) ≤ 1`);
* `p_c(3) ≥ 1 / 5`, sharpening `StatMech.Percolation.one_div_two_mul_le_pc` (`p_c(3) ≥ 1 / 6`).

## Main results

* `StatMech.Percolation.card_nonBacktracking`: exact count `(2d)(2d - 1)^m` of non-backtracking
  length-`(m + 1)` direction words in `ℤ^d`.
* `StatMech.Percolation.theta_le_nonBacktracking`: `θ_d(p) ≤ (2dp)((2d - 1)p)^m`.
* `StatMech.Percolation.one_div_two_mul_sub_one_le_pc`: `1 / (2d - 1) ≤ p_c(d)` for `d ≥ 1`.
* `StatMech.Percolation.pc_one_eq_one`: `p_c(1) = 1`.
* `StatMech.Percolation.one_fifth_le_pc_three`: `1 / 5 ≤ p_c(3)`.

## References

* J. M. Hammersley, *Percolation processes: lower bounds for the critical probability*, Ann. Math.
  Statist. 28 (1957), 790–795.
* G. Grimmett, *Percolation*, 2nd ed., Springer, 1999, Theorem 1.10.
-/

@[expose] public section

open MeasureTheory Set Finset
open scoped NNReal ENNReal

namespace StatMech
namespace Percolation

open StatMech.Lattice

/-- The opposite lattice step `∓e_i` of `±e_i`. -/
def revDir {d : ℕ} (dir : Fin d × Bool) : Fin d × Bool :=
  (dir.1, !dir.2)

/-- Stepping in direction `dir` and immediately in `revDir dir` returns to the starting site. -/
lemma coordShift_revDir {d : ℕ} (x : Site d) (dir : Fin d × Bool) :
    coordShift (coordShift x dir.1 (stepSign dir.2))
      (revDir dir).1 (stepSign (revDir dir).2) = x := by
  rcases dir with ⟨i, b⟩
  funext j
  by_cases hj : j = i
  · subst hj
    cases b <;> simp [coordShift, stepSign, revDir]
  · simp [coordShift, revDir, hj]

/-- Direction words of length `n` in `ℤ^d` with no immediate backtracking step. -/
def nonBacktracking (d n : ℕ) : Finset (Fin n → Fin d × Bool) :=
  Finset.univ.filter fun w =>
    ∀ (k : Fin n) (hk : k.1 + 1 < n), w ⟨k.1 + 1, hk⟩ ≠ revDir (w k)

/-- Exact count of non-backtracking length-`(m + 1)` direction words in `ℤ^d`. -/
theorem card_nonBacktracking (d m : ℕ) :
    (nonBacktracking d (m + 1)).card = (2 * d) * (2 * d - 1) ^ m := by
  induction m with
  | zero =>
    have huniv : nonBacktracking d 1 = Finset.univ := by
      ext w
      simp only [nonBacktracking, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro k hk
      omega
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Fintype.card_fin]
    ring
  | succ m ih =>
    let T : Finset (Σ _u : Fin (m + 1) → Fin d × Bool, Fin d × Bool) :=
      (nonBacktracking d (m + 1)).sigma fun u =>
        Finset.univ.erase (revDir (u (Fin.last m)))
    have hbij : (nonBacktracking d (m + 2)).card = T.card := by
      refine Finset.card_bij
        (fun w _ => (⟨Fin.init w, w (Fin.last (m + 1))⟩ :
          Σ _u : Fin (m + 1) → Fin d × Bool, Fin d × Bool))
        ?_ ?_ ?_
      · intro w hw
        simp only [nonBacktracking, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        simp only [T, Finset.mem_sigma, nonBacktracking, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_erase, and_true]
        refine ⟨?_, ?_⟩
        · intro k hk
          have h1 := hw k.castSucc (by simp only [Fin.val_castSucc]; omega)
          simpa [Fin.init] using h1
        · have h2 := hw (Fin.last m).castSucc (by simp)
          simpa [Fin.init, Fin.last] using h2
      · intro w₁ _ w₂ _ heq
        have hinit : Fin.init w₁ = Fin.init w₂ := by
          simpa using congrArg Sigma.fst heq
        have hlast : w₁ (Fin.last (m + 1)) = w₂ (Fin.last (m + 1)) := by
          simpa using congrArg Sigma.snd heq
        funext j
        refine Fin.lastCases hlast (fun k => ?_) j
        simpa [Fin.init] using congrFun hinit k
      · intro p hp
        rcases p with ⟨u, a⟩
        simp only [T, Finset.mem_sigma, nonBacktracking, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_erase, and_true] at hp
        refine ⟨(Fin.snoc u a : Fin (m + 2) → Fin d × Bool), ?_, ?_⟩
        · simp only [nonBacktracking, Finset.mem_filter, Finset.mem_univ, true_and]
          intro k hk
          by_cases hkm : k.1 < m
          · have h1 : (⟨k.1 + 1, hk⟩ : Fin (m + 2)) =
                (⟨k.1 + 1, by omega⟩ : Fin (m + 1)).castSucc := rfl
            have h0 : k = (⟨k.1, by omega⟩ : Fin (m + 1)).castSucc := by
              ext; rfl
            have hlhs : (Fin.snoc u a : Fin (m + 2) → Fin d × Bool) ⟨k.1 + 1, hk⟩ =
                u ⟨k.1 + 1, by omega⟩ := by
              rw [h1, Fin.snoc_castSucc]
            have hrhs : (Fin.snoc u a : Fin (m + 2) → Fin d × Bool) k = u ⟨k.1, by omega⟩ := by
              conv_lhs => rw [h0]
              rw [Fin.snoc_castSucc]
            rw [hlhs, hrhs]
            exact hp.1 ⟨k.1, by omega⟩ (by dsimp; omega)
          · have hkeq : k.1 = m := by omega
            have h1 : (⟨k.1 + 1, hk⟩ : Fin (m + 2)) = Fin.last (m + 1) := by
              ext; simp [Fin.last, hkeq]
            have h0 : k = (Fin.last m).castSucc := by
              ext; simp [Fin.last, hkeq]
            have hlhs : (Fin.snoc u a : Fin (m + 2) → Fin d × Bool) ⟨k.1 + 1, hk⟩ = a := by
              rw [h1, Fin.snoc_last]
            have hrhs : (Fin.snoc u a : Fin (m + 2) → Fin d × Bool) k = u (Fin.last m) := by
              rw [h0, Fin.snoc_castSucc]
            rw [hlhs, hrhs]
            exact hp.2
        · simp only [Fin.init_snoc, Fin.snoc_last]
    rw [hbij]
    simp only [T, Finset.card_sigma]
    have hfiber : ∀ u ∈ nonBacktracking d (m + 1),
        (Finset.univ.erase (revDir (u (Fin.last m)))).card = 2 * d - 1 := by
      intro u _
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      omega
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, ih]
    ring

/-- Every self-avoiding path of length `m + 1` is non-backtracking. -/
lemma mem_nonBacktracking_of_goodWord {d m : ℕ} (hd : 0 < d) (w : Fin (m + 1) → Fin d × Bool)
    (hg : goodWord (fun k => if hk : k < m + 1 then w ⟨k, hk⟩ else (⟨0, hd⟩, false)) (m + 1)) :
    w ∈ nonBacktracking d (m + 1) := by
  let ext : ℕ → Fin d × Bool := fun k => if hk : k < m + 1 then w ⟨k, hk⟩ else (⟨0, hd⟩, false)
  simp only [nonBacktracking, Finset.mem_filter, Finset.mem_univ, true_and]
  intro k hk hback
  have hv : vertOf ext (k.1 + 2) = vertOf ext k.1 := by
    rw [vertOf_succ, vertOf_succ]
    have he1 : ext (k.1 + 1) = revDir (w k) := by
      simp only [ext, dite_eq_left hk, hback]
    have he0 : ext k.1 = w k := by
      simp only [ext, dite_eq_left k.isLt]
    rw [he1, he0]
    exact coordShift_revDir (vertOf ext k.1) (w k)
  have hmem0 : k.1 ∈ ((Finset.range (m + 2) : Finset ℕ) : Set ℕ) := by
    simp only [Finset.coe_range, Set.mem_Iio]; omega
  have hmem2 : k.1 + 2 ∈ ((Finset.range (m + 2) : Finset ℕ) : Set ℕ) := by
    simp only [Finset.coe_range, Set.mem_Iio]; omega
  have heq : k.1 + 2 = k.1 := hg hmem2 hmem0 hv
  omega

/-- Non-backtracking union bound for the percolation event on `ℤ^d`. -/
theorem measure_percolationEvent_le_nonBacktracking {d : ℕ} (hd : 0 < d)
    (p : ℝ≥0) (hp : p ≤ 1) (m : ℕ) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) p hp) (percolationEvent d) ≤
      ((2 * d : ℝ≥0) * p) * (((2 * d - 1 : ℕ) : ℝ≥0) * p) ^ m := by
  classical
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  set ext : (Fin (m + 1) → Fin d × Bool) → (ℕ → Fin d × Bool) :=
    fun w k => if hk : k < m + 1 then w ⟨k, hk⟩ else (⟨0, hd⟩, false) with hext
  set S : Finset (Fin (m + 1) → Fin d × Bool) :=
    (Finset.univ : Finset (Fin (m + 1) → Fin d × Bool)).filter (fun w => goodWord (ext w) (m + 1))
  have hsubset : percolationEvent d ⊆ ⋃ w ∈ S, wordEvent (ext w) (m + 1) := by
    refine (percolationEvent_subset_iUnion_wordEvent hd (m + 1)).trans ?_
    refine Set.iUnion_subset (fun g => Set.iUnion_subset (fun hg => ?_))
    set w : Fin (m + 1) → Fin d × Bool := fun i => g i.1 with hw
    have hvert : ∀ j ≤ m + 1, vertOf g j = vertOf (ext w) j := by
      intro j hj
      induction j with
      | zero => rfl
      | succ k ih =>
        have hk : k < m + 1 := by omega
        rw [vertOf_succ, vertOf_succ, ih (by omega)]
        congr 1 <;> simp only [hext, dite_eq_left hk, hw]
    have hgood' : goodWord (ext w) (m + 1) := by
      intro a ha b hb hab
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      rw [← hvert a (by omega), ← hvert b (by omega)] at hab
      exact hg (by simp only [Finset.coe_range, Set.mem_Iio]; omega)
        (by simp only [Finset.coe_range, Set.mem_Iio]; omega) hab
    have hwe : wordEvent g (m + 1) = wordEvent (ext w) (m + 1) := by
      apply Set.ext
      intro ω
      simp only [wordEvent, Set.mem_ofPred_eq, Finset.mem_range]
      have hedge : ∀ k < m + 1, edgeOf g k = edgeOf (ext w) k := by
        intro k hk
        unfold edgeOf
        rw [hvert k (by omega), hvert (k + 1) (by omega)]
      constructor
      · intro h k hk; rw [← hedge k hk]; exact h k hk
      · intro h k hk; rw [hedge k hk]; exact h k hk
    rw [hwe]
    exact Set.subset_iUnion₂_of_subset w (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgood'⟩)
      (le_refl _)
  have hSsub : S ⊆ nonBacktracking d (m + 1) := by
    intro w hw
    exact mem_nonBacktracking_of_goodWord hd w (Finset.mem_filter.1 hw).2
  calc μ (percolationEvent d)
      ≤ ∑ w ∈ S, μ (wordEvent (ext w) (m + 1)) :=
        le_trans (measure_mono hsubset) (measure_biUnion_finset_le _ _)
    _ = ∑ _w ∈ S, (p : ℝ≥0∞) ^ (m + 1) :=
        Finset.sum_congr rfl fun w hw =>
          wordEvent_prob_good p hp _ (m + 1) (Finset.mem_filter.1 hw).2
    _ = (S.card : ℝ≥0∞) * (p : ℝ≥0∞) ^ (m + 1) := by
        rw [Finset.sum_const]; ring
    _ ≤ ((nonBacktracking d (m + 1)).card : ℝ≥0∞) * (p : ℝ≥0∞) ^ (m + 1) := by
        gcongr
    _ = ((2 * d : ℝ≥0) * p) * (((2 * d - 1 : ℕ) : ℝ≥0) * p) ^ m := by
        rw [card_nonBacktracking]
        push_cast
        rw [pow_succ, mul_pow]
        ring

/-- Non-backtracking upper bound on the percolation probability `θ_d(p)`. -/
theorem theta_le_nonBacktracking {d : ℕ} (hd : 0 < d) (p : ℝ≥0) (hp : p ≤ 1) (m : ℕ) :
    theta d p hp ≤ ((2 * d : ℝ≥0) * p : ℝ) * ((((2 * d - 1 : ℕ) : ℝ≥0) * p : ℝ) ^ m) := by
  rw [theta, Measure.real]
  set rhs : ℝ≥0 := ((2 * d : ℝ≥0) * p) * (((2 * d - 1 : ℕ) : ℝ≥0) * p) ^ m
  have hrhs : ((2 * d : ℝ≥0) * p : ℝ) * ((((2 * d - 1 : ℕ) : ℝ≥0) * p : ℝ) ^ m) =
      ((rhs : ℝ≥0∞)).toReal := by
    rw [ENNReal.coe_toReal]
    simp [rhs]
  rw [hrhs]
  apply ENNReal.toReal_mono ENNReal.coe_ne_top
  simpa [rhs] using measure_percolationEvent_le_nonBacktracking hd p hp m

/-- Subcriticality below `1 / (2d - 1)`: if `(2d - 1) p < 1`, then `θ_d(p) = 0`. -/
theorem theta_eq_zero_of_mul_sub_one_lt {d : ℕ} (hd : 0 < d) (p : ℝ≥0) (hp : p ≤ 1)
    (hsmall : ((((2 * d - 1 : ℕ) : ℝ≥0) * p : ℝ)) < 1) : theta d p hp = 0 := by
  have hbase_nonneg : (0 : ℝ) ≤ ((((2 * d - 1 : ℕ) : ℝ≥0) * p : ℝ)) := by positivity
  have htend :
      Filter.Tendsto
        (fun m => ((2 * d : ℝ≥0) * p : ℝ) * ((((2 * d - 1 : ℕ) : ℝ≥0) * p : ℝ) ^ m))
        Filter.atTop (nhds 0) := by
    simpa [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hbase_nonneg hsmall).const_mul ((2 * d : ℝ≥0) * p : ℝ)
  have hle : theta d p hp ≤ 0 :=
    ge_of_tendsto htend (Filter.Eventually.of_forall (fun m => theta_le_nonBacktracking hd p hp m))
  exact le_antisymm hle (theta_nonneg d p hp)

/-- **Non-backtracking lower bound on the critical probability.** For Bernoulli bond percolation
on `ℤ^d` (`d ≥ 1`), `p_c(d) ≥ 1 / (2d - 1)`. -/
theorem one_div_two_mul_sub_one_le_pc {d : ℕ} (hd : 0 < d) :
    1 / ((2 * d - 1 : ℕ) : ℝ≥0) ≤ pc d := by
  have hposN : 0 < 2 * d - 1 := by omega
  have h1N : 1 ≤ 2 * d - 1 := by omega
  have hpos : (0 : ℝ≥0) < ((2 * d - 1 : ℕ) : ℝ≥0) := by exact_mod_cast hposN
  have h1 : (1 : ℝ≥0) ≤ ((2 * d - 1 : ℕ) : ℝ≥0) := by exact_mod_cast h1N
  refine le_of_forall_lt_imp_le_of_dense fun q hq => ?_
  have hsmall' : ((2 * d - 1 : ℕ) : ℝ≥0) * q < 1 := by
    rwa [lt_div_iff₀ hpos, mul_comm] at hq
  have hq1 : q ≤ 1 := by
    calc q = 1 * q := (one_mul q).symm
      _ ≤ ((2 * d - 1 : ℕ) : ℝ≥0) * q := by gcongr
      _ ≤ 1 := hsmall'.le
  have hsmall : ((((2 * d - 1 : ℕ) : ℝ≥0) * q : ℝ)) < 1 := by exact_mod_cast hsmall'
  exact le_pc_of_mem_subcriticalSet ⟨hq1, theta_eq_zero_of_mul_sub_one_lt hd q hq1 hsmall⟩

/-- Exact critical probability of one-dimensional bond percolation: `p_c(1) = 1`. -/
theorem pc_one_eq_one : pc 1 = 1 := by
  apply le_antisymm pc_le_one
  simpa using one_div_two_mul_sub_one_le_pc (d := 1) (by omega)

/-- Improved rigorous lower bound for three-dimensional bond percolation: `1 / 5 ≤ p_c(3)`
(sharpening `1 / 6 ≤ p_c(3)` from `one_div_two_mul_le_pc`). -/
theorem one_fifth_le_pc_three : (1 / 5 : ℝ≥0) ≤ pc 3 := by
  have h := one_div_two_mul_sub_one_le_pc (d := 3) (by omega)
  simpa [show 2 * 3 - 1 = 5 by norm_num] using h

end Percolation
end StatMech
