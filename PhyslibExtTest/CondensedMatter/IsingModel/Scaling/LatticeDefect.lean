/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LatticeDefect

/-! Tests for `LatticeDefect`: the `d = 3` instance of `eq:defect`, an orthogonal-matrix control
and an axiom audit. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LatticeDefect

open StatMech StatMech.Ising StatMech.Ising.Scaling StatMech.Ising.Scaling.Transfer
open StatMech.Lattice MeasureTheory Metric Filter

theorem three_gt_two : 2 < 3 := by norm_num

/-- `eq:defect` in Qiu's setting `d = 3`. -/
example [MomentScales 3] {k : ℕ} (hraw : RawDiffBound 3 k) (hrot : MomentRotInv three_gt_two k)
    {K : Set (Fin k → Fin 3 → ℝ)} (hK : IsCompact K)
    (hKd : ∀ x ∈ K, Pairwise fun i i' => x i ≠ x i') (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ X Y : Fin k → Site 3, ∀ O : Matrix (Fin 3) (Fin 3) ℝ, IsOrth O →
      (fun i => scalePt (isingSubseq three_gt_two m) (X i)) ∈ K →
      (∀ i j, |(Y i j : ℝ) - O.mulVec (fun l => (X i l : ℝ)) j| ≤ R) →
      |normCorr 3 (isingSubseq three_gt_two m) k X -
        normCorr 3 (isingSubseq three_gt_two m) k Y| < ε :=
  eq_defect three_gt_two hraw hrot hK hKd R hε

/-- The one-point case needs no hypothesis. -/
example (n : ℕ) (X Y : Fin 1 → Site 3) : normCorr 3 n 1 X = normCorr 3 n 1 Y :=
  normCorr_one_eq three_gt_two n X Y

/-- Statement pin: `MomentRotInv` asks only for tests whose supports are `δ`-separated, `δ > 0`
(Qiu `thm:sep` gives no more). -/
example [MomentScales 3] (k : ℕ) : MomentRotInv three_gt_two k =
    ∀ O : Matrix (Fin 3) (Fin 3) ℝ, IsOrth O → ∀ A A' : Fin k → ℕ, (∀ i, 1 ≤ A i) →
      (∀ i, 1 ≤ A' i) → ∀ t : Fin k → (Fin 3 → ℝ) → ℝ, (∀ i, Continuous (t i)) →
      (∃ δ > 0, ∀ i i', i ≠ i' → ∀ y y', t i y ≠ 0 → t i' y' ≠ 0 → δ ≤ dist y y') →
      (∀ i, SupportedIn (A i : ℝ) (t i)) →
      (∀ i, SupportedIn (A' i : ℝ) fun z => t i (O.transpose.mulVec z)) →
      isingMoment three_gt_two k A' (fun i z => t i (O.transpose.mulVec z)) =
        isingMoment three_gt_two k A t := rfl

/-- Control: the swap of the first two axes is orthogonal (so `IsOrth` is not vacuous). -/
example : IsOrth (!![0, 1, 0; 1, 0, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) := by
  unfold IsOrth
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

/-- Control: a non-orthogonal matrix is rejected. -/
example : ¬ IsOrth (!![2, 0, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_succ] at this
  norm_num at this

/--
info: 'StatMech.Ising.Scaling.Transfer.orth_density_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms orth_density_eq

/--
info: 'StatMech.Ising.Scaling.Transfer.normCorr_one_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms normCorr_one_eq

/--
info: 'StatMech.Ising.Scaling.Transfer.eq_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eq_defect

/--
info: 'StatMech.Ising.Scaling.Transfer.IsOrth.measurePreserving_rotConf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IsOrth.measurePreserving_rotConf

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LatticeDefect
