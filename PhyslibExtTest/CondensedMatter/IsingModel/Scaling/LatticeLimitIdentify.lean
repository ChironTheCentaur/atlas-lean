/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LatticeLimitIdentify

/-! Tests for `LatticeLimitIdentify`: the `d = 3` instance of the main theorem, a numeric
control on the cell volume, and an axiom audit. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LatticeLimitIdentify

open StatMech StatMech.Ising StatMech.Ising.Scaling StatMech.Ising.Scaling.Transfer
open StatMech.Lattice MeasureTheory Metric Filter

theorem three_gt_two : 2 < 3 := by norm_num

/-- The `d = 3` instance (Qiu's setting): under `eq:rawdiff` at `m ≤ 1` on a sup ball the
rounded lattice values converge along `isingSubseq` to the moment density. -/
example [MomentScales 3]
    {k : ℕ} (x₀ : Fin k → Fin 3 → ℝ) {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (N₀ : ℕ)
    (hB : ∀ n ≥ N₀, ∀ X : Fin k → Site 3,
      (fun i => scalePt n (X i)) ∈ closedBall x₀ (2 * r) → |normCorr 3 n k X| ≤ C)
    (hL : ∀ n ≥ N₀, ∀ X : Fin k → Site 3, ∀ i j,
      (fun i => scalePt n (X i)) ∈ closedBall x₀ (2 * r) →
      (fun i' => scalePt n ((X + unitStep i j) i')) ∈ closedBall x₀ (2 * r) →
      (n : ℝ) * |normCorr 3 n k (X + unitStep i j) - normCorr 3 n k X| ≤ C) :
    ∃ f : (Fin k → Fin 3 → ℝ) → ℝ, ContinuousOn f (closedBall x₀ r) ∧
      TendstoUniformlyOn (fun m => roundedCorr 3 (isingSubseq three_gt_two m) k) f atTop
        (closedBall x₀ r) ∧
      ∀ s, 0 ≤ s → s < r → ∀ A : Fin k → ℕ, (∀ i, 1 ≤ A i) →
        ∀ t : Fin k → (Fin 3 → ℝ) → ℝ, ProdTestIn x₀ s t →
          (∀ i, SupportedIn (A i : ℝ) (t i)) →
          isingMoment three_gt_two k A t = ∫ x, f x * ∏ i, t i (x i) :=
  lattice_limit_identify three_gt_two x₀ hr hC N₀ hB hL

/-- The step is exactly `Pi.single i (Pi.single j 1)`. -/
example (X : Fin 2 → Site 3) : (X + unitStep (d := 3) (k := 2) 1 2) 1 2 = X 1 2 + 1 := by
  simp [unitStep_apply]

/-- Control: the cell of `0` at scale `n = 2`, `d = k = 1` has volume `1/2`, so the lattice sum
normalisation `n^{-dk}` in `integral_roundSite_eq` is the right one. -/
example : ∫ x : Fin 1 → Fin 1 → ℝ, (if roundSite 2 x = 0 then (1 : ℝ) else 0) = 1 / 2 := by
  have := integral_roundSite_eq (d := 1) (n := 2) (k := 1) (by norm_num) {0}
    (fun X => if X = 0 then (1 : ℝ) else 0) (fun X hX => by simp_all)
  simpa using this

/--
info: 'StatMech.Ising.Scaling.Transfer.fieldMoment_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms fieldMoment_eq_sum

/--
info: 'StatMech.Ising.Scaling.Transfer.integral_roundSite_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms integral_roundSite_eq

/--
info: 'StatMech.Ising.Scaling.Transfer.abs_sub_le_latL1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms abs_sub_le_latL1

/--
info: 'StatMech.Ising.Scaling.Transfer.exists_tendstoUniformly_subseq_of_asympLipschitz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_tendstoUniformly_subseq_of_asympLipschitz

/--
info: 'StatMech.Ising.Scaling.Transfer.exists_tendstoUniformlyOn_subseq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_tendstoUniformlyOn_subseq

/--
info: 'StatMech.Ising.Scaling.Transfer.isingMoment_eq_integral_of_tendstoUniformlyOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms isingMoment_eq_integral_of_tendstoUniformlyOn

/--
info: 'StatMech.Ising.Scaling.Transfer.eqOn_of_integral_prod_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eqOn_of_integral_prod_eq

/--
info: 'StatMech.Ising.Scaling.Transfer.lattice_limit_identify' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms lattice_limit_identify

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LatticeLimitIdentify
