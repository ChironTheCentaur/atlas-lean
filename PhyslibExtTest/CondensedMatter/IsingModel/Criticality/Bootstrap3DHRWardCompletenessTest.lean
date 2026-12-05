/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHRWardCompleteness

/-! Tests: the scalar Casimir Ward identity at every level (`HRWardCompleteness0`). -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DHRWardCompleteness

open StatMech.Ising.Criticality.Bootstrap3D StatMech.Ising.Criticality.Bootstrap3D.VermaPoly

/-- The named Prop of #106 holds outright. -/
example : HRWardCompleteness0 := hrWardCompleteness0

/-- At the 3D Ising `ε` dimension every Casimir row of the pinned series vanishes. -/
example (N m : ℤ) :
    casEqn (1412625 / 1000000) 0 (fun n m => om (wardW (1412625 / 1000000) n) m) N m = 0 :=
  casEqn_ward (by norm_num) N m

/-- The Dolan–Osborn factor holds for arbitrary polynomial rows, not only the Ward ones. -/
example (Δ : ℝ) (W : ℤ → Polynomial ℝ) (k m : ℤ) :
    casEqn Δ 0 (fun n m => om (W n) m) (k + 1) m =
      2 * (om (ekPoly Δ W k) (m - 1) - om (ekPoly Δ W k) (m + 1)) :=
  casEqn_eq_om_ekPoly Δ W k m

/-- The level-`0` normalisation. -/
example : (wardBlock (Δ := 1412625 / 1000000) (by norm_num)).levelSum 0 = 1 :=
  wardBlock_levelSum_zero _

/-- The addition theorem on the sphere: `W_n(x) = ∑_j B_{n,j} P_j(x₃)`. -/
example (Δ : ℝ) (x : Fin 3 → ℝ) (hx : xx x = 1) (n : ℕ) :
    wW Δ x n = ∑ j ∈ Finset.range (n + 1), wardB Δ n j * (legP j).eval (x 2) :=
  wW_eq_sum Δ hx n

/-- The sector norms are the `B_{n,j}`. -/
example (Δ : ℝ) (n j : ℕ) :
    qf Δ (MvPolynomial.C (wardGam Δ n j) * (x2 ^ ((n - j) / 2) * zon e3 j))
      (MvPolynomial.C (wardGam Δ n j) * (x2 ^ ((n - j) / 2) * zon e3 j)) = wardB Δ n j :=
  qf_sec_self Δ n j

/-- Scalar `RadialGegenbauerPositivity` with no hypothesis. -/
example : RadialGegenbauerPositivity 0 := radialGegenbauerPositivity_zero

end PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DHRWardCompleteness
