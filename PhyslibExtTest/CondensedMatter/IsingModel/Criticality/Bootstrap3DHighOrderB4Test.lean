/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHighOrderB4

/-! Tests: the level-4 coefficient `b_4` and the `Λ = 7` bound `Δ_ε < 73 / 50`. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DHighOrderB4

open StatMech.Ising.Criticality.Bootstrap3D

/-- `b_4` equals `1` at the unitarity bound of a spin-`2` block. -/
example : casimir3d_b4 3 2 = 1 := by
  have h := casimir3d_b4_unitarity_eq_one 2
  norm_num at h
  exact h

/-- `b_4(2, 0) = 1 + 34 / 225`: the scalar closed form at `Δ = 2`. -/
example : casimir3d_b4 2 0 = 1 + 34 / 225 := by
  rw [casimir3d_b4_scalar_exact (by norm_num)]
  norm_num

/-- The headline bound applies to every crossing solution carrying `b_4`. -/
example (S : Unitary3DCrossingSolution7B4 ising3dDeltaSigma) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < 73 / 50 :=
  let ⟨i, h0, h1, _⟩ := bootstrap3d_ising_lambda7_b4_gap_and_nu_bound S
  ⟨i, h0, h1⟩

end PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DHighOrderB4
