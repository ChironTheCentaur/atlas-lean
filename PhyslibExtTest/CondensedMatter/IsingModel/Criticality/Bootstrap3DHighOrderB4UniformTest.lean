/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHighOrderB4Uniform

/-! Tests: the uniform `Δ_σ` strip for the `Λ = 7` bound `Δ_ε < 73 / 50` with exact `b_4`. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DHighOrderB4Uniform

open StatMech.Ising.Criticality.Bootstrap3D

/-- The 3D Ising estimate `Δ_σ = 0.5181489` lies in the strip, so the bound applies there. -/
example (S : Unitary3DCrossingSolution7B4 (5181489 / 10000000)) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < 73 / 50 :=
  let ⟨i, h0, h1, _⟩ := bootstrap3d_ising_lambda7_b4_uniform_gap_and_nu_bound
    (by unfold b4UniformStripLo; norm_num) (by unfold b4UniformStripHi; norm_num) S
  ⟨i, h0, h1⟩

/-- The upper end `Δ_σ = 5184 / 10000` is included, with the `ν` bound. -/
example (S : Unitary3DCrossingSolution7B4 (5184 / 10000)) :
    ∃ i : S.ι, S.spin i = 0 ∧ 1 / (3 - S.dim i) < 50 / 77 :=
  let ⟨i, h0, _, h2⟩ := bootstrap3d_ising_lambda7_b4_uniform_gap_of_mem
    (by constructor <;> norm_num) S
  ⟨i, h0, h2⟩

/-- The identity pairing of the strip functional is positive at the free-field point. -/
example : 0 < ∑ j : Fin 10, ising3dDualAlpha7B4U j * identity3dCrossingVec7 (1 / 2) j :=
  ising3dDualAlpha7B4U_identity_pos (by unfold b4UniformStripLo; norm_num)
    (by unfold b4UniformStripHi; norm_num)

end PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DHighOrderB4Uniform
