/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLambda9

/-! Tests: the radial ratios `b_4`, `b_6` and the `Λ = 9` bound `Δ_ε < 29 / 20`. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DLambda9

open StatMech.Ising.Criticality.Bootstrap3D

/-- `b_4` equals `1` at the unitarity bound of a spin-`2` block. -/
example : casimir3d9_b4 3 2 = 1 := by
  unfold casimir3d9_b4
  norm_num

/-- `b_4 ≥ 1` on the spin unitarity region. -/
example : 1 ≤ casimir3d9_b4 10 8 := casimir3d9_b4_ge_one (by norm_num)

/-- `b_6(2) = 12916 / 11025`. -/
example : casimir3d9_b6 2 = 12916 / 11025 := by
  unfold casimir3d9_b6
  norm_num

/-- The headline bound applies to every `Λ = 9` crossing solution. -/
example (S : Unitary3DCrossingSolution9 ising3dDeltaSigma) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < 29 / 20 :=
  let ⟨i, h0, h1, _⟩ := bootstrap3d_ising_lambda9_gap_and_nu_bound S
  ⟨i, h0, h1⟩

end PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DLambda9
