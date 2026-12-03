/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DCasimirPDE

/-! Tests: radial ratios from the formal Casimir equation, and the `Λ = 7` bound without ratio
fields. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DCasimirPDE

open StatMech.Ising.Criticality.Bootstrap3D

/-- A formal scalar solution at `Δ = 2` has `c_2 / c_0 = b_4(2, 0) = 1 + 34 / 225`. -/
example (F : CasimirFormalBlock 2 0) : F.levelSum 4 = (1 + 34 / 225) * F.levelSum 0 := by
  rw [F.levelSum_four_eq_spin0 (by norm_num), casimir3d_b4_scalar_exact (by norm_num)]
  norm_num

/-- At the spin-`2` unitarity bound `b_2 = 1`: a formal conserved-current solution has equal
level sums at levels `0` and `2`. -/
example (F : CasimirFormalBlock 3 2) : F.levelSum 2 = F.levelSum 0 := by
  rw [F.levelSum_two_eq_spin2 le_rfl, casimir3d_b2_closed_form 3 2 (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num

/-- The level-1 sum of a formal scalar solution vanishes. -/
example (F : CasimirFormalBlock 1 0) : F.levelSum 1 = 0 :=
  F.levelSum_one_eq_zero_spin0 (by norm_num)

/-- Spin `4` has a level-2 resonance at `Δ = 11/2`, where the two Casimir eigenvalues agree. -/
example : casimir3d (11 / 2 + 2) 0 = casimir3d (11 / 2) 4 := by
  unfold casimir3d
  norm_num

/-- The headline bound for formal-series crossing solutions. -/
example (hP : ∀ ℓ : ℕ, 6 ≤ ℓ → Even ℓ → CasimirFormalB2Exact ℓ)
    (S : Unitary3DCrossingSolution7PDE ising3dDeltaSigma) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < 73 / 50 :=
  let ⟨i, h0, h1, _⟩ := bootstrap3d_ising_lambda7_pde_gap_and_nu_bound hP S
  ⟨i, h0, h1⟩

end PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DCasimirPDE
