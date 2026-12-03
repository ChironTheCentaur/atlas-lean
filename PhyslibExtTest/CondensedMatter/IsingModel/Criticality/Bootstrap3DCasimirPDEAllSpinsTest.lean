/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DCasimirPDEAllSpins

/-! Tests: `b_2` from the formal Casimir equation for every even spin, and the `Λ = 7` bound with
no named gap. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DCasimirPDEAllSpins

open StatMech.Ising.Criticality.Bootstrap3D

/-- The named gap of `Bootstrap3DCasimirPDE` at spin `6`. -/
example : CasimirFormalB2Exact 6 := casimirFormalB2Exact_of_even (by decide)

/-- A formal spin-`8` solution at `Δ = 10` (not a resonance) has `levelSum 2 = b_2 · levelSum 0`. -/
example (F : CasimirFormalBlock 10 8) : F.levelSum 2 = casimir3d_b2 10 8 * F.levelSum 0 := by
  refine F.levelSum_two_eq_even (by decide) (by norm_num) ?_
  rintro ⟨j, hj, -, h⟩
  have hj4 : (j : ℝ) ≤ 4 := by exact_mod_cast (show j ≤ 4 by omega)
  have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
  push_cast at h
  nlinarith

/-- Spin `8` at `Δ = 37/2` is a resonance (`j = 0`), so the hypothesis is needed. -/
example : casimirB2Resonant (37 / 2) 8 := ⟨0, by norm_num, ⟨0, rfl⟩, by norm_num⟩

/-- The headline bound with no named gap. -/
example (S : Unitary3DCrossingSolution7PDE ising3dDeltaSigma) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < 73 / 50 :=
  let ⟨i, h0, h1, _⟩ := bootstrap3d_ising_lambda7_pde_gap_and_nu_bound_allSpins S
  ⟨i, h0, h1⟩

end PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DCasimirPDEAllSpins
