/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.AngularPinned
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SeparatedDensityHolds

/-!
# The 3D Ising rotation-invariance theorem with only the pinned inputs left

`isingSepDensity n` is a separated density of the 3D Ising limit at order `n`, from the
unconditional `separatedDensity_zero_holds` (#1198). `momentRotInv_ising3` is
`momentRotInv_all_pinned` with this density plugged in: its only hypotheses are the pinned
angular inputs `PinnedInputs` in every coordinate plane.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.AngularInduction

open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law.SepBlock
open StatMech.Ising.Scaling.SepDensity

/-- `2 < 3`. -/
theorem two_lt_three : 2 < 3 := by norm_num

/-- A separated density of the 3D Ising limit at order `n` (#1198, no hypotheses). -/
noncomputable def isingSepDensity (n : ℕ) : (Fin n → Fin 3 → ℝ) → ℝ :=
  (exists_isSepDensity_of_separatedDensity (separatedDensity_zero_holds n)).choose

theorem isSepDensity_isingSepDensity (n : ℕ) :
    IsSepDensity two_lt_three n (isingSepDensity n) :=
  (exists_isSepDensity_of_separatedDensity (separatedDensity_zero_holds n)).choose_spec

/-- In `d = 3` every coordinate plane has a third axis, so even orders are not vacuous either. -/
theorem twoConfig_nonzero_three {i j : Fin 3} (hij : i ≠ j) (m : ℕ) :
    ∃ c : TwoConfig 3 m i j, (∀ l, c.gm.g l ≠ 0) ∧ (∀ l, c.gp.g l ≠ 0) ∧
      (fun z => c.ρ (z i, z j) * c.fm z) ≠ 0 ∧ (fun z => c.ρ (z i, z j) * c.fp z) ≠ 0 := by
  have h3 : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide
  obtain ⟨k, hki, hkj⟩ := h3 i j hij
  exact twoConfig_nonzero hij hki hkj m

/-- **Rotation invariance of the 3D Ising limit** (`LatticeDefect.MomentRotInv`, all orders),
from the pinned angular inputs in every coordinate plane, for the density of #1198. -/
theorem momentRotInv_ising3
    (A : ∀ (i j : Fin 3) (hij : i ≠ j), PinnedInputs two_lt_three isingSepDensity hij) :
    ∀ k, MomentRotInv two_lt_three k :=
  momentRotInv_all_pinned two_lt_three isingSepDensity isSepDensity_isingSepDensity A

end StatMech.Ising.Scaling.AngularInduction
