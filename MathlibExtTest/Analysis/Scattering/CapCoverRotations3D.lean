/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.CapCoverRotations3D

/-!
# Tests for `CapCoverRotations3D`: non-vacuity and controls
-/

namespace MathlibExtTest.CapCoverRotations3D

open MathlibExt.Analysis.Scattering.CapCoverRotations3D
open MathlibExt.Analysis.Scattering.CapCoverCones3D (coneP)
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (Ψ e region)

/-- `rotTo` at `e₁` moves `e₀` to `e₁` (a non-trivial frame). -/
theorem rotTo_e1 : rotTo (e 1) (e 0) = e 1 := rotTo_e0 (by simp [e])

/-- **Control**: the unit hypothesis of `rotTo_e0` is needed; an isometry cannot take the unit
`e₀` to `2 e₁`. -/
theorem no_isometry_to_two (O : E3 ≃ₗᵢ[ℝ] E3) : O (e 0) ≠ (2 : ℝ) • e 1 := by
  intro h
  have h1 := congrArg norm h
  rw [O.norm_map, norm_e0, norm_smul] at h1
  simp [e] at h1
  norm_num at h1

/-- **Non-vacuity of (P1) at a rotated direction** (`u = e₁`, `r = 1`, `d = 1`, `η = 1/10`,
`r_hi = 1`, `h = η₂ = 1/40`). -/
theorem p1_rot_instance :
    coneP (e 1) (1 - (1 + 1) / (4 * 1 * 1) * (1 / 10)) (1 - 1 / 10 / 2) (1 + 1 / 40) ⊆
      Ψ (rotTo (e 1)) 1 1 (1 / 10) '' region (rotTo (e 1)) 1 1 (1 / 10) (1 / 40) :=
  coneP_subset_region_explicit (by simp [e]) one_pos le_rfl one_pos le_rfl (by norm_num)
    (by norm_num) (by norm_num) le_rfl

/-- The level cover at `γ = 1/2` exists (non-vacuity of `exists_level_dirs`). -/
theorem level_dirs_instance : ∃ s : Finset E3, (∀ u ∈ s, ‖u‖ = 1) ∧
    {z : E3 | 1 < ‖z‖ ∧ ‖z‖ < 2} ⊆ ⋃ u ∈ s, coneP u (1 / 2) 1 2 :=
  exists_level_dirs (by norm_num) zero_le_one

/--
info: 'MathlibExt.Analysis.Scattering.CapCoverRotations3D.rotTo_e0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rotTo_e0

/--
info: 'MathlibExt.Analysis.Scattering.CapCoverRotations3D.coneP_subset_region_explicit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coneP_subset_region_explicit

/--
info: 'MathlibExt.Analysis.Scattering.CapCoverRotations3D.exists_level_dirs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_level_dirs

/--
info: 'MathlibExtTest.CapCoverRotations3D.p1_rot_instance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms p1_rot_instance

end MathlibExtTest.CapCoverRotations3D
