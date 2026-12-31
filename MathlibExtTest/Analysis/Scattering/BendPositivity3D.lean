/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BendPositivity3D

/-!
# Tests for `BendPositivity3D` (bend positivity steps 2-3)
-/

namespace MathlibExtTest.Analysis.Scattering.BendPositivity3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (e)
open MathlibExt.Analysis.Scattering.BendPositivity3D

/-- The `η → 0` margin is the d-ceiling form `κ − d/((1 + d) r)`: at `κ = 1, r = d = 1`, `1/2`. -/
example : margin 1 0 1 1 0 0 = 1 / 2 := by
  simp [margin, capT2, capGap]; norm_num

/-- The cap hypotheses are meetable: `z = e₀`, `p = e₀` (`d = r = 1`, `η = η₂ = 0`) is on the cap,
and there the normals agree (`θ² ≤ 0`). -/
example : theta (e 0) (e 0) ^ 2 ≤ 0 := by
  have h2 : ‖(e 0 : E3)‖ = 1 := by simp [e]
  have h3 : ‖(e 0 + e 0 : E3)‖ = 2 := by
    rw [← two_smul ℝ, norm_smul, h2]; norm_num
  have := (cap_bounds (r := 1) (d := 1) (η := 0) (η₂ := 0) (z := e 0) (p := e 0) one_pos one_pos
    le_rfl le_rfl (by rw [h2]; norm_num) (by rw [h3]; norm_num) (by rw [h2]; norm_num)).2.2.2.1
  simpa using this

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.hessG_X' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hessG_X

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.hess_compare' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hess_compare

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.theta_sq_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms theta_sq_eq

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.cap_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cap_bounds

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.bend_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bend_ge

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.norm_fderiv_Ψ_tan_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_fderiv_Ψ_tan_ge

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.bend_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bend_lower

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.hconv_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hconv_of_mem

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.PolarBoxData.h1LocErr_of_class' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PolarBoxData.h1LocErr_of_class

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.abs_chr_G_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_chr_G_le

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.norm_gammaV_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_gammaV_le

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.norm_gammaV_le_class' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_gammaV_le_class

end MathlibExtTest.Analysis.Scattering.BendPositivity3D
