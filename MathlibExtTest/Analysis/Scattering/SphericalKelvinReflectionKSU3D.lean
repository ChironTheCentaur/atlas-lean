/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D

open MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.norm_kelvin_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_kelvin_sub

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.kelvin_kelvin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kelvin_kelvin

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.kelvin_eq_self_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kelvin_eq_self_iff

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.norm_kelvin_sub_kelvin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_kelvin_sub_kelvin

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.norm_kelvin_sub_lt_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_kelvin_sub_lt_of_lt

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.lt_norm_kelvin_sub_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lt_norm_kelvin_sub_of_lt

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.log_norm_kelvin_sub_pole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms log_norm_kelvin_sub_pole

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.log_norm_kelvin_sub_center' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms log_norm_kelvin_sub_center

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.ksuWeight_kelvin_center' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ksuWeight_kelvin_center

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.exp_mul_log_norm_kelvin_sub_pole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_mul_log_norm_kelvin_sub_pole

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.not_exists_const_log_weight_moved_pole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_exists_const_log_weight_moved_pole

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.kelvin_ray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kelvin_ray

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.hasDerivAt_kelvinEven' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_kelvinEven

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.kelvinEven_hasDerivAt_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kelvinEven_hasDerivAt_iff

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.kelvinOdd_hasDerivAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kelvinOdd_hasDerivAt

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.d2_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms d2_mul

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.d2_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms d2_comp

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.laplacian_kelvin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_kelvin

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.laplacian_kelvin_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_kelvin_norm

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.schrodinger_kelvin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms schrodinger_kelvin

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.laplacian_coord_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_coord_sq

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.brief_kelvin_covariance_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms brief_kelvin_covariance_false

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.log_center_kelvin_invariant_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms log_center_kelvin_invariant_iff

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.kelvinLinWeight_kelvin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kelvinLinWeight_kelvin

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.deriv_eq_zero_of_inv_sq_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_eq_zero_of_inv_sq_invariant

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.kelvinLinWeight_radial_deriv_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kelvinLinWeight_radial_deriv_eq_zero

/-- Non-vacuity: the covariance applied to the concrete `u(z) = z₀²` at `x = (2, 0, 0)`. -/
example :
    Laplacian.laplacian
        (fun y : R3 => ‖y - 0‖⁻¹ * (fun w : R3 => w 0 * w 0) (kelvin 0 1 y))
        (EuclideanSpace.single 0 2) = 1 / 16 := by
  have hx : (EuclideanSpace.single 0 2 : R3) ≠ 0 := by
    intro h; have := congrArg (fun v : R3 => v 0) h; simp at this
  have hu : ContDiff ℝ 2 (fun w : R3 => w 0 * w 0) :=
    ((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).mul
      ((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff)
  rw [laplacian_kelvin_norm 1 hx hu.contDiffAt, laplacian_coord_sq]
  simp
  norm_num
