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

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.kelvinOddDeriv_hasDerivAt_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kelvinOddDeriv_hasDerivAt_iff

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.kelvinOddProfile_hasDerivAt_near' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kelvinOddProfile_hasDerivAt_near

/-- Non-vacuity, positive: the radial harmonic `f(t) = 1 - 1/t` (zero on the unit sphere) has a
second-order-glued odd Kelvin reflection. -/
example : ∃ E, HasDerivAt (kelvinOddDeriv 1 (fun t => 1 - 1 / t) (fun t => 1 / t ^ 2)) E 1 := by
  have hf' : ∀ᶠ t in nhds (1 : ℝ), HasDerivAt (fun t : ℝ => 1 - 1 / t) (1 / t ^ 2) t := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    have := ((hasDerivAt_inv ht.ne').const_sub 1)
    convert this using 1
    · funext s; simp
    · field_simp
  have he : HasDerivAt (fun t : ℝ => 1 / t ^ 2) (-2) 1 := by
    have := (hasDerivAt_pow 2 (1 : ℝ)).inv (by norm_num)
    convert this using 1
    · funext s; simp
    · norm_num
  exact (kelvinOddDeriv_hasDerivAt_iff one_pos hf' he (by norm_num)).2 (by norm_num)

/-- Non-vacuity, negative: `f(t) = t - 1` vanishes on the sphere but is not radially harmonic
there, and its odd Kelvin reflection is NOT second-order glued. -/
example : ¬ ∃ E, HasDerivAt (kelvinOddDeriv 1 (fun t => t - 1) (fun _ => 1)) E 1 := by
  have hf' : ∀ᶠ t in nhds (1 : ℝ), HasDerivAt (fun t : ℝ => t - 1) 1 t :=
    Filter.Eventually.of_forall fun t => (hasDerivAt_id' t).sub_const 1
  rw [kelvinOddDeriv_hasDerivAt_iff one_pos hf' (hasDerivAt_const 1 (1 : ℝ)) (by norm_num)]
  norm_num

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.norm_sphProj_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sphProj_sub

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.d2_sphProj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms d2_sphProj

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.d2_comp_sphProj_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms d2_comp_sphProj_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.laplacian_of_vanish_on_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_of_vanish_on_sphere

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.laplacian_eq_radial_of_vanish_on_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_eq_radial_of_vanish_on_sphere

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.kelvinOdd_secondOrder_of_pde' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kelvinOdd_secondOrder_of_pde

/-- Non-vacuity of the 3D link: `u(y) = ‖y‖² - 1` is smooth and vanishes on the unit sphere. -/
example : (1 : ℝ) ^ 2 * Laplacian.laplacian (fun y : R3 => (‖y‖ ^ 2 - 1 : ℝ))
      (EuclideanSpace.single 0 1) =
    fderiv ℝ (fderiv ℝ (fun y : R3 => (‖y‖ ^ 2 - 1 : ℝ))) (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 0 1 - 0) (EuclideanSpace.single 0 1 - 0) +
      2 * fderiv ℝ (fun y : R3 => (‖y‖ ^ 2 - 1 : ℝ)) (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 0 1 - 0) := by
  refine laplacian_of_vanish_on_sphere one_pos (by simp) ?_ ?_
  · exact (contDiff_norm_sq ℝ).contDiffAt.sub contDiffAt_const
  · intro y hy; rw [sub_zero] at hy; simp only [hy]; norm_num

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.hasFDerivAt_sphGlue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_sphGlue

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.contDiffAt_sphGlue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiffAt_sphGlue

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.fderiv_of_vanish_on_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_of_vanish_on_sphere

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.fderiv_oddKelvin_of_vanish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_oddKelvin_of_vanish

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.d2_oddKelvin_of_vanish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms d2_oddKelvin_of_vanish

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.bilin_ext_of_diag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bilin_ext_of_diag

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.contDiffAt_kelvinOddGlue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiffAt_kelvinOddGlue

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.laplacian_kAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_kAmp

/-- Non-vacuity of full `C²` gluing with nonzero data: `u(y) = 1 - 1/‖y‖` is `C²` off the
origin, vanishes on the unit sphere and is harmonic there, so its odd Kelvin reflection is
`C²` off the origin. -/
example : ∀ x : R3, x ≠ 0 →
    ContDiffAt ℝ 2 (kelvinOddGlue 0 1 ((fun _ => (1 : ℝ)) - kAmp 0)) x := by
  refine contDiffAt_kelvinOddGlue one_pos (q := fun _ => 0)
    (fun y hy => contDiffAt_const.sub (contDiffAt_kAmp hy)) ?_ ?_
  · intro y hy; rw [sub_zero] at hy; simp [kAmp, hy]
  · intro y hy
    have hy0 : y ≠ 0 := by intro h; rw [h] at hy; simp at hy
    rw [ContDiffAt.laplacian_sub contDiffAt_const (contDiffAt_kAmp hy0), laplacian_kAmp hy0]
    simp

/-- The data above is not identically zero: `u(2,0,0) = 1/2`. -/
example : (((fun _ => (1 : ℝ)) - kAmp (0 : R3) : R3 → ℝ)) (EuclideanSpace.single 0 2) = 1 / 2 := by
  simp [kAmp]; norm_num
