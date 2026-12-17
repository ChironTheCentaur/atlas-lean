/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D

/-!
# 2D homogeneous energy identity (zero far field in passive media): API checks

Verifies the theorems of `MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D` and confirms
they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.HomogeneousFarFieldVanishing2D

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.lintegral_mul_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.lintegral_mul_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.memLp_two_integral_mul_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.memLp_two_integral_mul_sub

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.lorentzian2D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.lorentzian2D_pos

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.continuous_lorentzian2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.continuous_lorentzian2D

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.dampedDen2D_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.dampedDen2D_eq

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.im_conj_div_dampedDen2D_mul_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.im_conj_div_dampedDen2D_mul_self

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.damped_pairing2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.damped_pairing2D

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.hasDerivAt_lorentzian2DAntideriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.hasDerivAt_lorentzian2DAntideriv

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.integral_Ioc_lorentzian2D_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.integral_Ioc_lorentzian2D_mul

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.tendsto_lorentzArg_atTop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.tendsto_lorentzArg_atTop

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.integrableOn_Ioi_lorentzian2D_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.integrableOn_Ioi_lorentzian2D_mul

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.tendsto_lorentzian2D_radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.tendsto_lorentzian2D_radial

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.integral_R2_eq_polar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.integral_R2_eq_polar

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.norm_fourier_le_integral_norm2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.norm_fourier_le_integral_norm2D

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.integrable_lorentzian2D_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.integrable_lorentzian2D_norm

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.tendsto_lorentzian2D_fourier_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.tendsto_lorentzian2D_fourier_sq

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.greenBoundConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.greenBoundConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.norm_dampedGreen2D_le_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.norm_dampedGreen2D_le_rpow

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.norm_green2D_le_rpow_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.norm_green2D_le_rpow_half

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.integrable_invNormBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.integrable_invNormBall

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.invNormBall_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.invNormBall_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.norm_kernel_mul_source_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.norm_kernel_mul_source_le

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.integral_majorant_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.integral_majorant_eq

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.tendsto_damped_pairing2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.tendsto_damped_pairing2D

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.lsFarField2D_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.lsFarField2D_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.norm_sq_lsFarField2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.norm_sq_lsFarField2D

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.continuous_lsFarField2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.continuous_lsFarField2D

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.integrable_conj_mul_eta_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.integrable_conj_mul_eta_mul

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.im_conj_mul_eta_mul_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.im_conj_mul_eta_mul_self

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.im_integral_conj_mul_eta_mul_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.im_integral_conj_mul_eta_mul_self

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.pairing_eq_of_homogeneous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.pairing_eq_of_homogeneous

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.homogeneous_energy_identity2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.homogeneous_energy_identity2D

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.lsFarField2D_eq_zero_of_homogeneous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.lsFarField2D_eq_zero_of_homogeneous

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.scatteredField2D_eq_zero_of_homogeneous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.scatteredField2D_eq_zero_of_homogeneous

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.eq_zero_of_homogeneous_of_absorbing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.eq_zero_of_homogeneous_of_absorbing

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.isUnit_one_sub_lsOp2D_of_absorbing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.isUnit_one_sub_lsOp2D_of_absorbing

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.isUnit_one_sub_lsOp2D_of_passive_of_farField_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.isUnit_one_sub_lsOp2D_of_passive_of_farField_uniqueness

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.isUnit_one_sub_lsOp2D_of_passive_of_exterior_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D.isUnit_one_sub_lsOp2D_of_passive_of_exterior_uniqueness

end MathlibExtTest.Analysis.Scattering.HomogeneousFarFieldVanishing2D
