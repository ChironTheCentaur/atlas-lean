/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D

/-!
# 2D Green's function, very-weak scattered-field equation and uniqueness glue: API checks

Verifies the theorems of `MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D` and confirms
they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.HelmholtzGreenUniqueness2D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.fourier_laplacian_schwartz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.fourier_laplacian_schwartz

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.fourierInv_laplacian_schwartz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.fourierInv_laplacian_schwartz

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.integral_fourierInv_schwartz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.integral_fourierInv_schwartz

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.integral_dampedGreen2D_mul_schwartz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.integral_dampedGreen2D_mul_schwartz

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.laplacian_eq_zero_of_iteratedFDeriv_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.laplacian_eq_zero_of_iteratedFDeriv_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.hasCompactSupport_laplacian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.hasCompactSupport_laplacian

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.laplacian_comp_add_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.laplacian_comp_add_right

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.norm_dampedGreen2D_le_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.norm_dampedGreen2D_le_rpow

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.ae_ne_zero_R2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.ae_ne_zero_R2

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.integral_green2D_helmholtz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.integral_green2D_helmholtz

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.integral_green2D_sub_helmholtz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.integral_green2D_sub_helmholtz

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.integrable_indicator_rpow_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.integrable_indicator_rpow_ball

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.norm_green2D_le_greenMajorant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.norm_green2D_le_greenMajorant

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.greenMajorant_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.greenMajorant_eq

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.measurable_greenMajorant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.measurable_greenMajorant

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.exists_integral_greenMajorant_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.exists_integral_greenMajorant_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.continuous_laplacian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.continuous_laplacian

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.integrable_prod_green2D_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.integrable_prod_green2D_source

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.integral_volumePotential2D_helmholtz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.integral_volumePotential2D_helmholtz

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.green2D_sub_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.green2D_sub_comm

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.enorm_volumePotential2D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.enorm_volumePotential2D_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.memLp_volumePotential2D_of_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.memLp_volumePotential2D_of_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.scatteredField2D_isVeryWeakSol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.scatteredField2D_isVeryWeakSol

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.eq_zero_of_lsOp2D_eq_self_of_lsFarField2D_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.eq_zero_of_lsOp2D_eq_self_of_lsFarField2D_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.isUnit_one_sub_lsOp2D_of_lsFarField2D_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D.isUnit_one_sub_lsOp2D_of_lsFarField2D_eq_zero

end MathlibExtTest.Analysis.Scattering.HelmholtzGreenUniqueness2D
