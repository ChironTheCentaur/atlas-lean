/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D

namespace MathlibExtTest.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D

open MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.exists_unique_convSchrod_fixedPoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_unique_convSchrod_fixedPoint

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.weakConvSchrodDtN_alessandrini' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weakConvSchrodDtN_alessandrini

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.fin_inclusion_exclusion_pow_mul_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fin_inclusion_exclusion_pow_mul_sum

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.convSchrod_fourier_bound_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms convSchrod_fourier_bound_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.nonlinear_convection_schrodinger_log_Hminus1_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonlinear_convection_schrodinger_log_Hminus1_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.nonlinear_convection_schrodinger_uniqueness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonlinear_convection_schrodinger_uniqueness_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.concrete_nonlinear_convection_schrodinger_stability_witness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms concrete_nonlinear_convection_schrodinger_stability_witness_3D

end MathlibExtTest.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D
