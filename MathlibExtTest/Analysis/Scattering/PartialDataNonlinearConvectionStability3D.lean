/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.PartialDataNonlinearConvectionStability3D

namespace MathlibExtTest.Analysis.Scattering.PartialDataNonlinearConvectionStability3D

open MathlibExt.Analysis.Scattering.PartialDataNonlinearConvectionStability3D

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataNonlinearConvectionStability3D.pdConvSchrod_multilinear_bound_of_DtN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pdConvSchrod_multilinear_bound_of_DtN

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataNonlinearConvectionStability3D.pdConvSchrod_hybrid_fourier_bounds_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pdConvSchrod_hybrid_fourier_bounds_3D

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataNonlinearConvectionStability3D.pdConvSchrod_weighted_log_Hminus1_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pdConvSchrod_weighted_log_Hminus1_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataNonlinearConvectionStability3D.detKernel_ge_cube_div_six' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms detKernel_ge_cube_div_six

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataNonlinearConvectionStability3D.partialData_nonlinear_convection_schrodinger_interior_log_Hminus1_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms partialData_nonlinear_convection_schrodinger_interior_log_Hminus1_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataNonlinearConvectionStability3D.partialData_nonlinear_convection_schrodinger_uniqueness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms partialData_nonlinear_convection_schrodinger_uniqueness_3D

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataNonlinearConvectionStability3D.concrete_partialData_nonlinear_convection_schrodinger_stability_witness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms concrete_partialData_nonlinear_convection_schrodinger_stability_witness_3D

end MathlibExtTest.Analysis.Scattering.PartialDataNonlinearConvectionStability3D
