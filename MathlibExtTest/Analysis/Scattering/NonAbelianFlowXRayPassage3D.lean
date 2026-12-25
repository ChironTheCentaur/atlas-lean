/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonAbelianFlowXRayPassage3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.NonAbelianFlowXRayPassage3D

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianFlowXRayPassage3D.flat_geodesic_poincare_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms flat_geodesic_poincare_2D

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianFlowXRayPassage3D.isBoundedContDiff_periodic_supp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isBoundedContDiff_periodic_supp

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianFlowXRayPassage3D.naFlow_transport_solution_of_equal_scattering_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms naFlow_transport_solution_of_equal_scattering_2D

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianFlowXRayPassage3D.naScattering_2D_gaugeEquiv_zeroHyp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms naScattering_2D_gaugeEquiv_zeroHyp

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianFlowXRayPassage3D.naScattering_3D_cube_gaugeEquiv_zeroHyp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms naScattering_3D_cube_gaugeEquiv_zeroHyp
