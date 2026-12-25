/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NonAbelianSmoothPestov3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.NonAbelianSmoothPestov3D

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianSmoothPestov3D.matPestov_identity_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matPestov_identity_2D

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianSmoothPestov3D.periodic_meanZero_L2_le_deriv_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms periodic_meanZero_L2_le_deriv_L2

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianSmoothPestov3D.periodic_deg1_cancellation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms periodic_deg1_cancellation

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianSmoothPestov3D.naSmooth_curved_2D_energy_ineq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms naSmooth_curved_2D_energy_ineq

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianSmoothPestov3D.naSmooth_curved_2D_gaugeEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms naSmooth_curved_2D_gaugeEquiv

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianSmoothPestov3D.naSmooth_3D_cube_gaugeEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms naSmooth_3D_cube_gaugeEquiv
