/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseBound3D

open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.measurableSet_sliceSupp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurableSet_sliceSupp

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.volume_sliceSupp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_sliceSupp_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.lintegral_inv_rpow_closedBall_lt_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_inv_rpow_closedBall_lt_top

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.phaseL3Const_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phaseL3Const_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.enorm_integral_inv_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms enorm_integral_inv_mul_le
