/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PartialDataSingleFaceBoundaryGreen3D

open MathlibExt.Analysis.Scattering.PartialDataSingleFaceBoundaryGreen3D

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceBoundaryGreen3D.slicePt_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms slicePt_eq

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceBoundaryGreen3D.integral_eq_integral_slice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_eq_integral_slice

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceBoundaryGreen3D.integral_deriv_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_deriv_line

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceBoundaryGreen3D.countable_line_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms countable_line_sphere

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceBoundaryGreen3D.integral_upperHalf_slice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_upperHalf_slice

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceBoundaryGreen3D.integral_halfBall_euler_green' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_halfBall_euler_green

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceBoundaryGreen3D.integral_halfBall_euler_green_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_halfBall_euler_green_eq_zero
