/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalExpOrigin3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.fderiv2_flowPos_time_space' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv2_flowPos_time_space

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.flowPos_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms flowPos_uniform

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.fderiv_expPolar_near_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_expPolar_near_zero

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.hasFDerivAt_expPolar_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_expPolar_zero

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.hasStrictFDerivAt_expPolar_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasStrictFDerivAt_expPolar_zero
