/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovPhotonSphere3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.CurvedPestovPhotonSphere3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovPhotonSphere3D.convexFoliation_ball_outside' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms convexFoliation_ball_outside

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovPhotonSphere3D.exists_photonSphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_photonSphere

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovPhotonSphere3D.photonSphere_isTrajectory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms photonSphere_isTrajectory

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovPhotonSphere3D.flow_eq_circle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms flow_eq_circle

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovPhotonSphere3D.convexFoliation_and_not_nonTrappingOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms convexFoliation_and_not_nonTrappingOn
