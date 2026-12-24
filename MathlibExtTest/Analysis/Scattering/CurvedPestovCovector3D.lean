/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovCovector3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.CurvedPestovStability3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStability3D.geoX_covecFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms geoX_covecFn

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStability3D.fibreProj_one_homExt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fibreProj_one_homExt

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStability3D.exists_wNormSq_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_wNormSq_lower_bound
