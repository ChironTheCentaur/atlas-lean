/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalPolarExp3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.flow_smul_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms flow_smul_eq

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.expPolar_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expPolar_smul

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.inner_polarDir_fderiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_polarDir_fderiv

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.expPolar_fderiv_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expPolar_fderiv_inner

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.norm_fderiv_le_of_polar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fderiv_le_of_polar
