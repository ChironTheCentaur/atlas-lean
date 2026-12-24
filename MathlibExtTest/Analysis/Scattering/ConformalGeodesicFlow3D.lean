/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.conformalEnergy_deriv_spray_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformalEnergy_deriv_spray_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.conformalGeodesicFlow_energy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformalGeodesicFlow_energy

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.conformalGeodesicFlow_isGeodesic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformalGeodesicFlow_isGeodesic

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.conformalGeodesicFlow_eq_of_isGeodesic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformalGeodesicFlow_eq_of_isGeodesic

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.conformalGeodesicFlow_contDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformalGeodesicFlow_contDiff

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.conformalGeodesicFlow_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformalGeodesicFlow_flat

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.conformalGeodesicFlow_curved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformalGeodesicFlow_curved
