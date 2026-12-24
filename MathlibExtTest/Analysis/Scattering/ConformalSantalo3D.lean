/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalSantalo3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.santalo_flowBox' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms santalo_flowBox

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.santalo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms santalo

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.santaloMeasure_ae_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms santaloMeasure_ae_support

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.santaloMeasure_ae_inflowChord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms santaloMeasure_ae_inflowChord

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.santalo_volume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms santalo_volume

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.IsNonTrapping.band' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsNonTrapping.band

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.flowBox_cover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms flowBox_cover

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.injOn_flowBoxMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms injOn_flowBoxMap

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.det_flowBoxDeriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_flowBoxDeriv

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.santaloConst_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms santaloConst_ne_zero
