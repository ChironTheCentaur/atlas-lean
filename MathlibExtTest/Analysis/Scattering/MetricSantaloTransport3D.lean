/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricSantaloTransport3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.MetricSantaloTransport3D

/--
info: 'MathlibExt.Analysis.Scattering.MetricSantaloTransport3D.lintegral_qbranch_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_qbranch_transport

/--
info: 'MathlibExt.Analysis.Scattering.MetricSantaloTransport3D.qmin_eq_of_tangential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms qmin_eq_of_tangential

/--
info: 'MathlibExt.Analysis.Scattering.MetricSantaloTransport3D.lintegral_inflowFibre_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_inflowFibre_transport

/--
info: 'MathlibExt.Analysis.Scattering.MetricSantaloTransport3D.lintegral_santaloFace_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_santaloFace_transport

/--
info: 'MathlibExt.Analysis.Scattering.MetricSantaloTransport3D.volume_eq_of_travelTime_eq_tangential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_eq_of_travelTime_eq_tangential

/--
info: 'MathlibExt.Analysis.Scattering.MetricSantaloTransport3D.volume_eq_of_unitTravelTime_eq_tangential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_eq_of_unitTravelTime_eq_tangential
