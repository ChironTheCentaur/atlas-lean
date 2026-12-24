/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricLiouville3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.trace_fderiv_hamField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trace_fderiv_hamField

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.trace_fderiv_hamCutoffField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trace_fderiv_hamCutoffField

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.det_fderiv_hamFlow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_fderiv_hamFlow

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.volume_image_hamFlow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_image_hamFlow

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.volume_image_metricFlow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_image_metricFlow
