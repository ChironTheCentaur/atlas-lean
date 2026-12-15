/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SpatialArrayBeyondBornDBIMTomographyND

/-!
# Verification & Standard-Axiom Audit for `SpatialArrayBeyondBornDBIMTomographyND`

Track A Central Spine **Step 33**: verifies that all eight flagship theorems — beyond-Born literal
3D outgoing Helmholtz PDE & Sommerfeld radiation certificate, Born-ball equivalence, beyond-Born
Stage-2 frequency-array synthesis (ND & 3D), beyond-Born spatial-array Lepskii synthesis (ND & 3D),
all-dimension spatial-point-sensor-in beyond-Born triple-adaptive Galerkin DBIM, and literal 3D
Helmholtz spatial-point-sensor-in beyond-Born triple-adaptive Galerkin DBIM — depend strictly on
`[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace MathlibExtTest.Analysis.Scattering.SpatialArrayBeyondBornDBIMTomographyND

open MathlibExt.Analysis.Scattering.SpatialArrayBeyondBornDBIMTomographyND

/--
info: 'MathlibExt.Analysis.Scattering.SpatialArrayBeyondBornDBIMTomographyND.helmholtz3DBeyondBornPhysicalWavefieldCert_of_isUnit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz3DBeyondBornPhysicalWavefieldCert_of_isUnit

/--
info: 'MathlibExt.Analysis.Scattering.SpatialArrayBeyondBornDBIMTomographyND.helmholtz3DBeyondBornPhysicalWavefieldCert_iff_of_lt_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz3DBeyondBornPhysicalWavefieldCert_iff_of_lt_one

/--
info: 'MathlibExt.Analysis.Scattering.SpatialArrayBeyondBornDBIMTomographyND.norm_stage2SensorSynthND_sub_resolventForwardMap_ND_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_stage2SensorSynthND_sub_resolventForwardMap_ND_le

/--
info: 'MathlibExt.Analysis.Scattering.SpatialArrayBeyondBornDBIMTomographyND.norm_stage2SensorSynthND_sub_resolventForwardMap_3D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_stage2SensorSynthND_sub_resolventForwardMap_3D_le

/--
info: 'MathlibExt.Analysis.Scattering.SpatialArrayBeyondBornDBIMTomographyND.norm_spatialArrayLepskiiSensorSynthND_sub_resolventForwardMap_ND_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_spatialArrayLepskiiSensorSynthND_sub_resolventForwardMap_ND_le

/--
info: 'MathlibExt.Analysis.Scattering.SpatialArrayBeyondBornDBIMTomographyND.norm_spatialArrayLepskiiSensorSynthND_sub_resolventForwardMap_3D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_spatialArrayLepskiiSensorSynthND_sub_resolventForwardMap_3D_le

/--
info: 'MathlibExt.Analysis.Scattering.SpatialArrayBeyondBornDBIMTomographyND.spatialArray_beyondBorn_tripleAdaptive_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spatialArray_beyondBorn_tripleAdaptive_ND

/--
info: 'MathlibExt.Analysis.Scattering.SpatialArrayBeyondBornDBIMTomographyND.helmholtz3D_spatialArray_beyondBorn_tripleAdaptive_recon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz3D_spatialArray_beyondBorn_tripleAdaptive_recon

end MathlibExtTest.Analysis.Scattering.SpatialArrayBeyondBornDBIMTomographyND
