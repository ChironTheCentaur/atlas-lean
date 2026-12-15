/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import Domains.Physics.UltimateBeyondBornMultiFreqSpatialCapstone

/-!
# Axiom-Hygiene Tests for `Domains.Physics.UltimateBeyondBornMultiFreqSpatialCapstone`

Track A Central Spine **Step 36**: verifies that all seven flagship theorems depend strictly on
`[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace DomainsTest.Physics.UltimateBeyondBornMultiFreqSpatialCapstone

open Domains.Physics.UltimateBeyondBornMultiFreqSpatialCapstone

/--
info: 'Domains.Physics.UltimateBeyondBornMultiFreqSpatialCapstone.beyondBorn_spatialArray_package_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms beyondBorn_spatialArray_package_ND

/--
info: 'Domains.Physics.UltimateBeyondBornMultiFreqSpatialCapstone.multiFreq_beyondBorn_path_cert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiFreq_beyondBorn_path_cert

/--
info: 'Domains.Physics.UltimateBeyondBornMultiFreqSpatialCapstone.exists_multiFreq_bornToBeyondBorn_witness_cert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_multiFreq_bornToBeyondBorn_witness_cert

/--
info: 'Domains.Physics.UltimateBeyondBornMultiFreqSpatialCapstone.spatialArray_multiFreq_beyondBorn_cert_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spatialArray_multiFreq_beyondBorn_cert_ND

/--
info: 'Domains.Physics.UltimateBeyondBornMultiFreqSpatialCapstone.helmholtz3D_spatialArray_multiFreq_cert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz3D_spatialArray_multiFreq_cert

/--
info: 'Domains.Physics.UltimateBeyondBornMultiFreqSpatialCapstone.crnt_highDim_gac_to_helmholtz3D_multiFreq_spatial_tracking' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crnt_highDim_gac_to_helmholtz3D_multiFreq_spatial_tracking

/--
info: 'Domains.Physics.UltimateBeyondBornMultiFreqSpatialCapstone.atlas_ultimate_beyondBorn_multiFreq_spatial_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms atlas_ultimate_beyondBorn_multiFreq_spatial_capstone

end DomainsTest.Physics.UltimateBeyondBornMultiFreqSpatialCapstone
