/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import Domains.Physics.FinalZeroHypothesisBeyondBornCapstone

/-!
# Tests for `Domains.Physics.FinalZeroHypothesisBeyondBornCapstone`
-/

open Domains.Physics.FinalZeroHypothesisBeyondBornCapstone

/--
info: 'Domains.Physics.FinalZeroHypothesisBeyondBornCapstone.oracleFree_finiteDim_multiFreq_package_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms oracleFree_finiteDim_multiFreq_package_ND

/--
info: 'Domains.Physics.FinalZeroHypothesisBeyondBornCapstone.exists_fup_closedBall_superEwald_contraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_fup_closedBall_superEwald_contraction

/--
info: 'Domains.Physics.FinalZeroHypothesisBeyondBornCapstone.exists_zeroHyp_fup_superEwald_yukawa3D_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_zeroHyp_fup_superEwald_yukawa3D_witness

/--
info: 'Domains.Physics.FinalZeroHypothesisBeyondBornCapstone.exists_zeroHyp_fup_superEwald_dampedHelmholtz3D_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_zeroHyp_fup_superEwald_dampedHelmholtz3D_witness

/--
info: 'Domains.Physics.FinalZeroHypothesisBeyondBornCapstone.zeroHypothesis_infiniteDim_3D_pde_package' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zeroHypothesis_infiniteDim_3D_pde_package

/--
info: 'Domains.Physics.FinalZeroHypothesisBeyondBornCapstone.crnt_highDim_gac_to_zeroHyp_yukawa3D_beyondBorn_tracking' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crnt_highDim_gac_to_zeroHyp_yukawa3D_beyondBorn_tracking

/--
info: 'Domains.Physics.FinalZeroHypothesisBeyondBornCapstone.crnt_highDim_gac_to_dampedHelmholtz3D_absorbing_tracking' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crnt_highDim_gac_to_dampedHelmholtz3D_absorbing_tracking

/--
info: 'Domains.Physics.FinalZeroHypothesisBeyondBornCapstone.atlas_final_zeroHypothesis_beyondBorn_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms atlas_final_zeroHypothesis_beyondBorn_capstone
