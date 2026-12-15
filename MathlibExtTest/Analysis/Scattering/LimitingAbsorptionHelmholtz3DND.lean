/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND

/-!
# Tests for `MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND`
-/

open MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND

/--
info: 'MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND.norm_dampedAbsorptionVolumeBilin3D_sub_damping_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_dampedAbsorptionVolumeBilin3D_sub_damping_le

/--
info: 'MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND.exists_distortedBorn_leftInv_undampedHelmholtz3D_of_nonvanishing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_distortedBorn_leftInv_undampedHelmholtz3D_of_nonvanishing

/--
info: 'MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND.tendsto_limiting_absorption_beyondBorn_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_limiting_absorption_beyondBorn_3D

/--
info: 'MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND.limiting_absorption_beyondBorn_dbim_tube_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms limiting_absorption_beyondBorn_dbim_tube_transfer

/--
info: 'MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND.tendsto_dampedFarFieldAmplitude3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_dampedFarFieldAmplitude3D

/--
info: 'MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND.tendsto_limiting_absorption_farFieldAmplitude3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_limiting_absorption_farFieldAmplitude3D

/--
info: 'MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND.dampingAnnealing_spatialArray_oracleFree_to_undamped_helmholtz3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dampingAnnealing_spatialArray_oracleFree_to_undamped_helmholtz3D

/--
info: 'MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND.absorbing_dampingAnnealing_to_undamped_helmholtz3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms absorbing_dampingAnnealing_to_undamped_helmholtz3D
