/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.MultiAngleDampedHelmholtzZeroHypND

/-!
# Tests for `MathlibExt.Analysis.Scattering.MultiAngleDampedHelmholtzZeroHypND`
-/

open MathlibExt.Analysis.Scattering.MultiAngleDampedHelmholtzZeroHypND

/--
info: 'MathlibExt.Analysis.Scattering.MultiAngleDampedHelmholtzZeroHypND.norm_multiAngleDampedAbsorptionVolumeBilin3D_sub_damping_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_multiAngleDampedAbsorptionVolumeBilin3D_sub_damping_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiAngleDampedHelmholtzZeroHypND.isUnit_multiAngleDampedAbsorptionSystem3D_of_absorbing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_multiAngleDampedAbsorptionSystem3D_of_absorbing

/--
info: 'MathlibExt.Analysis.Scattering.MultiAngleDampedHelmholtzZeroHypND.isUnit_multiAngleDampedAbsorptionSystem3D_of_passive_quadrant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_multiAngleDampedAbsorptionSystem3D_of_passive_quadrant

/--
info: 'MathlibExt.Analysis.Scattering.MultiAngleDampedHelmholtzZeroHypND.exists_distortedBorn_leftInv_multiAngleDampedAbsorption3D_of_view_contraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_distortedBorn_leftInv_multiAngleDampedAbsorption3D_of_view_contraction

/--
info: 'MathlibExt.Analysis.Scattering.MultiAngleDampedHelmholtzZeroHypND.multiAngle_limiting_absorption_beyondBorn_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiAngle_limiting_absorption_beyondBorn_3D

/--
info: 'MathlibExt.Analysis.Scattering.MultiAngleDampedHelmholtzZeroHypND.multiAngle_absorbing_dampingAnnealing_to_undamped_helmholtz3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiAngle_absorbing_dampingAnnealing_to_undamped_helmholtz3D

/--
info: 'MathlibExt.Analysis.Scattering.MultiAngleDampedHelmholtzZeroHypND.twoPhase_vacuum_to_undamped_helmholtz3D_absorbing_solver' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoPhase_vacuum_to_undamped_helmholtz3D_absorbing_solver
