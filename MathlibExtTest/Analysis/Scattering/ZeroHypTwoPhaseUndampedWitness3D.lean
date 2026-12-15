/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ZeroHypTwoPhaseUndampedWitness3D

/-!
# Axiom Hygiene Tests for `ZeroHypTwoPhaseUndampedWitness3D` (`Step 47`)
-/

open MathlibExt.Analysis.Scattering.ZeroHypTwoPhaseUndampedWitness3D

/--
info: 'MathlibExt.Analysis.Scattering.ZeroHypTwoPhaseUndampedWitness3D.norm_lsResolvent_dampedAbsorption_absorbing_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_lsResolvent_dampedAbsorption_absorbing_le

/--
info: 'MathlibExt.Analysis.Scattering.ZeroHypTwoPhaseUndampedWitness3D.isUnit_dampedAbsorption_of_absorbing_joint_perturb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_dampedAbsorption_of_absorbing_joint_perturb

/--
info: 'MathlibExt.Analysis.Scattering.ZeroHypTwoPhaseUndampedWitness3D.isUnit_undamped_helmholtz3D_of_absorbing_perturb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_undamped_helmholtz3D_of_absorbing_perturb

/--
info: 'MathlibExt.Analysis.Scattering.ZeroHypTwoPhaseUndampedWitness3D.dampedAbsorption3D_undamped_opNorm_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dampedAbsorption3D_undamped_opNorm_lower_bound

/--
info: 'MathlibExt.Analysis.Scattering.ZeroHypTwoPhaseUndampedWitness3D.norm_dampedAbsorptionVolumeBilin3D_scaledBall_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_dampedAbsorptionVolumeBilin3D_scaledBall_le

/--
info: 'MathlibExt.Analysis.Scattering.ZeroHypTwoPhaseUndampedWitness3D.exists_zeroHyp_twoPhase_undamped_witness_of_contraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_zeroHyp_twoPhase_undamped_witness_of_contraction

/--
info: 'MathlibExt.Analysis.Scattering.ZeroHypTwoPhaseUndampedWitness3D.exists_zeroHyp_twoPhase_vacuum_to_undamped_helmholtz3D_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_zeroHyp_twoPhase_vacuum_to_undamped_helmholtz3D_witness
