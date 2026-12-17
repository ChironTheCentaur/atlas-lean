/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D

/-!
# Quantum Stark scattering by a linear potential in `ℝ³`: API Checks

Verifies that every theorem of `MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D`
depends only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D

open MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D

/--
info: 'MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D.norm_add_smul_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_add_smul_sq

/--
info: 'MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D.starkPhase_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms starkPhase_add

/--
info: 'MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D.starkProp_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms starkProp_zero

/--
info: 'MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D.starkProp_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms starkProp_add

/--
info: 'MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D.norm_starkProp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_starkProp

/--
info: 'MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D.integral_norm_sq_starkProp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_sq_starkProp

/--
info: 'MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D.memLp_two_starkProp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_two_starkProp

/--
info: 'MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D.hasDerivAt_starkPhase_time' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_starkPhase_time

/--
info: 'MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D.hasDerivAt_starkPhase_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_starkPhase_shift

/--
info: 'MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D.starkProp_schrodinger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms starkProp_schrodinger

/--
info: 'MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D.starkPhase_sub_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms starkPhase_sub_smul

/--
info: 'MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D.starkWave_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms starkWave_eq

/--
info: 'MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D.starkWave_eq_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms starkWave_eq_gauge

/--
info: 'MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D.hasDerivAt_expPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_expPhase

/--
info: 'MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D.deriv2_expPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv2_expPhase

/--
info: 'MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D.coordLap_starkWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coordLap_starkWave

/--
info: 'MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D.starkWave_schrodinger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms starkWave_schrodinger

/--
info: 'MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D.hasDerivAt_starkTraj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_starkTraj

/--
info: 'MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D.smul_starkDyson_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms smul_starkDyson_eq

/--
info: 'MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D.exists_abs_le_of_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_abs_le_of_norm_le

/--
info: 'MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D.tendsto_starkDyson' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_starkDyson

/--
info: 'MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D.integrable_of_bounded_of_compact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_of_bounded_of_compact

/--
info: 'MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D.continuous_fourierChar_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_fourierChar_smul

/--
info: 'MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D.fourier_eq_slab_xray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_eq_slab_xray

/--
info: 'MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D.exists_unit_perp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_unit_perp

/--
info: 'MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D.fourier_sub_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_sub_eq

/--
info: 'MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D.eq_of_fourier_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_fourier_eq

/--
info: 'MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D.eq_of_xray_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_xray_eq

/--
info: 'MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D.not_parallel_of_inner_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_parallel_of_inner_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D.eq_of_starkDyson_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_starkDyson_eq

/--
info: 'MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D.quantumStarkLinearPotentialScattering3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quantumStarkLinearPotentialScattering3D

end MathlibExtTest.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D
