/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NoisyDataPair3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NoisyDataPair3D`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.NoisyDataPair3D

open MathlibExt.Analysis.Scattering.NoisyDataPair3D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataPair3D.qMass_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms qMass_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataPair3D.qMass_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms qMass_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataPair3D.norm_dataSum_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_dataSum_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataPair3D.exactPairErr_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exactPairErr_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataPair3D.tendsto_exactPairErr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_exactPairErr

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataPair3D.norm_dataSum_farFieldData_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_dataSum_farFieldData_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataPair3D.norm_noisyPair_sub_cwPair_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_noisyPair_sub_cwPair_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataPair3D.one_le_cutExp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_le_cutExp

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataPair3D.sq_mul_exp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_mul_exp_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataPair3D.qMass_mul_qMass_noisyCut_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms qMass_mul_qMass_noisyCut_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataPair3D.tendsto_noisyCut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_noisyCut

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataPair3D.norm_noisyPair_noisyCut_sub_cwPair_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_noisyPair_noisyCut_sub_cwPair_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataPair3D.tendsto_noisyPairBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_noisyPairBound

end MathlibExtTest.Analysis.Scattering.NoisyDataPair3D
