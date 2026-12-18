/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NovikovFarFieldExplicitWeights3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NovikovFarFieldExplicitWeights3D`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.NovikovFarFieldExplicitWeights3D

open MathlibExt.Analysis.Scattering.NovikovFarFieldExplicitWeights3D

/--
info: 'MathlibExt.Analysis.Scattering.NovikovFarFieldExplicitWeights3D.sqrtVol_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqrtVol_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NovikovFarFieldExplicitWeights3D.norm_cgoPlaneWaveL2_sub_cgoHerglotzL2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoPlaneWaveL2_sub_cgoHerglotzL2_le

/--
info: 'MathlibExt.Analysis.Scattering.NovikovFarFieldExplicitWeights3D.norm_cgoPlaneWaveL2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoPlaneWaveL2_le

/--
info: 'MathlibExt.Analysis.Scattering.NovikovFarFieldExplicitWeights3D.cgoHerglotz_pairing_eq_farFieldData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoHerglotz_pairing_eq_farFieldData

/--
info: 'MathlibExt.Analysis.Scattering.NovikovFarFieldExplicitWeights3D.norm_bilin_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_bilin_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.NovikovFarFieldExplicitWeights3D.norm_smul_bilin_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_smul_bilin_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.NovikovFarFieldExplicitWeights3D.norm_cgoPairing_sub_explicitFarFieldSum_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoPairing_sub_explicitFarFieldSum_le

/--
info: 'MathlibExt.Analysis.Scattering.NovikovFarFieldExplicitWeights3D.tendsto_explicitFarFieldSum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_explicitFarFieldSum

end MathlibExtTest.Analysis.Scattering.NovikovFarFieldExplicitWeights3D
