/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.W12StabRate3D

open MathlibExt.Analysis.Scattering.W12StabRate3D

/--
info: 'MathlibExt.Analysis.Scattering.W12StabRate3D.ballJ2_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ballJ2_lt_top

/--
info: 'MathlibExt.Analysis.Scattering.W12StabRate3D.hdotNegOneSq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hdotNegOneSq_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabRate3D.vMax_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms vMax_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.W12StabRate3D.norm_molV_ae_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_molV_ae_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabRate3D.integral_norm_molV_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_molV_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabRate3D.phiHdot_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms phiHdot_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.W12StabRate3D.integral_norm_phiT_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_phiT_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabRate3D.hdotNegOneSq_phiT_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hdotNegOneSq_phiT_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabRate3D.avgT_dirAvg_le_of_frameBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms avgT_dirAvg_le_of_frameBound

/--
info: 'MathlibExt.Analysis.Scattering.W12StabRate3D.lintegral_enorm_sq_eq_vec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_enorm_sq_eq_vec

/--
info: 'MathlibExt.Analysis.Scattering.W12StabRate3D.avg_trNormQT_le_ennreal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms avg_trNormQT_le_ennreal

/--
info: 'MathlibExt.Analysis.Scattering.W12StabRate3D.shape_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms shape_eq

/--
info: 'MathlibExt.Analysis.Scattering.W12StabRate3D.srcOmega_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms srcOmega_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.W12StabRate3D.srcBnd_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms srcBnd_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabRate3D.dV_le_dVOmega' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms dV_le_dVOmega

/--
info: 'MathlibExt.Analysis.Scattering.W12StabRate3D.vgMass_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms vgMass_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.W12StabRate3D.cstA_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cstA_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabRate3D.avg_trNormQT_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms avg_trNormQT_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabRate3D.avgT_dirAvg_le_of_frameBound_rot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms avgT_dirAvg_le_of_frameBound_rot

/--
info: 'MathlibExt.Analysis.Scattering.W12StabRate3D.avg_trNormQT_le_ennreal_rot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms avg_trNormQT_le_ennreal_rot

/--
info: 'MathlibExt.Analysis.Scattering.W12StabRate3D.shape_eq0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms shape_eq0

/--
info: 'MathlibExt.Analysis.Scattering.W12StabRate3D.avg_trNormQT_le_rot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms avg_trNormQT_le_rot
