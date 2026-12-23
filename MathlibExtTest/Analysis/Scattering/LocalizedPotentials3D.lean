/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LocalizedPotentials3D

open MathlibExt.Analysis.Scattering.LocalizedPotentials3D

/--
info: 'MathlibExt.Analysis.Scattering.LocalizedPotentials3D.dotProduct_smul_one_mulVec'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dotProduct_smul_one_mulVec'

/--
info: 'MathlibExt.Analysis.Scattering.LocalizedPotentials3D.h1AnisoBilin_isoMat3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms h1AnisoBilin_isoMat3

/--
info: 'MathlibExt.Analysis.Scattering.LocalizedPotentials3D.isMeasurableAnisoElliptic_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isMeasurableAnisoElliptic_one

/--
info: 'MathlibExt.Analysis.Scattering.LocalizedPotentials3D.integrable_gradDot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_gradDot

/--
info: 'MathlibExt.Analysis.Scattering.LocalizedPotentials3D.integrable_weight_gradDot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_weight_gradDot

/--
info: 'MathlibExt.Analysis.Scattering.LocalizedPotentials3D.gradDot_self_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gradDot_self_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.LocalizedPotentials3D.regionEnergy_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms regionEnergy_eq

/--
info: 'MathlibExt.Analysis.Scattering.LocalizedPotentials3D.regionEnergy_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms regionEnergy_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.LocalizedPotentials3D.weakAnisoDtNPairingMeas_sub_le_bilin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weakAnisoDtNPairingMeas_sub_le_bilin

/--
info: 'MathlibExt.Analysis.Scattering.LocalizedPotentials3D.weakAnisoDtNPairingMeas_iso_sub_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weakAnisoDtNPairingMeas_iso_sub_ge

/--
info: 'MathlibExt.Analysis.Scattering.LocalizedPotentials3D.expHarm_eq_expTrig' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expHarm_eq_expTrig

/--
info: 'MathlibExt.Analysis.Scattering.LocalizedPotentials3D.contDiff_inner_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_inner_left

/--
info: 'MathlibExt.Analysis.Scattering.LocalizedPotentials3D.contDiff_expTrig' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_expTrig

/--
info: 'MathlibExt.Analysis.Scattering.LocalizedPotentials3D.contDiff_expHarm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_expHarm

/--
info: 'MathlibExt.Analysis.Scattering.LocalizedPotentials3D.fderiv_expTrig_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_expTrig_single

/--
info: 'MathlibExt.Analysis.Scattering.LocalizedPotentials3D.gradVec_expTrig' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gradVec_expTrig

/--
info: 'MathlibExt.Analysis.Scattering.LocalizedPotentials3D.divAnisoOpR_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms divAnisoOpR_one

/--
info: 'MathlibExt.Analysis.Scattering.LocalizedPotentials3D.sum_sq_coord_eq_norm_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_sq_coord_eq_norm_sq

/--
info: 'MathlibExt.Analysis.Scattering.LocalizedPotentials3D.inner_eq_coord_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_eq_coord_sum

/--
info: 'MathlibExt.Analysis.Scattering.LocalizedPotentials3D.divAnisoOpR_one_expHarm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms divAnisoOpR_one_expHarm

/--
info: 'MathlibExt.Analysis.Scattering.LocalizedPotentials3D.gradSq_expHarm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gradSq_expHarm

/--
info: 'MathlibExt.Analysis.Scattering.LocalizedPotentials3D.isAnisoElliptic_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isAnisoElliptic_one

/--
info: 'MathlibExt.Analysis.Scattering.LocalizedPotentials3D.weakAnisoDirichletLiftMeas_one_of_harmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weakAnisoDirichletLiftMeas_one_of_harmonic

/--
info: 'MathlibExt.Analysis.Scattering.LocalizedPotentials3D.h1AnisoBilin_isoMat3_embH1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms h1AnisoBilin_isoMat3_embH1

/--
info: 'MathlibExt.Analysis.Scattering.LocalizedPotentials3D.regionEnergy_expHarm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms regionEnergy_expHarm

/--
info: 'MathlibExt.Analysis.Scattering.LocalizedPotentials3D.exists_orth_same_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_orth_same_norm

/--
info: 'MathlibExt.Analysis.Scattering.LocalizedPotentials3D.continuous_expHarmDensity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_expHarmDensity

/--
info: 'MathlibExt.Analysis.Scattering.LocalizedPotentials3D.integrable_of_continuous_μBox3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_of_continuous_μBox3

/--
info: 'MathlibExt.Analysis.Scattering.LocalizedPotentials3D.indWeight_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms indWeight_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.LocalizedPotentials3D.indWeight_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms indWeight_le_one

/--
info: 'MathlibExt.Analysis.Scattering.LocalizedPotentials3D.measurable_indWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_indWeight

/--
info: 'MathlibExt.Analysis.Scattering.LocalizedPotentials3D.localized_potentials_halfspace_3D_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms localized_potentials_halfspace_3D_H1
