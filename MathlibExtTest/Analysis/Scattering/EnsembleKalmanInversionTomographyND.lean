/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.EnsembleKalmanInversionTomographyND

/-!
# Axiom-Hygiene Tests for `EnsembleKalmanInversionTomographyND`

Verifies that every theorem of the continuous-time EKI module (Track V, rung V2) depends
solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.EnsembleKalmanInversionTomographyND

open MathlibExt.Analysis.Scattering.EnsembleKalmanInversionTomographyND

/--
info: 'MathlibExt.Analysis.Scattering.EnsembleKalmanInversionTomographyND.ekiField_whiten' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ekiField_whiten

/--
info: 'MathlibExt.Analysis.Scattering.EnsembleKalmanInversionTomographyND.ensembleMean_sub_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ensembleMean_sub_const

/--
info: 'MathlibExt.Analysis.Scattering.EnsembleKalmanInversionTomographyND.sum_dev' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_dev

/--
info: 'MathlibExt.Analysis.Scattering.EnsembleKalmanInversionTomographyND.dev_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dev_mem

/--
info: 'MathlibExt.Analysis.Scattering.EnsembleKalmanInversionTomographyND.ekiField_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ekiField_mem

/--
info: 'MathlibExt.Analysis.Scattering.EnsembleKalmanInversionTomographyND.inner_residual_ekiField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_residual_ekiField

/--
info: 'MathlibExt.Analysis.Scattering.EnsembleKalmanInversionTomographyND.hasDerivAt_ensembleMean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_ensembleMean

/--
info: 'MathlibExt.Analysis.Scattering.EnsembleKalmanInversionTomographyND.hasDerivAt_dev' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_dev

/--
info: 'MathlibExt.Analysis.Scattering.EnsembleKalmanInversionTomographyND.hasDerivAt_residualEnergy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_residualEnergy

/--
info: 'MathlibExt.Analysis.Scattering.EnsembleKalmanInversionTomographyND.residualEnergy_antitoneOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms residualEnergy_antitoneOn

/--
info: 'MathlibExt.Analysis.Scattering.EnsembleKalmanInversionTomographyND.Spread.sum_inner_dev_ekiField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Spread.sum_inner_dev_ekiField

/--
info: 'MathlibExt.Analysis.Scattering.EnsembleKalmanInversionTomographyND.Spread.hasDerivAt_spreadEnergy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Spread.hasDerivAt_spreadEnergy

/--
info: 'MathlibExt.Analysis.Scattering.EnsembleKalmanInversionTomographyND.Spread.spreadEnergy_antitoneOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Spread.spreadEnergy_antitoneOn

/--
info: 'MathlibExt.Analysis.Scattering.EnsembleKalmanInversionTomographyND.norm_ensembleMean_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_ensembleMean_le

/--
info: 'MathlibExt.Analysis.Scattering.EnsembleKalmanInversionTomographyND.mem_of_flow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_of_flow

/--
info: 'MathlibExt.Analysis.Scattering.EnsembleKalmanInversionTomographyND.mem_mean_add_span_dev' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_mean_add_span_dev

/--
info: 'MathlibExt.Analysis.Scattering.EnsembleKalmanInversionTomographyND.residual_perp_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms residual_perp_const

/--
info: 'MathlibExt.Analysis.Scattering.EnsembleKalmanInversionTomographyND.norm_perp_le_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_perp_le_residual

/--
info: 'MathlibExt.Analysis.Scattering.EnsembleKalmanInversionTomographyND.Noise.norm_mean_residual_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Noise.norm_mean_residual_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.EnsembleKalmanInversionTomographyND.Noise.norm_member_residual_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Noise.norm_member_residual_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.EnsembleKalmanInversionTomographyND.Noise.noisy_mean_residual_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Noise.noisy_mean_residual_le

/--
info: 'MathlibExt.Analysis.Scattering.EnsembleKalmanInversionTomographyND.Noise.noisy_member_residual_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Noise.noisy_member_residual_le

/--
info: 'MathlibExt.Analysis.Scattering.EnsembleKalmanInversionTomographyND.contDiff_ekiField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_ekiField

/--
info: 'MathlibExt.Analysis.Scattering.EnsembleKalmanInversionTomographyND.exists_local_flow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_local_flow

end MathlibExtTest.Analysis.Scattering.EnsembleKalmanInversionTomographyND
