/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND

/-!
# Axiom-Hygiene Tests for `ForwardFieldDownstreamPassive3DND`

Verifies that every theorem of the link-1 downstream corollaries module (DT closure link 1, rewiring)
depends solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.ForwardFieldDownstreamPassive3DND

open MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND.isUnit_one_sub_dampedAbsorptionHelmholtz3DSystem_zero_G_of_passive_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_one_sub_dampedAbsorptionHelmholtz3DSystem_zero_G_of_passive_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND.isUnit_one_sub_multiAngleHelmholtz3DSystem_G_of_passive_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_one_sub_multiAngleHelmholtz3DSystem_G_of_passive_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND.ae_restrict_lInfToSupportedL2ND_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_restrict_lInfToSupportedL2ND_eq

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND.isUnit_one_sub_multiAngleHelmholtz3DSystem_G_lInf_of_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_one_sub_multiAngleHelmholtz3DSystem_G_lInf_of_passive

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND.isUnit_one_sub_multiAngleHelmholtz3DSystem_G_I_smul_of_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_one_sub_multiAngleHelmholtz3DSystem_G_I_smul_of_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND.farFieldAmplitude3D_reciprocity_of_passive_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldAmplitude3D_reciprocity_of_passive_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND.generalized_optical_theorem_3D_of_passive_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms generalized_optical_theorem_3D_of_passive_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND.optical_theorem_lossless_3D_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms optical_theorem_lossless_3D_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND.forward_extinction_controls_total_scattering_3D_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms forward_extinction_controls_total_scattering_3D_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND.no_invisible_absorbing_scatterer_3D_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms no_invisible_absorbing_scatterer_3D_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND.no_invisible_passive_absorbing_scatterer_of_ne_zero_3D_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms no_invisible_passive_absorbing_scatterer_of_ne_zero_3D_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND.generalized_optical_relation_3D_of_passive_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms generalized_optical_relation_3D_of_passive_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND.generalized_optical_relation_lossless_3D_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms generalized_optical_relation_lossless_3D_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND.planeWaveTotalField3D_lippmannSchwinger_of_passive_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWaveTotalField3D_lippmannSchwinger_of_passive_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND.herglotzWavefield3D_lippmannSchwinger_of_passive_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms herglotzWavefield3D_lippmannSchwinger_of_passive_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND.scatteringMatrix3D_herglotz_energy_identity_of_passive_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scatteringMatrix3D_herglotz_energy_identity_of_passive_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND.scatteringMatrix3D_norm_sq_eq_of_passive_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scatteringMatrix3D_norm_sq_eq_of_passive_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND.farFieldOp3D_adjoint_eq_reciprocity_of_passive_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldOp3D_adjoint_eq_reciprocity_of_passive_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND.scatteringMatrix3D_adjoint_eq_reciprocity_of_passive_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scatteringMatrix3D_adjoint_eq_reciprocity_of_passive_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND.scatteringMatrix3D_contractive_of_passive_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scatteringMatrix3D_contractive_of_passive_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND.scatteringMatrix3D_mem_unitary_of_lossless_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scatteringMatrix3D_mem_unitary_of_lossless_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND.farFieldOp3D_isStarNormal_of_lossless_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldOp3D_isStarNormal_of_lossless_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND.scatteringMatrix3D_and_farFieldOp3D_eigenvalue_circle_of_lossless_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scatteringMatrix3D_and_farFieldOp3D_eigenvalue_circle_of_lossless_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND.helmholtz3DBeyondBornPhysicalWavefieldCert_of_dampedAbsorption_zero_of_passive_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz3DBeyondBornPhysicalWavefieldCert_of_dampedAbsorption_zero_of_passive_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND.exists_distortedBorn_leftInv_undampedHelmholtz3D_of_nonvanishing_of_passive_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_distortedBorn_leftInv_undampedHelmholtz3D_of_nonvanishing_of_passive_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND.limiting_absorption_beyondBorn_wavefield_and_forwardMap_of_passive_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms limiting_absorption_beyondBorn_wavefield_and_forwardMap_of_passive_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND.tendsto_limiting_absorption_beyondBorn_3D_of_passive_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_limiting_absorption_beyondBorn_3D_of_passive_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND.limiting_absorption_beyondBorn_dbim_tube_transfer_of_passive_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms limiting_absorption_beyondBorn_dbim_tube_transfer_of_passive_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND.tendsto_limiting_absorption_farFieldAmplitude3D_of_passive_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_limiting_absorption_farFieldAmplitude3D_of_passive_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND.multiAngle_limiting_absorption_beyondBorn_3D_of_passive_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiAngle_limiting_absorption_beyondBorn_3D_of_passive_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND.multiAngle_absorbing_dampingAnnealing_to_undamped_helmholtz3D_of_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiAngle_absorbing_dampingAnnealing_to_undamped_helmholtz3D_of_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND.tendsto_limiting_absorption_exterior_3D_of_passive_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_limiting_absorption_exterior_3D_of_passive_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND.tendsto_multiAngle_limiting_absorption_exterior_3D_of_passive_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_multiAngle_limiting_absorption_exterior_3D_of_passive_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND.helmholtz3DBeyondBornPhysicalWavefieldCert_of_isUnit_of_passive_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz3DBeyondBornPhysicalWavefieldCert_of_isUnit_of_passive_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND.helmholtz3D_spatialArray_beyondBorn_tripleAdaptive_recon_of_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz3D_spatialArray_beyondBorn_tripleAdaptive_recon_of_passive

end MathlibExtTest.Analysis.Scattering.ForwardFieldDownstreamPassive3DND
