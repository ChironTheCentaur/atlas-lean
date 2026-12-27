/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.PhysicalFarFieldMasterTheorem
public import MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D
public import MathlibExt.Analysis.Scattering.ExplicitResolventBound3D
public import MathlibExt.Analysis.Scattering.NoisyDataPair3D
public import MathlibExt.Analysis.Scattering.LimitedApertureFarField3D
public import MathlibExt.Analysis.Scattering.ForwardFieldUniformBandL23DND
public import MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D
public import MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D
public import MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND
public import MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
public import MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D
public import MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyMasterClosureV2
public import MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyMasterClosureV3
public import MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyMasterClosureV4
public import MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyTrueClosure
public import MathlibExt.Analysis.Scattering.ElementaryWiring2D
public import MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D
public import MathlibExt.Analysis.Scattering.ElementaryConstants3D
public import MathlibExt.Analysis.Scattering.ElementaryWiring3D
public import MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon

/-!
# Diffraction tomography capstone suite: integration test

Imports the physical diffraction tomography capstones together in one environment and checks:

* every capstone statement elaborates next to the others (one conjunction `capstoneSuite`, so a
  name clash, a broken import or a changed statement shape fails here);
* the whole suite uses only the standard axioms (one `#print axioms`);
* none of the capstones is deprecated: referring to each emits no warning. The control
  `closedForm_nonlinear_diffraction_tomography_master_theorem` (deprecated in #801 because its
  `hnorm` hypothesis is false for every bounded aperture, #728) shows the probe does fire.

Capstones: physical far-field master theorem with the 2D pillars (#801), data-only
reconstruction on `S² × S²` (#805), explicit resolvent bound and explicit noisy rate (#808),
noisy complex-wave pairings (#809), limited-aperture uniqueness (#810), uniform resonance-free
band (#795), physical box duality for bounded and `L²` contrasts (#784), damped and real-`k`
non-resonance for passive media (#785), and plane-wave uniqueness from Property C (#783) with
its passive corollary (#750). Added with the version-2 master closure: both master closures
(#817 and version 2) and every theorem they cite, the explicit noise threshold (#814),
data-only reconstruction for active and `L²` contrasts (#818), limited-aperture data-only
reconstruction (#812), and the uniform noisy pairings and face tails (#811). Added with the
version-3 grand master closure: that closure and the theorems it adds, the explicit 2D noisy
log stability (#854), the 3D noisy data-only reconstruction rate and its limit (#849), and
limited-aperture log stability (#827). Added with the version-4 grand master closure: that
closure and the theorems it adds, noisy data-only reconstruction from caps (#858) and for active
contrasts on a uniform band (#860), 2D limited-aperture uniqueness and log stability (#861), and
the Born branch from caps with the cap-data instability witnesses (#863). Added with the Track AF
true closure: that closure and the Track AF headlines it cites, weighted-`L²` admissibility
(#879), the choice-free Tikhonov solver (#883), choice-free spatial `L²(ℝ³)` inversion (#885),
choice-free cap continuation (#884) and limited-aperture reconstruction (#886), elementary 2D
constants (#874), 2D data-only reconstruction (#873), abstract, 3D and 2D nonlinear Mandache
optimality (#870, #875, #876), active non-resonant media (#877) and Sobolev-scaling stability
exponents (#881). Added with the Track AG fold into the true closure: the Track AG headlines it
cites, elementary 2D constants in the data-only reconstruction, Mandache and Sobolev bounds
(#892), elementary 3D cutoff and resolvent bounds with the elementary explicit 3D capstone
(#894), and the explicit CGO frame (#893), elementary 3D constants wired downstream
(#899, AG5), and elementary 2D forward/Mandache and zero-existential 3D Mandache (#900, AG6).
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.DiffractionTomographyCapstoneSuite

open MathlibExt.Analysis.Scattering
open GlobalNonlinearDiffractionTomography
  (closedForm_nonlinear_diffraction_tomography_master_theorem)
open PhysicalDiffractionTomographyMasterClosure3D2D
  (physical_diffraction_tomography_master_closure_3D_2D)
open PhysicalDiffractionTomographyMasterClosureV2
  (physical_diffraction_tomography_master_closure_v2)
open PhysicalDiffractionTomographyMasterClosureV3
  (physical_diffraction_tomography_master_closure_v3)
open PhysicalDiffractionTomographyMasterClosureV4
  (physical_diffraction_tomography_master_closure_v4)
open PhysicalDiffractionTomographyTrueClosure
  (physical_diffraction_tomography_true_closure)

/-- All capstones, stated together. -/
theorem capstoneSuite :
    type_of% @PhysicalFarFieldMasterTheorem.physical_master_theorem ∧
    type_of% @PhysicalFarFieldMasterTheorem.physical_master_theorem_with_2D_helmholtz ∧
    type_of% @PhysicalFarFieldMasterTheorem.physical_master_theorem_with_2D_bounded ∧
    type_of% @NovikovDataOnlyReconstruction3D.physical_diffraction_tomography_dataOnly_sphere_3D ∧
    type_of% @ExplicitResolventBound3D.explicitResolventBoundPassive ∧
    type_of% @ExplicitResolventBound3D.physical_diffraction_tomography_3D_rate_explicit ∧
    type_of% @NoisyDataPair3D.norm_noisyPair_noisyCut_sub_cwPair_le ∧
    type_of% @NoisyDataPair3D.tendsto_noisyPairBound ∧
    type_of% @LimitedApertureFarField3D.limitedAperture_uniqueness_of_passive ∧
    type_of% @ForwardFieldUniformBandL23DND.planeWave_farField_uniqueness_uniform_band ∧
    type_of% @ForwardFieldUniformBandL23DND.planeWave_farField_uniqueness_near ∧
    type_of% @PhysicalFieldRegularity3D.farField_cgo_eq_of_matching_box_cauchy_data_3D_physical ∧
    type_of%
      @PhysicalFieldRegularity3D.norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D_physical ∧
    type_of% @PhysicalFieldRegularityL23D.farField_cgo_eq_of_matching_box_cauchy_data_3D_L2 ∧
    type_of%
      @PhysicalFieldRegularityL23D.norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D_L2 ∧
    type_of% @PassiveDampedNonResonance3DND.not_mem_lsResonanceSet_of_passive ∧
    type_of% @PassiveDampedNonResonance3DND.not_mem_lsResonanceSet_of_passive_real ∧
    type_of% @RungeDensityPropertyC3D.rammPropertyC_holds ∧
    type_of% @RungeDensityPropertyC3D.planeWave_farField_uniqueness ∧
    type_of% @PlaneWaveUniquenessPassive3D.planeWave_farField_uniqueness_of_passive ∧
    type_of% @physical_diffraction_tomography_master_closure_3D_2D ∧
    type_of% @physical_diffraction_tomography_master_closure_v2 ∧
    type_of% @ExplicitNoisyStabilityThreshold3D.physical_diffraction_tomography_3D_rate_threshold ∧
    type_of%
      @ExplicitNoisyStabilityThreshold3D.norm_sub_le_rate_of_noisy_farField_explicitThreshold ∧
    type_of% @ExplicitNoisyStabilityThreshold3D.explicitNoiseThreshold_pos ∧
    type_of% @NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_active_3D ∧
    type_of%
      @NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_active_sphere_3D ∧
    type_of% @NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_generic_3D ∧
    type_of% @NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_uniformBand_3D ∧
    type_of%
      @NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_uniformBand_LInf_3D ∧
    type_of% @NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_L2_3D ∧
    type_of% @NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_L2_generic_3D ∧
    type_of%
      @NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_L2_uniformBand_3D ∧
    type_of% @LimitedApertureReconstruction3D.limitedAperture_dataOnly_reconstruction_3D ∧
    type_of% @LimitedApertureReconstruction3D.capReconstruction_congr ∧
    type_of% @NoisyFacePairBounds3D.norm_noisyPair_uniformCut_sub_cwPair_le ∧
    type_of% @NoisyFacePairBounds3D.tendsto_uniformPairBound ∧
    type_of% @NoisyFacePairBounds3D.norm_faceIntegral_tail_le ∧
    type_of% @NoisyFacePairBounds3D.tendsto_faceTailBound ∧
    type_of% @ForwardFieldGenericFrequencyL23DND.planeWave_farField_uniqueness_generic_L2 ∧
    type_of% @ForwardFieldUniformBandL23DND.exists_uniform_resonanceFree_band ∧
    type_of% @PhysicalFieldRegularity3D.farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_physical ∧
    type_of% @PhysicalFieldRegularityL23D.farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_L2 ∧
    type_of%
      @PassiveDampedNonResonance3DND.isUnit_one_sub_dampedHelmholtzVolumeBilin3D_of_passive ∧
    type_of% @physical_diffraction_tomography_master_closure_v3 ∧
    type_of%
      @NoisyPlaneWaveExplicitConstant2D.integral_norm_sq_sub_le_log_rate_explicit_const ∧
    type_of% @NoisyReconstructionChoice3D.norm_dataRecon_sub_fourier_le_omega ∧
    type_of% @NoisyReconstructionChoice3D.tendsto_omega ∧
    type_of% @LimitedApertureStability3D.norm_sub_le_rate_of_caps ∧
    type_of% @physical_diffraction_tomography_master_closure_v4 ∧
    type_of% @NoisyDataOnlyLimitedAperture3D.noisyCapRecon_congr ∧
    type_of% @NoisyDataOnlyLimitedAperture3D.norm_noisyCapRecon_sub_fourier_le ∧
    type_of% @NoisyDataOnlyLimitedAperture3D.tendsto_capOmega ∧
    type_of% @NoisyDataOnlyActiveBand3D.norm_dataRecon_sub_fourier_le_omega_activeBand ∧
    type_of% @NoisyDataOnlyActiveBand3D.noisy_dataOnly_activeBand_3D ∧
    type_of% @LimitedAperture2DUniquenessAndStability.limitedAperture_uniqueness2D_of_isBddc ∧
    type_of% @LimitedAperture2DUniquenessAndStability.integral_norm_sq_sub_le_log_of_arcs ∧
    type_of% @LimitedApertureBornAndInstability3D.limitedAperture_born_and_instability_3D ∧
    type_of% @physical_diffraction_tomography_true_closure ∧
    type_of% @NoisyReconstructionL2Admissible3D.norm_dataReconL2_sub_fourier_le_omega ∧
    type_of% @NoisyReconstructionL2Admissible3D.tendsto_dataReconL2_sub_fourier ∧
    type_of% @NoisyReconstructionChoiceFree3D.exists_norm_dataReconChoiceFree_sub_fourier_le ∧
    type_of% @NoisyReconstructionChoiceFree3D.tendsto_dataReconChoiceFree_sub_fourier ∧
    type_of% @SpatialL2ContrastInversion3D.tendsto_spatialReconChoiceFree_sub ∧
    type_of% @SpatialL2ContrastInversion3D.tendsto_eLpNorm_spatialReconChoiceFree_sub ∧
    type_of% @ChoiceFreeCapContinuation3D.capContinueChoiceFree_congr ∧
    type_of% @ChoiceFreeCapContinuation3D.capContinue_capstone ∧
    type_of% @ChoiceFreeLimitedApertureRecon3D.capSpatialReconChoiceFree_congr ∧
    type_of% @ChoiceFreeLimitedApertureRecon3D.choiceFree_limitedAperture_capstone ∧
    type_of% @ElementaryConstants2D.norm_lsResolvent2D_le_elem ∧
    type_of% @NoisyDualRungeDisc2D.shellM₁2D_le_elem ∧
    type_of% @NoisyDualRungeDisc2D.shellM₂2D_le_elem ∧
    type_of% @ElementaryConstants2D.integral_norm_sq_sub_le_log_rate_elementary ∧
    type_of% @ElementaryConstants2D.integral_norm_sq_sub_le_log_of_arcs_elementary ∧
    type_of% @NoisyDataReconstruction2D.integral_norm_sq_recon2D_sub_le ∧
    type_of% @NoisyDataReconstruction2D.integral_norm_sq_recon2DArcs_sub_le ∧
    type_of% @NoisyDataReconstruction2D.tendsto_reconRate ∧
    type_of% @MandacheMetricEntropyOptimality.mandache_entropy_log_minimax_lower_bound ∧
    type_of% @MandacheMetricEntropyOptimality.mandache_entropy_rules_out_every_holder_rate ∧
    type_of% @NonlinearMandacheOptimality3D.nonlinear_mandache_log_lower_bound_3D ∧
    type_of% @NonlinearMandacheOptimality3D.nonlinear_no_holder_from_directions_3D ∧
    type_of% @NonlinearMandacheOptimality3D.nonlinear_no_holder_reconstruction_3D ∧
    type_of% @MandacheNonlinearOptimality2D.mandache2D_log_lower_bound ∧
    type_of% @MandacheNonlinearOptimality2D.mandache2D_no_holder ∧
    type_of% @MandacheNonlinearOptimality2D.mandache2D_arcs_log_lower_bound ∧
    type_of% @MandacheNonlinearOptimality2D.mandache2D_arcs_no_holder ∧
    type_of% @MandacheNonlinearOptimality2D.logType_sharp2D ∧
    type_of% @ActiveNonResonantStabilityRecon3D.noisy_dataOnly_active_3D ∧
    type_of% @ActiveNonResonantStabilityRecon3D.noisy_dataOnly_active_ball ∧
    type_of% @ActiveNonResonantStabilityRecon3D.noisy_dataOnly_damped_3D ∧
    type_of% @SobolevScalingStabilityExponent.integral_weighted_fourier_sub_le_full2D ∧
    type_of% @SobolevScalingStabilityExponent.integral_weighted_fourier_sub_le_arcs2D ∧
    type_of% @SobolevScalingStabilityExponent.integral_weighted_fourier_sub_le_full3D ∧
    type_of% @SobolevScalingStabilityExponent.sobolevLogStabilityBound_full2D ∧
    type_of% @SobolevScalingStabilityExponent.sobolevLogStabilityBound_arcs2D ∧
    type_of% @SobolevScalingStabilityExponent.sobolevLogStabilityBound_full3D ∧
    type_of% @SobolevScalingStabilityExponent.sobolevLogStabilityBound_caps3D ∧
    type_of% @ElementaryWiring2D.integral_norm_sq_recon2D_sub_le_elementary ∧
    type_of% @ElementaryWiring2D.integral_norm_sq_recon2DArcs_sub_le_elementary ∧
    type_of% @ElementaryWiring2D.norm_contrastLp_recon2D_sub_sq_le_elementary ∧
    type_of% @ElementaryWiring2D.norm_contrastLp_recon2DArcs_sub_sq_le_elementary ∧
    type_of% @ElementaryWiring2D.logType_sharp2D_elementary ∧
    type_of% @ElementaryWiring2D.logType_sharp2D_arcs_elementary ∧
    type_of% @ElementaryWiring2D.integral_weighted_fourier_sub_le_full2D_elementary ∧
    type_of% @ElementaryWiring2D.integral_weighted_fourier_sub_le_arcs2D_elementary ∧
    type_of% @ElementaryWiring2D.sobolevLogStabilityBound_full2D_elementary ∧
    type_of% @ElementaryWiring2D.sobolevLogStabilityBound_arcs2D_elementary ∧
    type_of% @NoisyDualRunge3D.shellM₁_le_elem ∧
    type_of% @NoisyDualRunge3D.shellM₂_le_elem ∧
    type_of% @ElementaryConstants3D.explicitResolventBound_le_elem ∧
    type_of% @ElementaryConstants3D.norm_lsResolvent_le_elem_3D ∧
    type_of% @ElementaryConstants3D.physical_diffraction_tomography_3D_rate_elementary ∧
    type_of% @FaddeevCGOInversion3D.cgoFrame_zero ∧
    type_of% @FaddeevCGOInversion3D.cgoFrame_of_ne_zero ∧
    type_of% @FaddeevCGOInversion3D.cgoFrame_inner_zero ∧
    type_of% @FaddeevCGOInversion3D.cgoFrame_inner_one ∧
    type_of% @FaddeevCGOInversion3D.cgoFrame_inner_two ∧
    type_of% @ElementaryWiring3D.elemNoiseThreshold3D_le_explicit ∧
    type_of% @ElementaryWiring3D.norm_sub_le_rate_of_noisy_farField_elemThreshold ∧
    type_of% @ElementaryWiring3D.norm_farFieldData_sub_le_elemCapRate ∧
    type_of% @ElementaryWiring3D.norm_sub_le_rate_of_caps_elem ∧
    type_of% @ElementaryWiring3D.integral_weighted_fourier_sub_le_full3D_elementary ∧
    type_of% @ElementaryWiring3D.integral_weighted_fourier_sub_le_caps3D_elementary ∧
    type_of% @ElementaryWiring3D.sobolevLogStabilityBound_full3D_elementary ∧
    type_of% @ElementaryWiring3D.sobolevLogStabilityBound_caps3D_elementary ∧
    type_of% @ElementaryWiring3D.norm_capContinueChoiceFree_sub_le_elementary ∧
    type_of% @ElementaryWiring3D.tendsto_elemCapContinueRate3D ∧
    type_of% @ElementaryWiring3D.norm_noisyCapRecon_sub_fourier_le_elemThreshold ∧
    type_of% @ElementaryWiring3D.physical_diffraction_tomography_3D_closed_form ∧
    type_of% @ElementaryMandacheAndRecon.fwdConst_le_elem ∧
    type_of% @ElementaryMandacheAndRecon.norm_ffData_sub_le_elemFwd ∧
    type_of% @ElementaryMandacheAndRecon.integral_norm_sq_elemRecon2D_sub_le ∧
    type_of% @ElementaryMandacheAndRecon.integral_norm_sq_elemRecon2DArcs_sub_le ∧
    type_of% @ElementaryMandacheAndRecon.mandache2D_log_lower_bound_elementary ∧
    type_of% @ElementaryMandacheAndRecon.mandache2D_arcs_log_lower_bound_elementary ∧
    type_of% @ElementaryMandacheAndRecon.logType_sharp2D_full_elementary ∧
    type_of% @ElementaryMandacheAndRecon.logType_sharp2D_arcs_full_elementary ∧
    type_of% @ElementaryMandacheAndRecon.norm_iteratedFDeriv_elemPolyBump3D_le ∧
    type_of% @ElementaryMandacheAndRecon.nonlinear_mandache_log_lower_bound_3D_closed_form ∧
    type_of% @ElementaryMandacheAndRecon.nonlinear_no_holder_from_directions_3D_closed_form ∧
    type_of% @ElementaryMandacheAndRecon.nonlinear_no_holder_reconstruction_3D_closed_form :=
  ⟨@PhysicalFarFieldMasterTheorem.physical_master_theorem,
    @PhysicalFarFieldMasterTheorem.physical_master_theorem_with_2D_helmholtz,
    @PhysicalFarFieldMasterTheorem.physical_master_theorem_with_2D_bounded,
    @NovikovDataOnlyReconstruction3D.physical_diffraction_tomography_dataOnly_sphere_3D,
    @ExplicitResolventBound3D.explicitResolventBoundPassive,
    @ExplicitResolventBound3D.physical_diffraction_tomography_3D_rate_explicit,
    @NoisyDataPair3D.norm_noisyPair_noisyCut_sub_cwPair_le,
    @NoisyDataPair3D.tendsto_noisyPairBound,
    @LimitedApertureFarField3D.limitedAperture_uniqueness_of_passive,
    @ForwardFieldUniformBandL23DND.planeWave_farField_uniqueness_uniform_band,
    @ForwardFieldUniformBandL23DND.planeWave_farField_uniqueness_near,
    @PhysicalFieldRegularity3D.farField_cgo_eq_of_matching_box_cauchy_data_3D_physical,
    @PhysicalFieldRegularity3D.norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D_physical,
    @PhysicalFieldRegularityL23D.farField_cgo_eq_of_matching_box_cauchy_data_3D_L2,
    @PhysicalFieldRegularityL23D.norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D_L2,
    @PassiveDampedNonResonance3DND.not_mem_lsResonanceSet_of_passive,
    @PassiveDampedNonResonance3DND.not_mem_lsResonanceSet_of_passive_real,
    @RungeDensityPropertyC3D.rammPropertyC_holds,
    @RungeDensityPropertyC3D.planeWave_farField_uniqueness,
    @PlaneWaveUniquenessPassive3D.planeWave_farField_uniqueness_of_passive,
    @physical_diffraction_tomography_master_closure_3D_2D,
    @physical_diffraction_tomography_master_closure_v2,
    @ExplicitNoisyStabilityThreshold3D.physical_diffraction_tomography_3D_rate_threshold,
    @ExplicitNoisyStabilityThreshold3D.norm_sub_le_rate_of_noisy_farField_explicitThreshold,
    @ExplicitNoisyStabilityThreshold3D.explicitNoiseThreshold_pos,
    @NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_active_3D,
    @NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_active_sphere_3D,
    @NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_generic_3D,
    @NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_uniformBand_3D,
    @NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_uniformBand_LInf_3D,
    @NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_L2_3D,
    @NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_L2_generic_3D,
    @NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_L2_uniformBand_3D,
    @LimitedApertureReconstruction3D.limitedAperture_dataOnly_reconstruction_3D,
    @LimitedApertureReconstruction3D.capReconstruction_congr,
    @NoisyFacePairBounds3D.norm_noisyPair_uniformCut_sub_cwPair_le,
    @NoisyFacePairBounds3D.tendsto_uniformPairBound,
    @NoisyFacePairBounds3D.norm_faceIntegral_tail_le,
    @NoisyFacePairBounds3D.tendsto_faceTailBound,
    @ForwardFieldGenericFrequencyL23DND.planeWave_farField_uniqueness_generic_L2,
    @ForwardFieldUniformBandL23DND.exists_uniform_resonanceFree_band,
    @PhysicalFieldRegularity3D.farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_physical,
    @PhysicalFieldRegularityL23D.farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_L2,
    @PassiveDampedNonResonance3DND.isUnit_one_sub_dampedHelmholtzVolumeBilin3D_of_passive,
    @physical_diffraction_tomography_master_closure_v3,
    @NoisyPlaneWaveExplicitConstant2D.integral_norm_sq_sub_le_log_rate_explicit_const,
    @NoisyReconstructionChoice3D.norm_dataRecon_sub_fourier_le_omega,
    @NoisyReconstructionChoice3D.tendsto_omega,
    @LimitedApertureStability3D.norm_sub_le_rate_of_caps,
    @physical_diffraction_tomography_master_closure_v4,
    @NoisyDataOnlyLimitedAperture3D.noisyCapRecon_congr,
    @NoisyDataOnlyLimitedAperture3D.norm_noisyCapRecon_sub_fourier_le,
    @NoisyDataOnlyLimitedAperture3D.tendsto_capOmega,
    @NoisyDataOnlyActiveBand3D.norm_dataRecon_sub_fourier_le_omega_activeBand,
    @NoisyDataOnlyActiveBand3D.noisy_dataOnly_activeBand_3D,
    @LimitedAperture2DUniquenessAndStability.limitedAperture_uniqueness2D_of_isBddc,
    @LimitedAperture2DUniquenessAndStability.integral_norm_sq_sub_le_log_of_arcs,
    @LimitedApertureBornAndInstability3D.limitedAperture_born_and_instability_3D,
    @physical_diffraction_tomography_true_closure,
    @NoisyReconstructionL2Admissible3D.norm_dataReconL2_sub_fourier_le_omega,
    @NoisyReconstructionL2Admissible3D.tendsto_dataReconL2_sub_fourier,
    @NoisyReconstructionChoiceFree3D.exists_norm_dataReconChoiceFree_sub_fourier_le,
    @NoisyReconstructionChoiceFree3D.tendsto_dataReconChoiceFree_sub_fourier,
    @SpatialL2ContrastInversion3D.tendsto_spatialReconChoiceFree_sub,
    @SpatialL2ContrastInversion3D.tendsto_eLpNorm_spatialReconChoiceFree_sub,
    @ChoiceFreeCapContinuation3D.capContinueChoiceFree_congr,
    @ChoiceFreeCapContinuation3D.capContinue_capstone,
    @ChoiceFreeLimitedApertureRecon3D.capSpatialReconChoiceFree_congr,
    @ChoiceFreeLimitedApertureRecon3D.choiceFree_limitedAperture_capstone,
    @ElementaryConstants2D.norm_lsResolvent2D_le_elem,
    @NoisyDualRungeDisc2D.shellM₁2D_le_elem,
    @NoisyDualRungeDisc2D.shellM₂2D_le_elem,
    @ElementaryConstants2D.integral_norm_sq_sub_le_log_rate_elementary,
    @ElementaryConstants2D.integral_norm_sq_sub_le_log_of_arcs_elementary,
    @NoisyDataReconstruction2D.integral_norm_sq_recon2D_sub_le,
    @NoisyDataReconstruction2D.integral_norm_sq_recon2DArcs_sub_le,
    @NoisyDataReconstruction2D.tendsto_reconRate,
    @MandacheMetricEntropyOptimality.mandache_entropy_log_minimax_lower_bound,
    @MandacheMetricEntropyOptimality.mandache_entropy_rules_out_every_holder_rate,
    @NonlinearMandacheOptimality3D.nonlinear_mandache_log_lower_bound_3D,
    @NonlinearMandacheOptimality3D.nonlinear_no_holder_from_directions_3D,
    @NonlinearMandacheOptimality3D.nonlinear_no_holder_reconstruction_3D,
    @MandacheNonlinearOptimality2D.mandache2D_log_lower_bound,
    @MandacheNonlinearOptimality2D.mandache2D_no_holder,
    @MandacheNonlinearOptimality2D.mandache2D_arcs_log_lower_bound,
    @MandacheNonlinearOptimality2D.mandache2D_arcs_no_holder,
    @MandacheNonlinearOptimality2D.logType_sharp2D,
    @ActiveNonResonantStabilityRecon3D.noisy_dataOnly_active_3D,
    @ActiveNonResonantStabilityRecon3D.noisy_dataOnly_active_ball,
    @ActiveNonResonantStabilityRecon3D.noisy_dataOnly_damped_3D,
    @SobolevScalingStabilityExponent.integral_weighted_fourier_sub_le_full2D,
    @SobolevScalingStabilityExponent.integral_weighted_fourier_sub_le_arcs2D,
    @SobolevScalingStabilityExponent.integral_weighted_fourier_sub_le_full3D,
    @SobolevScalingStabilityExponent.sobolevLogStabilityBound_full2D,
    @SobolevScalingStabilityExponent.sobolevLogStabilityBound_arcs2D,
    @SobolevScalingStabilityExponent.sobolevLogStabilityBound_full3D,
    @SobolevScalingStabilityExponent.sobolevLogStabilityBound_caps3D,
    @ElementaryWiring2D.integral_norm_sq_recon2D_sub_le_elementary,
    @ElementaryWiring2D.integral_norm_sq_recon2DArcs_sub_le_elementary,
    @ElementaryWiring2D.norm_contrastLp_recon2D_sub_sq_le_elementary,
    @ElementaryWiring2D.norm_contrastLp_recon2DArcs_sub_sq_le_elementary,
    @ElementaryWiring2D.logType_sharp2D_elementary,
    @ElementaryWiring2D.logType_sharp2D_arcs_elementary,
    @ElementaryWiring2D.integral_weighted_fourier_sub_le_full2D_elementary,
    @ElementaryWiring2D.integral_weighted_fourier_sub_le_arcs2D_elementary,
    @ElementaryWiring2D.sobolevLogStabilityBound_full2D_elementary,
    @ElementaryWiring2D.sobolevLogStabilityBound_arcs2D_elementary,
    @NoisyDualRunge3D.shellM₁_le_elem,
    @NoisyDualRunge3D.shellM₂_le_elem,
    @ElementaryConstants3D.explicitResolventBound_le_elem,
    @ElementaryConstants3D.norm_lsResolvent_le_elem_3D,
    @ElementaryConstants3D.physical_diffraction_tomography_3D_rate_elementary,
    @FaddeevCGOInversion3D.cgoFrame_zero,
    @FaddeevCGOInversion3D.cgoFrame_of_ne_zero,
    @FaddeevCGOInversion3D.cgoFrame_inner_zero,
    @FaddeevCGOInversion3D.cgoFrame_inner_one,
    @FaddeevCGOInversion3D.cgoFrame_inner_two,
    @ElementaryWiring3D.elemNoiseThreshold3D_le_explicit,
    @ElementaryWiring3D.norm_sub_le_rate_of_noisy_farField_elemThreshold,
    @ElementaryWiring3D.norm_farFieldData_sub_le_elemCapRate,
    @ElementaryWiring3D.norm_sub_le_rate_of_caps_elem,
    @ElementaryWiring3D.integral_weighted_fourier_sub_le_full3D_elementary,
    @ElementaryWiring3D.integral_weighted_fourier_sub_le_caps3D_elementary,
    @ElementaryWiring3D.sobolevLogStabilityBound_full3D_elementary,
    @ElementaryWiring3D.sobolevLogStabilityBound_caps3D_elementary,
    @ElementaryWiring3D.norm_capContinueChoiceFree_sub_le_elementary,
    @ElementaryWiring3D.tendsto_elemCapContinueRate3D,
    @ElementaryWiring3D.norm_noisyCapRecon_sub_fourier_le_elemThreshold,
    @ElementaryWiring3D.physical_diffraction_tomography_3D_closed_form,
    @ElementaryMandacheAndRecon.fwdConst_le_elem,
    @ElementaryMandacheAndRecon.norm_ffData_sub_le_elemFwd,
    @ElementaryMandacheAndRecon.integral_norm_sq_elemRecon2D_sub_le,
    @ElementaryMandacheAndRecon.integral_norm_sq_elemRecon2DArcs_sub_le,
    @ElementaryMandacheAndRecon.mandache2D_log_lower_bound_elementary,
    @ElementaryMandacheAndRecon.mandache2D_arcs_log_lower_bound_elementary,
    @ElementaryMandacheAndRecon.logType_sharp2D_full_elementary,
    @ElementaryMandacheAndRecon.logType_sharp2D_arcs_full_elementary,
    @ElementaryMandacheAndRecon.norm_iteratedFDeriv_elemPolyBump3D_le,
    @ElementaryMandacheAndRecon.nonlinear_mandache_log_lower_bound_3D_closed_form,
    @ElementaryMandacheAndRecon.nonlinear_no_holder_from_directions_3D_closed_form,
    @ElementaryMandacheAndRecon.nonlinear_no_holder_reconstruction_3D_closed_form⟩

/--
info: 'MathlibExtTest.Analysis.Scattering.DiffractionTomographyCapstoneSuite.capstoneSuite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capstoneSuite

/-! ### No capstone is deprecated -/

#guard_msgs in
example : True := by
  have _h01 := @PhysicalFarFieldMasterTheorem.physical_master_theorem
  have _h02 := @PhysicalFarFieldMasterTheorem.physical_master_theorem_with_2D_helmholtz
  have _h03 := @PhysicalFarFieldMasterTheorem.physical_master_theorem_with_2D_bounded
  have _h04 := @NovikovDataOnlyReconstruction3D.physical_diffraction_tomography_dataOnly_sphere_3D
  have _h05 := @ExplicitResolventBound3D.explicitResolventBoundPassive
  have _h06 := @ExplicitResolventBound3D.physical_diffraction_tomography_3D_rate_explicit
  have _h07 := @NoisyDataPair3D.norm_noisyPair_noisyCut_sub_cwPair_le
  have _h08 := @NoisyDataPair3D.tendsto_noisyPairBound
  have _h09 := @LimitedApertureFarField3D.limitedAperture_uniqueness_of_passive
  have _h10 := @ForwardFieldUniformBandL23DND.planeWave_farField_uniqueness_uniform_band
  have _h11 := @ForwardFieldUniformBandL23DND.planeWave_farField_uniqueness_near
  have _h12 := @PhysicalFieldRegularity3D.farField_cgo_eq_of_matching_box_cauchy_data_3D_physical
  have _h13 :=
    @PhysicalFieldRegularity3D.norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D_physical
  have _h14 := @PhysicalFieldRegularityL23D.farField_cgo_eq_of_matching_box_cauchy_data_3D_L2
  have _h15 :=
    @PhysicalFieldRegularityL23D.norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D_L2
  have _h16 := @PassiveDampedNonResonance3DND.not_mem_lsResonanceSet_of_passive
  have _h17 := @PassiveDampedNonResonance3DND.not_mem_lsResonanceSet_of_passive_real
  have _h18 := @RungeDensityPropertyC3D.rammPropertyC_holds
  have _h19 := @RungeDensityPropertyC3D.planeWave_farField_uniqueness
  have _h20 := @PlaneWaveUniquenessPassive3D.planeWave_farField_uniqueness_of_passive
  have _h21 := @physical_diffraction_tomography_master_closure_3D_2D
  have _h22 := @physical_diffraction_tomography_master_closure_v2
  have _h23 := @ExplicitNoisyStabilityThreshold3D.physical_diffraction_tomography_3D_rate_threshold
  have _h24 :=
    @ExplicitNoisyStabilityThreshold3D.norm_sub_le_rate_of_noisy_farField_explicitThreshold
  have _h25 := @ExplicitNoisyStabilityThreshold3D.explicitNoiseThreshold_pos
  have _h26 := @NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_active_3D
  have _h27 :=
    @NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_active_sphere_3D
  have _h28 := @NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_generic_3D
  have _h29 := @NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_uniformBand_3D
  have _h30 :=
    @NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_uniformBand_LInf_3D
  have _h31 := @NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_L2_3D
  have _h32 := @NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_L2_generic_3D
  have _h33 :=
    @NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_L2_uniformBand_3D
  have _h34 := @LimitedApertureReconstruction3D.limitedAperture_dataOnly_reconstruction_3D
  have _h35 := @LimitedApertureReconstruction3D.capReconstruction_congr
  have _h36 := @NoisyFacePairBounds3D.norm_noisyPair_uniformCut_sub_cwPair_le
  have _h37 := @NoisyFacePairBounds3D.tendsto_uniformPairBound
  have _h38 := @NoisyFacePairBounds3D.norm_faceIntegral_tail_le
  have _h39 := @NoisyFacePairBounds3D.tendsto_faceTailBound
  have _h40 := @ForwardFieldGenericFrequencyL23DND.planeWave_farField_uniqueness_generic_L2
  have _h41 := @ForwardFieldUniformBandL23DND.exists_uniform_resonanceFree_band
  have _h42 := @PhysicalFieldRegularity3D.farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_physical
  have _h43 := @PhysicalFieldRegularityL23D.farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_L2
  have _h44 := @PassiveDampedNonResonance3DND.isUnit_one_sub_dampedHelmholtzVolumeBilin3D_of_passive
  have _h45 := @physical_diffraction_tomography_master_closure_v3
  have _h46 := @NoisyPlaneWaveExplicitConstant2D.integral_norm_sq_sub_le_log_rate_explicit_const
  have _h47 := @NoisyReconstructionChoice3D.norm_dataRecon_sub_fourier_le_omega
  have _h48 := @NoisyReconstructionChoice3D.tendsto_omega
  have _h49 := @LimitedApertureStability3D.norm_sub_le_rate_of_caps
  have _h50 := @physical_diffraction_tomography_master_closure_v4
  have _h51 := @NoisyDataOnlyLimitedAperture3D.noisyCapRecon_congr
  have _h52 := @NoisyDataOnlyLimitedAperture3D.norm_noisyCapRecon_sub_fourier_le
  have _h53 := @NoisyDataOnlyLimitedAperture3D.tendsto_capOmega
  have _h54 := @NoisyDataOnlyActiveBand3D.norm_dataRecon_sub_fourier_le_omega_activeBand
  have _h55 := @NoisyDataOnlyActiveBand3D.noisy_dataOnly_activeBand_3D
  have _h56 := @LimitedAperture2DUniquenessAndStability.limitedAperture_uniqueness2D_of_isBddc
  have _h57 := @LimitedAperture2DUniquenessAndStability.integral_norm_sq_sub_le_log_of_arcs
  have _h58 := @LimitedApertureBornAndInstability3D.limitedAperture_born_and_instability_3D
  have _h59 := @physical_diffraction_tomography_true_closure.{0, 0}
  have _h60 := @NoisyReconstructionL2Admissible3D.norm_dataReconL2_sub_fourier_le_omega
  have _h61 := @NoisyReconstructionL2Admissible3D.tendsto_dataReconL2_sub_fourier
  have _h62 := @NoisyReconstructionChoiceFree3D.exists_norm_dataReconChoiceFree_sub_fourier_le
  have _h63 := @NoisyReconstructionChoiceFree3D.tendsto_dataReconChoiceFree_sub_fourier
  have _h64 := @SpatialL2ContrastInversion3D.tendsto_spatialReconChoiceFree_sub
  have _h65 := @SpatialL2ContrastInversion3D.tendsto_eLpNorm_spatialReconChoiceFree_sub
  have _h66 := @ChoiceFreeCapContinuation3D.capContinueChoiceFree_congr
  have _h67 := @ChoiceFreeCapContinuation3D.capContinue_capstone
  have _h68 := @ChoiceFreeLimitedApertureRecon3D.capSpatialReconChoiceFree_congr
  have _h69 := @ChoiceFreeLimitedApertureRecon3D.choiceFree_limitedAperture_capstone
  have _h70 := @ElementaryConstants2D.norm_lsResolvent2D_le_elem
  have _h71 := @NoisyDualRungeDisc2D.shellM₁2D_le_elem
  have _h72 := @NoisyDualRungeDisc2D.shellM₂2D_le_elem
  have _h73 := @ElementaryConstants2D.integral_norm_sq_sub_le_log_rate_elementary
  have _h74 := @ElementaryConstants2D.integral_norm_sq_sub_le_log_of_arcs_elementary
  have _h75 := @NoisyDataReconstruction2D.integral_norm_sq_recon2D_sub_le
  have _h76 := @NoisyDataReconstruction2D.integral_norm_sq_recon2DArcs_sub_le
  have _h77 := @NoisyDataReconstruction2D.tendsto_reconRate
  have _h78 := @MandacheMetricEntropyOptimality.mandache_entropy_log_minimax_lower_bound.{0, 0}
  have _h79 :=
    @MandacheMetricEntropyOptimality.mandache_entropy_rules_out_every_holder_rate.{0, 0}
  have _h80 := @NonlinearMandacheOptimality3D.nonlinear_mandache_log_lower_bound_3D
  have _h81 := @NonlinearMandacheOptimality3D.nonlinear_no_holder_from_directions_3D
  have _h82 := @NonlinearMandacheOptimality3D.nonlinear_no_holder_reconstruction_3D
  have _h83 := @MandacheNonlinearOptimality2D.mandache2D_log_lower_bound
  have _h84 := @MandacheNonlinearOptimality2D.mandache2D_no_holder
  have _h85 := @MandacheNonlinearOptimality2D.mandache2D_arcs_log_lower_bound
  have _h86 := @MandacheNonlinearOptimality2D.mandache2D_arcs_no_holder
  have _h87 := @MandacheNonlinearOptimality2D.logType_sharp2D
  have _h88 := @ActiveNonResonantStabilityRecon3D.noisy_dataOnly_active_3D
  have _h89 := @ActiveNonResonantStabilityRecon3D.noisy_dataOnly_active_ball
  have _h90 := @ActiveNonResonantStabilityRecon3D.noisy_dataOnly_damped_3D
  have _h91 := @SobolevScalingStabilityExponent.integral_weighted_fourier_sub_le_full2D
  have _h92 := @SobolevScalingStabilityExponent.integral_weighted_fourier_sub_le_arcs2D
  have _h93 := @SobolevScalingStabilityExponent.integral_weighted_fourier_sub_le_full3D
  have _h94 := @SobolevScalingStabilityExponent.sobolevLogStabilityBound_full2D
  have _h95 := @SobolevScalingStabilityExponent.sobolevLogStabilityBound_arcs2D
  have _h96 := @SobolevScalingStabilityExponent.sobolevLogStabilityBound_full3D
  have _h97 := @SobolevScalingStabilityExponent.sobolevLogStabilityBound_caps3D
  have _h98 := @ElementaryWiring2D.integral_norm_sq_recon2D_sub_le_elementary
  have _h99 := @ElementaryWiring2D.integral_norm_sq_recon2DArcs_sub_le_elementary
  have _h100 := @ElementaryWiring2D.norm_contrastLp_recon2D_sub_sq_le_elementary
  have _h101 := @ElementaryWiring2D.norm_contrastLp_recon2DArcs_sub_sq_le_elementary
  have _h102 := @ElementaryWiring2D.logType_sharp2D_elementary
  have _h103 := @ElementaryWiring2D.logType_sharp2D_arcs_elementary
  have _h104 := @ElementaryWiring2D.integral_weighted_fourier_sub_le_full2D_elementary
  have _h105 := @ElementaryWiring2D.integral_weighted_fourier_sub_le_arcs2D_elementary
  have _h106 := @ElementaryWiring2D.sobolevLogStabilityBound_full2D_elementary
  have _h107 := @ElementaryWiring2D.sobolevLogStabilityBound_arcs2D_elementary
  have _h108 := @NoisyDualRunge3D.shellM₁_le_elem
  have _h109 := @NoisyDualRunge3D.shellM₂_le_elem
  have _h110 := @ElementaryConstants3D.explicitResolventBound_le_elem
  have _h111 := @ElementaryConstants3D.norm_lsResolvent_le_elem_3D
  have _h112 := @ElementaryConstants3D.physical_diffraction_tomography_3D_rate_elementary
  have _h113 := @FaddeevCGOInversion3D.cgoFrame_zero
  have _h114 := @FaddeevCGOInversion3D.cgoFrame_of_ne_zero
  have _h115 := @FaddeevCGOInversion3D.cgoFrame_inner_zero
  have _h116 := @FaddeevCGOInversion3D.cgoFrame_inner_one
  have _h117 := @FaddeevCGOInversion3D.cgoFrame_inner_two
  have _h118 := @ElementaryWiring3D.elemNoiseThreshold3D_le_explicit
  have _h119 := @ElementaryWiring3D.norm_sub_le_rate_of_noisy_farField_elemThreshold
  have _h120 := @ElementaryWiring3D.norm_farFieldData_sub_le_elemCapRate
  have _h121 := @ElementaryWiring3D.norm_sub_le_rate_of_caps_elem
  have _h122 := @ElementaryWiring3D.integral_weighted_fourier_sub_le_full3D_elementary
  have _h123 := @ElementaryWiring3D.integral_weighted_fourier_sub_le_caps3D_elementary
  have _h124 := @ElementaryWiring3D.sobolevLogStabilityBound_full3D_elementary
  have _h125 := @ElementaryWiring3D.sobolevLogStabilityBound_caps3D_elementary
  have _h126 := @ElementaryWiring3D.norm_capContinueChoiceFree_sub_le_elementary
  have _h127 := @ElementaryWiring3D.tendsto_elemCapContinueRate3D
  have _h128 := @ElementaryWiring3D.norm_noisyCapRecon_sub_fourier_le_elemThreshold
  have _h129 := @ElementaryWiring3D.physical_diffraction_tomography_3D_closed_form
  have _h130 := @ElementaryMandacheAndRecon.fwdConst_le_elem
  have _h131 := @ElementaryMandacheAndRecon.norm_ffData_sub_le_elemFwd
  have _h132 := @ElementaryMandacheAndRecon.integral_norm_sq_elemRecon2D_sub_le
  have _h133 := @ElementaryMandacheAndRecon.integral_norm_sq_elemRecon2DArcs_sub_le
  have _h134 := @ElementaryMandacheAndRecon.mandache2D_log_lower_bound_elementary
  have _h135 := @ElementaryMandacheAndRecon.mandache2D_arcs_log_lower_bound_elementary
  have _h136 := @ElementaryMandacheAndRecon.logType_sharp2D_full_elementary
  have _h137 := @ElementaryMandacheAndRecon.logType_sharp2D_arcs_full_elementary
  have _h138 := @ElementaryMandacheAndRecon.norm_iteratedFDeriv_elemPolyBump3D_le
  have _h139 := @ElementaryMandacheAndRecon.nonlinear_mandache_log_lower_bound_3D_closed_form
  have _h140 := @ElementaryMandacheAndRecon.nonlinear_no_holder_from_directions_3D_closed_form
  have _h141 := @ElementaryMandacheAndRecon.nonlinear_no_holder_reconstruction_3D_closed_form
  trivial

/-! ### Control: the probe fires on the deprecated `hnorm` master theorem -/

/-- has been deprecated: hypothesis hnorm -/
#guard_msgs (substring := true) in
example : True := by
  have _h :=
    @closedForm_nonlinear_diffraction_tomography_master_theorem.{0}
  trivial

end MathlibExtTest.Analysis.Scattering.DiffractionTomographyCapstoneSuite
