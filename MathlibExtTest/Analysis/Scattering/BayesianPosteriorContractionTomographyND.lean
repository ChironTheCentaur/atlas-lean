/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND

/-!
# Axiom & Verification Tests for `BayesianPosteriorContractionTomographyND`

Verifies that every theorem of the N1 module (Gaussian conjugacy, MAP = Tikhonov, Chebyshev
posterior contraction, frequentist risk, log-stability transfer, Sobolev `d`-dimensional capstone)
depends solely on the standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.BayesianPosteriorContractionTomographyND

open MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.exponent_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exponent_identity

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.gaussianPDFReal_mul_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gaussianPDFReal_mul_conj

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.measurable_gaussLik' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms measurable_gaussLik

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.withDensity_gaussLik' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms withDensity_gaussLik

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.bayesPosterior_gaussian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bayesPosterior_gaussian

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.tikhonov_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tikhonov_eq

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.tikhonov_sub_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tikhonov_sub_eq

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.isMinOn_tikhonov_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isMinOn_tikhonov_iff

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.bayesNumerator_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bayesNumerator_eq

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.isMaxOn_bayesNumerator_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isMaxOn_bayesNumerator_iff

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.map_eq_tikhonov' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms map_eq_tikhonov

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.integrable_sq_sub_gaussianReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integrable_sq_sub_gaussianReal

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.integral_sq_sub_gaussianReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integral_sq_sub_gaussianReal

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.integrable_wSqDist_gaussPi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integrable_wSqDist_gaussPi

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.integral_wSqDist_gaussPi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integral_wSqDist_gaussPi

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.gaussPi_real_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gaussPi_real_le

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.gaussPi_le_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gaussPi_le_ofReal

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.integral_affine_sq_std' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integral_affine_sq_std

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.integrable_affine_sq_std' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integrable_affine_sq_std

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.postMean_noisy_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms postMean_noisy_sub

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.integral_postRisk_noisy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integral_postRisk_noisy

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.postMeasure_eq_pi_bayes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms postMeasure_eq_pi_bayes

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.postMeasure_le_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms postMeasure_le_ofReal

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.lintegral_postMeasure_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms lintegral_postMeasure_le

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.freqRisk_coord_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms freqRisk_coord_le

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.postVar_le_prior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms postVar_le_prior

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.sq_mul_postVar_le_noise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sq_mul_postVar_le_noise

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.sq_mul_bias_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sq_mul_bias_le

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.freqRisk_forward_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms freqRisk_forward_le

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.logStable_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms logStable_transfer

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.logModulus_rpow_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms logModulus_rpow_neg

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.rpow_neg_lt_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rpow_neg_lt_one

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.posterior_contraction_log_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms posterior_contraction_log_rate

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.tendsto_contractionBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tendsto_contractionBound

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.sobolevVar_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sobolevVar_pos

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.card_freqBox' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms card_freqBox

/-- info: 'MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND.bayesian_posterior_contraction_tomography_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bayesian_posterior_contraction_tomography_ND

end MathlibExtTest.Analysis.Scattering.BayesianPosteriorContractionTomographyND
