/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND

/-!
# Axiom-Hygiene Tests for `SteinUnbiasedRiskTomographyND` (Track X4)

Verifies that every theorem of the SURE / GCV / SURE-oracle module (scalar and separable
nonlinear SURE with variance `v` on top of the incumbent Stein lemma, SURE for linear estimators
under white noise and Gaussian data, Tikhonov spectral and GCV trace formulas, the finite-grid
oracle inequality and the capstone) depends solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.SteinUnbiasedRiskTomographyND

open MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.integral_sub_sq_gaussianReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integral_sub_sq_gaussianReal

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.integrable_sub_sq_gaussianReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integrable_sub_sq_gaussianReal

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.integrable_id_gaussianReal'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integrable_id_gaussianReal'

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.integrable_sub_gaussianReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integrable_sub_gaussianReal

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.integral_sub_gaussianReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integral_sub_gaussianReal

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.integrable_sq_gaussianReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integrable_sq_gaussianReal

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.integrable_sub_self_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integrable_sub_self_sq

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.integrable_sub_mean_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integrable_sub_mean_sq

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.sure_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sure_scalar

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.sure_scalar_gaussian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sure_scalar_gaussian

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.memLp_coord_gaussVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms memLp_coord_gaussVec

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.integral_coord_gaussVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integral_coord_gaussVec

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.integral_coord_mul_gaussVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integral_coord_mul_gaussVec

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.integrable_coord_mul_gaussVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integrable_coord_mul_gaussVec

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.integral_sub_const_add_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integral_sub_const_add_mul

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.sure_separable_gaussVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sure_separable_gaussVec

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.sqNorm_affine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sqNorm_affine

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.WhiteNoise.integrable_quad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms WhiteNoise.integrable_quad

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.WhiteNoise.integral_quad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms WhiteNoise.integral_quad

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.trace_transpose_mul_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms trace_transpose_mul_self

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.WhiteNoise.integral_sqNorm_affine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms WhiteNoise.integral_sqNorm_affine

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.trace_sub_one_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms trace_sub_one_sq

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.linear_error_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms linear_error_eq

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.linear_residual_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms linear_residual_eq

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.WhiteNoise.risk_linear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms WhiteNoise.risk_linear

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.WhiteNoise.residual_linear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms WhiteNoise.residual_linear

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.WhiteNoise.sure_linear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms WhiteNoise.sure_linear

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.whiteNoise_gaussVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms whiteNoise_gaussVec

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.sure_linear_gaussVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sure_linear_gaussVec

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.one_sub_tikFilter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms one_sub_tikFilter

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.sqNorm_mulVec_of_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sqNorm_mulVec_of_orthogonal

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.tikhonovInfluence_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tikhonovInfluence_eq

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.one_sub_tikhonovInfluence_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms one_sub_tikhonovInfluence_eq

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.trace_tikhonovInfluence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms trace_tikhonovInfluence

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.trace_one_sub_tikhonovInfluence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms trace_one_sub_tikhonovInfluence

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.sqNorm_tikhonovResidual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sqNorm_tikhonovResidual

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.gcv_tikhonov_spectral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gcv_tikhonov_spectral

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.sureLinear_tikhonov_spectral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sureLinear_tikhonov_spectral

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.sureSelect_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sureSelect_le

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.sure_oracle_deterministic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sure_oracle_deterministic

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.sure_oracle_prob' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sure_oracle_prob

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.sure_oracle_linear_gaussVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sure_oracle_linear_gaussVec

/-- info: 'MathlibExt.Analysis.Scattering.SteinUnbiasedRiskTomographyND.stein_unbiased_risk_tomography_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms stein_unbiased_risk_tomography_ND

end MathlibExtTest.Analysis.Scattering.SteinUnbiasedRiskTomographyND
