/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D`

Axiom hygiene: every theorem of the Kramers–Kronig causal dispersion tomography module depends
only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.KramersKronigCausalDispersionTomography3D

open MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.fourier_ae_eq_fourier_toLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_ae_eq_fourier_toLp

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.ae_eq_of_fourier_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_eq_of_fourier_eq

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.freqTransform_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms freqTransform_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.ae_eq_of_freqTransform_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_eq_of_freqTransform_eq

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.susc_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms susc_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.norm_cexp_I_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cexp_I_mul

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.norm_cexp_I_mul_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cexp_I_mul_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.aestronglyMeasurable_integrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_integrand

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.norm_integrand_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_integrand_le

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.integrable_integrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_integrand

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.integrable_integrand_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_integrand_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.norm_susc_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_susc_le

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.susc_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms susc_neg

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.im_susc_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms im_susc_neg

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.re_susc_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_susc_neg

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.im_susc_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms im_susc_zero

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.integrable_comp_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_comp_neg

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.memLp_comp_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_comp_neg

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.integrable_evenPart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_evenPart

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.integrable_oddPart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_oddPart

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.memLp_evenPart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_evenPart

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.memLp_oddPart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_oddPart

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.integral_comp_neg_freq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_comp_neg_freq

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.re_susc_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_susc_eq

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.im_susc_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms im_susc_eq

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.causal_iff_evenPart_eq_sign_mul_oddPart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms causal_iff_evenPart_eq_sign_mul_oddPart

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.measurable_realSign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_realSign

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.abs_sign_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_sign_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.integrable_sign_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_sign_mul

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.memLp_sign_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_sign_mul

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.ae_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.kramersKronig' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kramersKronig

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.integrable_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.memLp_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.ae_eq_of_freqTransform_ofReal_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_eq_of_freqTransform_ofReal_eq

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.IsKKPair.unique_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsKKPair.unique_left

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.IsKKPair.unique_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsKKPair.unique_right

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.causal_of_isKKPair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms causal_of_isKKPair

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.isKKPair_iff_causal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isKKPair_iff_causal

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.im_susc_eq_all' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms im_susc_eq_all

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.re_susc_eq_of_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_susc_eq_of_pos

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.susc_eq_of_ae_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms susc_eq_of_ae_eq

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.ae_eq_of_im_susc_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_eq_of_im_susc_eq

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.continuous_susc_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_susc_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.ae_eq_of_re_susc_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_eq_of_re_susc_eq

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.susc_eq_of_im_susc_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms susc_eq_of_im_susc_eq

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.susc_eq_of_re_susc_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms susc_eq_of_re_susc_eq

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.mul_exp_neg_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mul_exp_neg_le

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.differentiableOn_susc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiableOn_susc

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.norm_susc_le_laplace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_susc_le_laplace

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.susc_tendsto_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms susc_tendsto_zero

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.im_permittivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms im_permittivity

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.isPassive_iff_im_permittivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isPassive_iff_im_permittivity

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.IsPassive.mul_im_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsPassive.mul_im_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.susc_add_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms susc_add_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.susc_const_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms susc_const_mul

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.IsPassive.add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsPassive.add

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.IsPassive.const_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsPassive.const_mul

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.measurable_debyeKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_debyeKernel

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.measurable_lorentzKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_lorentzKernel

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.integrable_debyeKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_debyeKernel

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.debyeKernel_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms debyeKernel_sq

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.isCausalKernel_debye' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isCausalKernel_debye

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.abs_lorentzKernel_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_lorentzKernel_le

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.isCausalKernel_lorentz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isCausalKernel_lorentz

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.integral_cexp_Ioi_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_cexp_Ioi_zero

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.susc_indicator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms susc_indicator

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.re_lt_zero_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_lt_zero_of

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.susc_debye' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms susc_debye

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.susc_lorentz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms susc_lorentz

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.isPassive_debye' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isPassive_debye

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.isPassive_lorentz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isPassive_lorentz

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.conj_cexp_inner_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conj_cexp_inner_neg

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.absorptionData_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms absorptionData_eq

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.integral_mul_cexp_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_cexp_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.contrast_eq_of_attenuation_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contrast_eq_of_attenuation_eq

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.contrast_eq_of_phase_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contrast_eq_of_phase_eq

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.im_susc_eq_of_rat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms im_susc_eq_of_rat

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.contrast_ae_eq_of_absorptionData_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contrast_ae_eq_of_absorptionData_eq

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.contrast_separable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contrast_separable

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.isCausalKernel_separable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isCausalKernel_separable

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.separable_hyps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms separable_hyps

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.eLpNorm_fourier_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_fourier_eq

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.freqTransform_neg_two_pi_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms freqTransform_neg_two_pi_mul

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.abs_evenPart_ae_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_evenPart_ae_eq

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.eLpNorm_re_susc_eq_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_re_susc_eq_im

/--
info: 'MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D.eLpNorm_re_sub_eq_im_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_re_sub_eq_im_sub

end MathlibExtTest.Analysis.Scattering.KramersKronigCausalDispersionTomography3D
