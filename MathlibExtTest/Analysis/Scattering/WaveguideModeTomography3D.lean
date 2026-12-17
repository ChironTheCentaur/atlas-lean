/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.WaveguideModeTomography3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.WaveguideModeTomography3D`

Axiom hygiene checks: every theorem of the slab waveguide mode tomography module depends only on
the standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.WaveguideModeTomography3D

open MathlibExt.Analysis.Scattering.WaveguideModeTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.modeFreq_mul_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms modeFreq_mul_self

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.integral_cosMode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_cosMode

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.cos_natAbs_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cos_natAbs_mul

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.cosMode_mul_cosMode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cosMode_mul_cosMode

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.sinMode_mul_sinMode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sinMode_mul_sinMode

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.integral_cosMode_mul_cosMode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_cosMode_mul_cosMode

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.integral_sinMode_mul_sinMode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_sinMode_mul_sinMode

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.intervalIntegrable_mul_cosMode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms intervalIntegrable_mul_cosMode

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.neumannData_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms neumannData_eq

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.dirichletData_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirichletData_eq

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.neumannInvert_eq_cosCoeff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms neumannInvert_eq_cosCoeff

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.neumannInvert_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms neumannInvert_congr

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.norm_neumannInvert_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_neumannInvert_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.cosCoeff_zero_sub_even' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cosCoeff_zero_sub_even

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.cosCoeff_one_sub_odd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cosCoeff_one_sub_odd

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.continuous_wallComb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_wallComb

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.integral_wallComb_mul_cosMode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_wallComb_mul_cosMode

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.comb_coeff_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms comb_coeff_eq

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.cosCoeff_wallComb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cosCoeff_wallComb

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.even_natAbs_sub_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms even_natAbs_sub_iff

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.dirichletData_wallComb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirichletData_wallComb

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.neumannData_wallComb_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms neumannData_wallComb_zero

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.modeFreq_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms modeFreq_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.isPropagating_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isPropagating_iff

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.isPropagating_iff_lt_ceil' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isPropagating_iff_lt_ceil

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.dirichlet_propagating_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirichlet_propagating_iff

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.card_dirichlet_propagating' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms card_dirichlet_propagating

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.beta_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms beta_sq

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.im_beta_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms im_beta_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.norm_exp_beta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_exp_beta

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.sub_le_gammaEv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sub_le_gammaEv

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.norm_exp_beta_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_exp_beta_le

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.exp_neg_modeFreq_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_neg_modeFreq_mul

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.exp_neg_ratio_lt_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_neg_ratio_lt_one

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.summable_norm_exp_beta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms summable_norm_exp_beta

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.not_summable_norm_exp_beta_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_summable_norm_exp_beta_zero

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.tsum_norm_exp_beta_tail_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tsum_norm_exp_beta_tail_le

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.tendsto_norm_exp_beta_evanescent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_norm_exp_beta_evanescent

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.norm_exp_beta_propagating' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_exp_beta_propagating

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.modalKernel_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms modalKernel_neg

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.hasDerivAt_modalKernel_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_modalKernel_pos

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.hasDerivAt_modalKernel_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_modalKernel_neg

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.deriv_modalKernel_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_modalKernel_pos

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.hasDerivAt_deriv_modalKernel_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_deriv_modalKernel_pos

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.tendsto_modalKernel_jump' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_modalKernel_jump

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.hasDerivAt_sinMode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_sinMode

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.hasDerivAt_cosMode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_cosMode

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.hasDerivAt_deriv_sinMode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_deriv_sinMode

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.sinMode_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sinMode_boundary

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.deriv_cosMode_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_cosMode_boundary

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.modalTerm_helmholtz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms modalTerm_helmholtz

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.norm_modalGreenTerm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_modalGreenTerm_le

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.summable_modalGreenTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms summable_modalGreenTerm

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.neumann_modal_born_inversion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms neumann_modal_born_inversion

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.neumann_modal_born_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms neumann_modal_born_stability

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.hTrans_wallCombContrast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hTrans_wallCombContrast

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.bornDirichlet_wallCombContrast_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornDirichlet_wallCombContrast_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.bornNeumann_wallCombContrast_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornNeumann_wallCombContrast_zero

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.inner_eVert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_eVert

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.guidedMode_eq_planeWaves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms guidedMode_eq_planeWaves

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.norm_eVert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_eVert

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.norm_add_smul_eVert_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_add_smul_eVert_sq

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.norm_dir_of_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_dir_of_sq

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.norm_dirUp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_dirUp

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.norm_dirDown' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_dirDown

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.contDiff_planeWaveFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_planeWaveFun

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.helmholtz_guidedMode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_guidedMode

/--
info: 'MathlibExt.Analysis.Scattering.WaveguideModeTomography3D.guidedMode_walls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms guidedMode_walls

end MathlibExtTest.Analysis.Scattering.WaveguideModeTomography3D
