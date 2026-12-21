/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SpectralInjectivity3D

/-!
# Tests and axiom guards for `SpectralInjectivity3D` (AH30)

Verifies that every theorem in `SpectralInjectivity3D` (3D box Borg–Levinson spectral
determination and discrete Gabor STFT phase retrieval) depends strictly on the
standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.SpectralInjectivity3D

/--
info: 'MathlibExt.Analysis.Scattering.SpectralInjectivity3D.box_schrodinger_alessandrini_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms box_schrodinger_alessandrini_identity

/--
info: 'MathlibExt.Analysis.Scattering.SpectralInjectivity3D.boxOutwardFluxND_eq_zero_of_dirichlet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxOutwardFluxND_eq_zero_of_dirichlet

/--
info: 'MathlibExt.Analysis.Scattering.SpectralInjectivity3D.box_spectral_coefficient_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms box_spectral_coefficient_identity

/--
info: 'MathlibExt.Analysis.Scattering.SpectralInjectivity3D.box_spectral_coefficient_eq_of_boundary_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms box_spectral_coefficient_eq_of_boundary_data

/--
info: 'MathlibExt.Analysis.Scattering.SpectralInjectivity3D.weylTitchmarsh_eq_of_boundary_spectral_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weylTitchmarsh_eq_of_boundary_spectral_data

/--
info: 'MathlibExt.Analysis.Scattering.SpectralInjectivity3D.tendsto_weylTitchmarshTrunc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_weylTitchmarshTrunc

/--
info: 'MathlibExt.Analysis.Scattering.SpectralInjectivity3D.box_alessandrini_orthogonality_of_cauchy_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms box_alessandrini_orthogonality_of_cauchy_data

/--
info: 'MathlibExt.Analysis.Scattering.SpectralInjectivity3D.box_borg_levinson_fourier_mode_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms box_borg_levinson_fourier_mode_eq

/--
info: 'MathlibExt.Analysis.Scattering.SpectralInjectivity3D.box_borg_levinson_fourier_mode_eq_zero_of_cgo_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms box_borg_levinson_fourier_mode_eq_zero_of_cgo_family

/--
info: 'MathlibExt.Analysis.Scattering.SpectralInjectivity3D.spectralResolvent_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectralResolvent_apply

/--
info: 'MathlibExt.Analysis.Scattering.SpectralInjectivity3D.sub_smul_one_mul_spectralResolvent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sub_smul_one_mul_spectralResolvent

/--
info: 'MathlibExt.Analysis.Scattering.SpectralInjectivity3D.resolvent_eq_spectralResolvent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms resolvent_eq_spectralResolvent

/--
info: 'MathlibExt.Analysis.Scattering.SpectralInjectivity3D.weyl_eq_of_boundary_spectral_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weyl_eq_of_boundary_spectral_data

/--
info: 'MathlibExt.Analysis.Scattering.SpectralInjectivity3D.dotProduct_mulVec_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dotProduct_mulVec_symm

/--
info: 'MathlibExt.Analysis.Scattering.SpectralInjectivity3D.discreteSchrodinger_sub_transpose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms discreteSchrodinger_sub_transpose

/--
info: 'MathlibExt.Analysis.Scattering.SpectralInjectivity3D.discrete_alessandrini_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms discrete_alessandrini_identity

/--
info: 'MathlibExt.Analysis.Scattering.SpectralInjectivity3D.discrete_alessandrini_orthogonality_of_weyl_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms discrete_alessandrini_orthogonality_of_weyl_eq

/--
info: 'MathlibExt.Analysis.Scattering.SpectralInjectivity3D.eq_of_forall_addChar_sum_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_forall_addChar_sum_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.SpectralInjectivity3D.discrete_box_potential_eq_of_fourier_modes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms discrete_box_potential_eq_of_fourier_modes

/--
info: 'MathlibExt.Analysis.Scattering.SpectralInjectivity3D.discrete_box_borg_levinson_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms discrete_box_borg_levinson_injective

/--
info: 'MathlibExt.Analysis.Scattering.SpectralInjectivity3D.discrete_box_borg_levinson_injective_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms discrete_box_borg_levinson_injective_full

/--
info: 'MathlibExt.Analysis.Scattering.SpectralInjectivity3D.sum_stdAddChar_mul_eq_ite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_stdAddChar_mul_eq_ite

/--
info: 'MathlibExt.Analysis.Scattering.SpectralInjectivity3D.conj_stdAddChar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conj_stdAddChar

/--
info: 'MathlibExt.Analysis.Scattering.SpectralInjectivity3D.stdAddChar_neg_mul_eq_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stdAddChar_neg_mul_eq_pow

/--
info: 'MathlibExt.Analysis.Scattering.SpectralInjectivity3D.sq_norm_eq_mul_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_norm_eq_mul_conj

/--
info: 'MathlibExt.Analysis.Scattering.SpectralInjectivity3D.sum_sq_norm_gaborSTFT_mul_char' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_sq_norm_gaborSTFT_mul_char

/--
info: 'MathlibExt.Analysis.Scattering.SpectralInjectivity3D.sum_char_mul_stftCorrelation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_char_mul_stftCorrelation

/--
info: 'MathlibExt.Analysis.Scattering.SpectralInjectivity3D.sum_ambig_mul_char' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_ambig_mul_char

/--
info: 'MathlibExt.Analysis.Scattering.SpectralInjectivity3D.exists_phase_of_outer_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_phase_of_outer_eq

/--
info: 'MathlibExt.Analysis.Scattering.SpectralInjectivity3D.gabor_phase_retrieval_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gabor_phase_retrieval_unique

/--
info: 'MathlibExt.Analysis.Scattering.SpectralInjectivity3D.ambig_oddWindow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ambig_oddWindow

/--
info: 'MathlibExt.Analysis.Scattering.SpectralInjectivity3D.stdAddChar_ne_neg_one_of_odd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stdAddChar_ne_neg_one_of_odd

/--
info: 'MathlibExt.Analysis.Scattering.SpectralInjectivity3D.ambig_oddWindow_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ambig_oddWindow_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.SpectralInjectivity3D.ambig_oddWindow_three_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ambig_oddWindow_three_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.SpectralInjectivity3D.gabor_phase_retrieval_oddWindow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gabor_phase_retrieval_oddWindow
