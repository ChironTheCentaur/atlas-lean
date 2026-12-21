/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval

/-!
# Tests for `MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval` (AH29)

Axiom hygiene checks: every theorem of the module depends only on the standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

@[expose] public section

open MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.dft_eq_zmod_dft' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dft_eq_zmod_dft

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.idft_eq_zmod_invDFT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms idft_eq_zmod_invDFT

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.idft_dft' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms idft_dft

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.dft_idft' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dft_idft

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.dft_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dft_injective

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.dft_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dft_sub

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.dft_cyclicShift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dft_cyclicShift

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.dft_reflect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dft_reflect

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.conj_dft' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conj_dft

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.sum_dft_mul_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_dft_mul_conj

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.plancherel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms plancherel

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.powerSpec_cyclicShift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms powerSpec_cyclicShift

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.bispectrum_cyclicShift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bispectrum_cyclicShift

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.dft_toComplex_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dft_toComplex_neg

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.dft_toComplex_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dft_toComplex_zero

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.powerSpec_reflect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms powerSpec_reflect

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.bispectrum_reflect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bispectrum_reflect

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.bispectrum_zero_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bispectrum_zero_zero

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.bispectrum_neg_toComplex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bispectrum_neg_toComplex

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.norm_pow_sub_pow_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_pow_sub_pow_le

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.exists_stdAddChar_near' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_stdAddChar_near

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.exists_stdAddChar_near_of_approx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_stdAddChar_near_of_approx

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.unitPart_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unitPart_mul

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.unitPart_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unitPart_conj

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.norm_unitPart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_unitPart

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.norm_unitPart_sub_one_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_unitPart_sub_one_le

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.ratio_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ratio_core

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.abs_sub_le_of_abs_cube_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_sub_le_of_abs_cube_sub_le

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.norm_dft_zero_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_dft_zero_sub_le

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.exists_unit_ratio' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_unit_ratio

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.abs_norm_dft_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_norm_dft_sub_le

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.exists_cyclicShift_sum_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_cyclicShift_sum_sq_le

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.exists_cyclicShift_of_bispectrum_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_cyclicShift_of_bispectrum_eq

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.atomSites_not_translate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms atomSites_not_translate

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.dft_atoms7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dft_atoms7

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.dft_atoms7_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dft_atoms7_ne_zero

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.reflect_atoms7_ne_cyclicShift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reflect_atoms7_ne_cyclicShift

/--
info: 'MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval.atoms7_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms atoms7_counterexample
