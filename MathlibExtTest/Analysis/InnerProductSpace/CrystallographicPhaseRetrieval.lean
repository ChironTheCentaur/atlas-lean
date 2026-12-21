/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.InnerProductSpace.CrystallographicPhaseRetrieval

/-!
# Verification Test Twin: Crystallographic Phase Retrieval (AH40)

Verifies type-checking and strict standard-axiom hygiene (`[propext, Classical.choice, Quot.sound]`)
for all 21 public theorems of `CrystallographicPhaseRetrieval.lean`.
-/

open MathlibExt.Analysis.InnerProductSpace.CrystallographicPhaseRetrieval

#check crystallographic_phase_retrieval_capstone
#check @bispectrum_global_orbit_uniqueness
#check @bispectrum_quantitative_orbit_stability
#check @lacunary_blind_nonneg_crystallographic_uniqueness

/--
info: 'MathlibExt.Analysis.InnerProductSpace.CrystallographicPhaseRetrieval.dft_inversion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dft_inversion

/--
info: 'MathlibExt.Analysis.InnerProductSpace.CrystallographicPhaseRetrieval.dft_parseval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dft_parseval

/--
info: 'MathlibExt.Analysis.InnerProductSpace.CrystallographicPhaseRetrieval.dft_autocorr_eq_powerSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dft_autocorr_eq_powerSpec

/--
info: 'MathlibExt.Analysis.InnerProductSpace.CrystallographicPhaseRetrieval.powerSpec_eq_iff_autocorr_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms powerSpec_eq_iff_autocorr_eq

/--
info: 'MathlibExt.Analysis.InnerProductSpace.CrystallographicPhaseRetrieval.powerSpec_eq_of_sameCrystOrbit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms powerSpec_eq_of_sameCrystOrbit

/--
info: 'MathlibExt.Analysis.InnerProductSpace.CrystallographicPhaseRetrieval.powerSpec_cyclicConv_homometric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms powerSpec_cyclicConv_homometric

/--
info: 'MathlibExt.Analysis.InnerProductSpace.CrystallographicPhaseRetrieval.powerSpec_nonuniqueness_complex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms powerSpec_nonuniqueness_complex

/--
info: 'MathlibExt.Analysis.InnerProductSpace.CrystallographicPhaseRetrieval.powerSpec_nonuniqueness_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms powerSpec_nonuniqueness_real

/--
info: 'MathlibExt.Analysis.InnerProductSpace.CrystallographicPhaseRetrieval.bispectrum_cyclicShift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bispectrum_cyclicShift

/--
info: 'MathlibExt.Analysis.InnerProductSpace.CrystallographicPhaseRetrieval.dft2_tripleCorr_eq_bispectrum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dft2_tripleCorr_eq_bispectrum

/--
info: 'MathlibExt.Analysis.InnerProductSpace.CrystallographicPhaseRetrieval.unitCircle_pow_close_one_approx_dftRoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unitCircle_pow_close_one_approx_dftRoot

/--
info: 'MathlibExt.Analysis.InnerProductSpace.CrystallographicPhaseRetrieval.bispectrum_global_orbit_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bispectrum_global_orbit_uniqueness

/--
info: 'MathlibExt.Analysis.InnerProductSpace.CrystallographicPhaseRetrieval.bispectrum_quantitative_orbit_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bispectrum_quantitative_orbit_stability

/--
info: 'MathlibExt.Analysis.InnerProductSpace.CrystallographicPhaseRetrieval.autocorr_eq_of_isSidonMod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms autocorr_eq_of_isSidonMod

/--
info: 'MathlibExt.Analysis.InnerProductSpace.CrystallographicPhaseRetrieval.sidon_known_support_phase_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sidon_known_support_phase_uniqueness

/--
info: 'MathlibExt.Analysis.InnerProductSpace.CrystallographicPhaseRetrieval.sidon_dihedral_support_cryst_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sidon_dihedral_support_cryst_uniqueness

/--
info: 'MathlibExt.Analysis.InnerProductSpace.CrystallographicPhaseRetrieval.lacunary_isSidonMod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lacunary_isSidonMod

/--
info: 'MathlibExt.Analysis.InnerProductSpace.CrystallographicPhaseRetrieval.lacunary_blind_support_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lacunary_blind_support_recovery

/--
info: 'MathlibExt.Analysis.InnerProductSpace.CrystallographicPhaseRetrieval.lacunary_blind_nonneg_crystallographic_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lacunary_blind_nonneg_crystallographic_uniqueness

/--
info: 'MathlibExt.Analysis.InnerProductSpace.CrystallographicPhaseRetrieval.lacunary_blind_complex_sidon_crystallographic_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lacunary_blind_complex_sidon_crystallographic_uniqueness

/--
info: 'MathlibExt.Analysis.InnerProductSpace.CrystallographicPhaseRetrieval.crystallographic_phase_retrieval_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crystallographic_phase_retrieval_capstone
