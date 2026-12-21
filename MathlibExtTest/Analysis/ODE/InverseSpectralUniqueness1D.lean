/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.ODE.InverseSpectralUniqueness1D

/-!
# Verification Test Twin: 1D Inverse Spectral Uniqueness & Stability (AH41)

Verifies type-checking and strict standard-axiom hygiene (subsets of
`[propext, Classical.choice, Quot.sound]`) for all 20 public theorems of
`InverseSpectralUniqueness1D.lean`.
-/

open MathlibExt.Analysis.ODE.InverseSpectralUniqueness1D

#check inverse_spectral_uniqueness_1d_capstone
#check @ambarzumian_theorem_1D
#check @ambarzumian_quantitative_L2_stability_1D
#check @discrete_hochstadt_lieberman_half_potential_uniqueness
#check @discrete_symmetric_single_spectrum_uniqueness

/--
info: 'MathlibExt.Analysis.ODE.InverseSpectralUniqueness1D.ambarzumian_theorem_1D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ambarzumian_theorem_1D

/--
info: 'MathlibExt.Analysis.ODE.InverseSpectralUniqueness1D.ambarzumian_quantitative_primitive_stability_1D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ambarzumian_quantitative_primitive_stability_1D

/--
info: 'MathlibExt.Analysis.ODE.InverseSpectralUniqueness1D.ambarzumian_quantitative_L2_stability_1D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ambarzumian_quantitative_L2_stability_1D

/--
info: 'MathlibExt.Analysis.ODE.InverseSpectralUniqueness1D.sturm_liouville_wronskian_diff_eq_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sturm_liouville_wronskian_diff_eq_integral

/--
info: 'MathlibExt.Analysis.ODE.InverseSpectralUniqueness1D.sturm_liouville_eigenfunction_orthogonality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sturm_liouville_eigenfunction_orthogonality

/--
info: 'MathlibExt.Analysis.ODE.InverseSpectralUniqueness1D.sturm_liouville_isospectral_orthogonality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sturm_liouville_isospectral_orthogonality

/--
info: 'MathlibExt.Analysis.ODE.InverseSpectralUniqueness1D.borg_cosine_moment_uniqueness_1D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms borg_cosine_moment_uniqueness_1D

/--
info: 'MathlibExt.Analysis.ODE.InverseSpectralUniqueness1D.borg_symmetric_single_spectrum_linearized_uniqueness_1D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms borg_symmetric_single_spectrum_linearized_uniqueness_1D

/--
info: 'MathlibExt.Analysis.ODE.InverseSpectralUniqueness1D.schrodMatrix_isSymm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms schrodMatrix_isSymm

/--
info: 'MathlibExt.Analysis.ODE.InverseSpectralUniqueness1D.schrodPoly_monic_and_natDegree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms schrodPoly_monic_and_natDegree

/--
info: 'MathlibExt.Analysis.ODE.InverseSpectralUniqueness1D.schrodPoly_isCoprime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms schrodPoly_isCoprime

/--
info: 'MathlibExt.Analysis.ODE.InverseSpectralUniqueness1D.schrodPoly_split_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms schrodPoly_split_identity

/--
info: 'MathlibExt.Analysis.ODE.InverseSpectralUniqueness1D.schrodMatrix_charpoly_eq_schrodPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms schrodMatrix_charpoly_eq_schrodPoly

/--
info: 'MathlibExt.Analysis.ODE.InverseSpectralUniqueness1D.schrodPoly_christoffel_darboux_det' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms schrodPoly_christoffel_darboux_det

/--
info: 'MathlibExt.Analysis.ODE.InverseSpectralUniqueness1D.schrodPoly_real_simple_interlacing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms schrodPoly_real_simple_interlacing

/--
info: 'MathlibExt.Analysis.ODE.InverseSpectralUniqueness1D.discrete_borg_two_spectrum_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms discrete_borg_two_spectrum_uniqueness

/--
info: 'MathlibExt.Analysis.ODE.InverseSpectralUniqueness1D.discrete_hochstadt_lieberman_half_potential_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms discrete_hochstadt_lieberman_half_potential_uniqueness

/--
info: 'MathlibExt.Analysis.ODE.InverseSpectralUniqueness1D.discrete_symmetric_single_spectrum_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms discrete_symmetric_single_spectrum_uniqueness

/--
info: 'MathlibExt.Analysis.ODE.InverseSpectralUniqueness1D.discrete_borg_trace_and_last_entry_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms discrete_borg_trace_and_last_entry_stability

/--
info: 'MathlibExt.Analysis.ODE.InverseSpectralUniqueness1D.inverse_spectral_uniqueness_1d_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inverse_spectral_uniqueness_1d_capstone
