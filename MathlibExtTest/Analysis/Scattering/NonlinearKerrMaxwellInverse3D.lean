/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.NonlinearKerrMaxwellInverse3D

/-!
# Verification Test Twin: 3D Cubic Nonlinear Helmholtz & Vector Kerr–Maxwell Inverse Problems (AH42)

Verifies type-checking and strict standard-axiom hygiene (subsets of
`[propext, Classical.choice, Quot.sound]`) for all 21 public theorems of
`NonlinearKerrMaxwellInverse3D.lean`.
-/

open MathlibExt.Analysis.Scattering.NonlinearKerrMaxwellInverse3D

#check nonlinear_kerr_maxwell_inverse_3d_capstone
#check @cubic_polarization_eight_point
#check @cubic_kerr_vector_polarization_eight_point
#check @exists_four_unit_plane_waves_covering_4k_ball
#check @cubic_helmholtz_L2_polynomial_holder_stability_3D
#check @kerr_maxwell_fixed_k_uniqueness_and_holder_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMaxwellInverse3D.cubic_polarization_eight_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cubic_polarization_eight_point

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMaxwellInverse3D.cubic_kerr_vector_polarization_eight_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cubic_kerr_vector_polarization_eight_point

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMaxwellInverse3D.cubic_kerr_shared_pol_eight_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cubic_kerr_shared_pol_eight_point

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMaxwellInverse3D.cubic_helmholtz_third_order_pde' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cubic_helmholtz_third_order_pde

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMaxwellInverse3D.exists_unit_orth_R3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_unit_orth_R3

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMaxwellInverse3D.exists_four_unit_plane_waves_covering_4k_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_four_unit_plane_waves_covering_4k_ball

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMaxwellInverse3D.scalarPlaneWave_helmholtz_and_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scalarPlaneWave_helmholtz_and_bounds

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMaxwellInverse3D.emPlaneWave_kerr_quadrilinear_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms emPlaneWave_kerr_quadrilinear_product

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMaxwellInverse3D.cubic_helmholtz_quadrilinear_alessandrini_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cubic_helmholtz_quadrilinear_alessandrini_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMaxwellInverse3D.cubic_helmholtz_fourier_recovery_4k_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cubic_helmholtz_fourier_recovery_4k_ball

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMaxwellInverse3D.cubic_helmholtz_fixed_k_global_uniqueness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cubic_helmholtz_fixed_k_global_uniqueness_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMaxwellInverse3D.cubic_helmholtz_lipschitz_fourier_stability_4k_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cubic_helmholtz_lipschitz_fourier_stability_4k_ball

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMaxwellInverse3D.cubic_helmholtz_L2_polynomial_holder_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cubic_helmholtz_L2_polynomial_holder_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMaxwellInverse3D.div3_cross3_eq_cDot_curl3_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms div3_cross3_eq_cDot_curl3_sub

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMaxwellInverse3D.box_divergence_theorem_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms box_divergence_theorem_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMaxwellInverse3D.box_vector_maxwell_greens_identity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms box_vector_maxwell_greens_identity_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMaxwellInverse3D.norm_vecMaxwellBoundaryFlux3D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_vecMaxwellBoundaryFlux3D_le

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMaxwellInverse3D.kerr_maxwell_quadrilinear_fourier_recovery_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kerr_maxwell_quadrilinear_fourier_recovery_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMaxwellInverse3D.kerr_maxwell_lipschitz_fourier_stability_4k_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kerr_maxwell_lipschitz_fourier_stability_4k_ball

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMaxwellInverse3D.kerr_maxwell_fixed_k_uniqueness_and_holder_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kerr_maxwell_fixed_k_uniqueness_and_holder_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMaxwellInverse3D.nonlinear_kerr_maxwell_inverse_3d_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonlinear_kerr_maxwell_inverse_3d_capstone
