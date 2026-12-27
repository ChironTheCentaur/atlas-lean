/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D

/-!
# Verification Test Twin for `RoughAnisotropicCalderon3D` (AH36)

Verifies type-checking and standard-axiom purity (`propext`, `Classical.choice`, `Quot.sound`)
of all core theorems in `MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D`.
-/

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D

#check rough_anisotropic_calderon_3D_capstone
#check @rough_holder_aniso_bdry_energy_asymp_3D
#check @rough_holder_aniso_bdry_determination_3D
#check @rough_cta_curved_anisotropic_stability_3D
#check @rough_cta_curved_anisotropic_uniqueness_3D
#check @kohn_vogelius_piecewise_analytic_aniso_3D

/--
info: 'MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.contDiff_smoothstep7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_smoothstep7

/--
info: 'MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.integral_sq_polyMollifier1D_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_sq_polyMollifier1D_eq

/--
info: 'MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.weak_aniso_dirichlet_energy_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weak_aniso_dirichlet_energy_gap

/--
info: 'MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.roughWkb_bdry_trace_indep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms roughWkb_bdry_trace_indep

/--
info: 'MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.roughWkbPair_const_energy_asymp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms roughWkbPair_const_energy_asymp

/--
info: 'MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.roughWkbPair_holder_energy_err' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms roughWkbPair_holder_energy_err

/--
info: 'MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.roughWkb_holder_bilin_err' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms roughWkb_holder_bilin_err

/--
info: 'MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.roughWkb_const_pde_Hinv_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms roughWkb_const_pde_Hinv_bound

/--
info: 'MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.rough_holder_aniso_bdry_energy_asymp_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rough_holder_aniso_bdry_energy_asymp_3D

/--
info: 'MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.rough_holder_aniso_bdry_determination_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rough_holder_aniso_bdry_determination_3D

/--
info: 'MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.ctaPotential_eq_sum_derivs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ctaPotential_eq_sum_derivs

/--
info: 'MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.norm_ctaPotential_mollify3D_le_holder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_ctaPotential_mollify3D_le_holder

/--
info: 'MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.cta_weak_to_mollified_alessandrini_perturb_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cta_weak_to_mollified_alessandrini_perturb_3D

/--
info: 'MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.rough_cta_curved_anisotropic_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rough_cta_curved_anisotropic_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.rough_cta_curved_anisotropic_uniqueness_of_mollified_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rough_cta_curved_anisotropic_uniqueness_of_mollified_3D

/--
info: 'MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.rough_cta_curved_anisotropic_uniqueness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rough_cta_curved_anisotropic_uniqueness_3D

/--
info: 'MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.isAnisoElliptic_anisoJumpCond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isAnisoElliptic_anisoJumpCond

/--
info: 'MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.aniso_jump_alessandrini_identity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aniso_jump_alessandrini_identity_3D

/--
info: 'MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.aniso_jump_amplitude_and_nested_uniqueness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aniso_jump_amplitude_and_nested_uniqueness_3D

/--
info: 'MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.aniso_greenHarmonic3D_ball_blowup_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aniso_greenHarmonic3D_ball_blowup_3D

/--
info: 'MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.aniso_greenHarmonic3D_away_bound_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aniso_greenHarmonic3D_away_bound_3D

/--
info: 'MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.aniso_isakov_exposed_inclusion_uniqueness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aniso_isakov_exposed_inclusion_uniqueness_3D

/--
info: 'MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.kohn_vogelius_piecewise_analytic_aniso_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kohn_vogelius_piecewise_analytic_aniso_3D

/--
info: 'MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.rough_anisotropic_calderon_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rough_anisotropic_calderon_3D_capstone
