/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D

/-!
# Verification Test Twin for `RoughCalderonUnrestricted3D` (AH35)

Verifies type-checking and standard-axiom purity (`propext`, `Classical.choice`, `Quot.sound`)
of all core theorems in `MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D`.
-/

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D

#check rough_calderon_unrestricted_3D_capstone
#check @unrestricted_bourgain_splitting_contraction
#check @caro_garcia_reyes_explicit_rough_stability_3D
#check @isakov_exposed_inclusion_uniqueness_3D

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D.contDiff_polyMollifier3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_polyMollifier3D

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D.integral_abs_polyMollifier1D_d1_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_abs_polyMollifier1D_d1_eq

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D.integral_abs_polyMollifier3D_d1_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_abs_polyMollifier3D_d1_eq

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D.integral_abs_polyMollifier3D_d2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_abs_polyMollifier3D_d2_le

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D.contDiff_mollify3D_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_mollify3D_two

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D.abs_fderiv_mollify3D_le_holder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_fderiv_mollify3D_le_holder

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D.abs_fderiv2_mollify3D_diag_le_holder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_fderiv2_mollify3D_diag_le_holder

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D.fderiv_mollify3D_comm_C1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_mollify3D_comm_C1

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D.unrestricted_C1_alpha_grad_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unrestricted_C1_alpha_grad_split

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D.unrestricted_bourgain_splitting_contraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unrestricted_bourgain_splitting_contraction

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D.liouvillePotentialReal_eq_sum_derivs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms liouvillePotentialReal_eq_sum_derivs

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D.norm_liouvillePotentialReal_mollify3D_le_holder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_liouvillePotentialReal_mollify3D_le_holder

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D.weak_to_mollified_alessandrini_perturb_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weak_to_mollified_alessandrini_perturb_3D

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D.caro_garcia_reyes_explicit_rough_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms caro_garcia_reyes_explicit_rough_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D.isakov_jump_alessandrini_identity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isakov_jump_alessandrini_identity_3D

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D.isakov_jump_amplitude_and_nested_uniqueness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isakov_jump_amplitude_and_nested_uniqueness_3D

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D.greenHarmonic3D_grad_sq_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms greenHarmonic3D_grad_sq_eq

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D.laplacian_greenHarmonic3D_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_greenHarmonic3D_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D.greenHarmonic3D_ball_blowup_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms greenHarmonic3D_ball_blowup_3D

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D.greenHarmonic3D_away_bound_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms greenHarmonic3D_away_bound_3D

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D.isakov_exposed_inclusion_uniqueness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isakov_exposed_inclusion_uniqueness_3D

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D.rough_calderon_unrestricted_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rough_calderon_unrestricted_3D_capstone
