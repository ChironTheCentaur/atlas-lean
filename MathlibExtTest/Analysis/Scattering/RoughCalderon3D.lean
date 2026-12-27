/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.RoughCalderon3D

/-!
# Tests and axiom guards for `RoughCalderon3D` (AH26)

Verifies that every headline theorem in `RoughCalderon3D` depends strictly on the standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.RoughCalderon3D

#check @rough_calderon_3D_capstone

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderon3D.rough_calderon_potential_uniqueness_L2_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rough_calderon_potential_uniqueness_L2_3D

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderon3D.rough_calderon_cond_uniqueness_Lp_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rough_calderon_cond_uniqueness_Lp_3D

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderon3D.rough_calderon_cond_log_stability_L2_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rough_calderon_cond_log_stability_L2_3D

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderon3D.weak_alessandrini_identity_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weak_alessandrini_identity_ND

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderon3D.weakCondEnergy_eq_flux_of_C2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weakCondEnergy_eq_flux_of_C2

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderon3D.weakCondEnergy_congr_bdry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weakCondEnergy_congr_bdry

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderon3D.weak_elliptic_coercivity_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weak_elliptic_coercivity_ND

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderon3D.contDiff_polyMollifier1D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_polyMollifier1D

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderon3D.integral_polyMollifier1D_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_polyMollifier1D_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderon3D.mollify3D_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mollify3D_bounds

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderon3D.abs_mollify3D_sub_le_holder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_mollify3D_sub_le_holder

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderon3D.rough_calderon_mollified_balanced_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rough_calderon_mollified_balanced_rate

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderon3D.ht_inv_laplacian_symbol_contraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ht_inv_laplacian_symbol_contraction

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderon3D.haberman_tataru_ball_avg_half_decay_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms haberman_tataru_ball_avg_half_decay_3D

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderon3D.haberman_tataru_small_lip_contraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms haberman_tataru_small_lip_contraction

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderon3D.rough_calderon_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rough_calderon_3D_capstone
