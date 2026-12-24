/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.InnerProductSpace.GeneralPOVM10C4

/-!
# Tests and axiom guards for `GeneralPOVM10C4` (AH28)

Verifies that every headline theorem in `GeneralPOVM10C4` depends strictly on the standard axioms
`[propext, Classical.choice, Quot.sound]`, with no `Lean.ofReduceBool` and no `Lean.trustCompiler`.
-/

set_option autoImplicit false

open MathlibExt.Analysis.InnerProductSpace.GeneralPOVM10C4

#check @general_povm_10_C4_capstone

/--
info: 'MathlibExt.Analysis.InnerProductSpace.GeneralPOVM10C4.povm10_isStrictPOVM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms povm10_isStrictPOVM

/--
info: 'MathlibExt.Analysis.InnerProductSpace.GeneralPOVM10C4.povm10_ker_decomp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms povm10_ker_decomp

/--
info: 'MathlibExt.Analysis.InnerProductSpace.GeneralPOVM10C4.certG_eq_LLt_add_E' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms certG_eq_LLt_add_E

/--
info: 'MathlibExt.Analysis.InnerProductSpace.GeneralPOVM10C4.certE_dd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms certE_dd

/--
info: 'MathlibExt.Analysis.InnerProductSpace.GeneralPOVM10C4.certG_quad_eq_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms certG_quad_eq_target

/--
info: 'MathlibExt.Analysis.InnerProductSpace.GeneralPOVM10C4.sumMinorSq_QParam_ge_norm_pow_six' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sumMinorSq_QParam_ge_norm_pow_six

/--
info: 'MathlibExt.Analysis.InnerProductSpace.GeneralPOVM10C4.sumMinorSq_QParam_ge_froNorm_pow_six' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sumMinorSq_QParam_ge_froNorm_pow_six

/--
info: 'MathlibExt.Analysis.InnerProductSpace.GeneralPOVM10C4.kerBasis_no_nonzero_rank_le_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kerBasis_no_nonzero_rank_le_two

/--
info: 'MathlibExt.Analysis.InnerProductSpace.GeneralPOVM10C4.povm10_quantitative_stability_rank2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms povm10_quantitative_stability_rank2

/--
info: 'MathlibExt.Analysis.InnerProductSpace.GeneralPOVM10C4.povm10_phase_retrievable_C4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms povm10_phase_retrievable_C4

/--
info: 'MathlibExt.Analysis.InnerProductSpace.GeneralPOVM10C4.povm10_pure_state_IC_C4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms povm10_pure_state_IC_C4

/--
info: 'MathlibExt.Analysis.InnerProductSpace.GeneralPOVM10C4.povm10_perturbation_ball_posDef' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms povm10_perturbation_ball_posDef

/--
info: 'MathlibExt.Analysis.InnerProductSpace.GeneralPOVM10C4.povm10_perturbation_ball_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms povm10_perturbation_ball_stability

/--
info: 'MathlibExt.Analysis.InnerProductSpace.GeneralPOVM10C4.povm10_perturbation_ball_phase_retrievable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms povm10_perturbation_ball_phase_retrievable

/--
info: 'MathlibExt.Analysis.InnerProductSpace.GeneralPOVM10C4.general_povm_10_C4_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms general_povm_10_C4_capstone
