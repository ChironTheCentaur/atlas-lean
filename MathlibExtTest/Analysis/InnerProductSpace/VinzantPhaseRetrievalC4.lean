/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.InnerProductSpace.VinzantPhaseRetrievalC4

/-!
# Tests and axiom guards for `VinzantPhaseRetrievalC4` (AH23)

Verifies that every headline theorem in `VinzantPhaseRetrievalC4` depends strictly on the
standard axioms `[propext, Classical.choice, Quot.sound]`, with no `native_decide`,
no `Lean.ofReduceBool`, and no `Lean.trustCompiler`.
-/

set_option autoImplicit false

open MathlibExt.Analysis.InnerProductSpace.VinzantPhaseRetrievalC4

#check @vinzant_phase_retrieval_C4_capstone

/--
info: 'MathlibExt.Analysis.InnerProductSpace.VinzantPhaseRetrievalC4.sum_sq_add_quad_eq_quad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_sq_add_quad_eq_quad

/--
info: 'MathlibExt.Analysis.InnerProductSpace.VinzantPhaseRetrievalC4.diagDom_quadForm_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diagDom_quadForm_nonneg

/--
info: 'MathlibExt.Analysis.InnerProductSpace.VinzantPhaseRetrievalC4.outer4_eq_iff_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms outer4_eq_iff_phase

/--
info: 'MathlibExt.Analysis.InnerProductSpace.VinzantPhaseRetrievalC4.vinzant_ker_decomp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vinzant_ker_decomp

/--
info: 'MathlibExt.Analysis.InnerProductSpace.VinzantPhaseRetrievalC4.certG_eq_LLt_add_E' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms certG_eq_LLt_add_E

/--
info: 'MathlibExt.Analysis.InnerProductSpace.VinzantPhaseRetrievalC4.certE_dd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms certE_dd

/--
info: 'MathlibExt.Analysis.InnerProductSpace.VinzantPhaseRetrievalC4.certG_quad_eq_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms certG_quad_eq_target

/--
info: 'MathlibExt.Analysis.InnerProductSpace.VinzantPhaseRetrievalC4.sumMinorSq_QParam_ge_norm_pow_six' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sumMinorSq_QParam_ge_norm_pow_six

/--
info: 'MathlibExt.Analysis.InnerProductSpace.VinzantPhaseRetrievalC4.sumMinorSq_QParam_ge_froNorm_pow_six' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sumMinorSq_QParam_ge_froNorm_pow_six

/--
info: 'MathlibExt.Analysis.InnerProductSpace.VinzantPhaseRetrievalC4.vinzant_quantitative_stability_rank2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vinzant_quantitative_stability_rank2

/--
info: 'MathlibExt.Analysis.InnerProductSpace.VinzantPhaseRetrievalC4.vinzant_11_vectors_phase_retrievable_C4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vinzant_11_vectors_phase_retrievable_C4

/--
info: 'MathlibExt.Analysis.InnerProductSpace.VinzantPhaseRetrievalC4.vinzant_perturbation_ball_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vinzant_perturbation_ball_stability

/--
info: 'MathlibExt.Analysis.InnerProductSpace.VinzantPhaseRetrievalC4.vinzant_perturbation_ball_phase_retrievable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vinzant_perturbation_ball_phase_retrievable

/--
info: 'MathlibExt.Analysis.InnerProductSpace.VinzantPhaseRetrievalC4.vinzant_phase_retrieval_C4_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vinzant_phase_retrieval_C4_capstone
