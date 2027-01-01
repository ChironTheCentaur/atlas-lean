/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.GaugePenaltyLocalization3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.GaugePenaltyLocalization3D`
-/

open MathlibExt.Analysis.Scattering.GaugePenaltyLocalization3D

/-- The named freezing hypothesis holds for a constant coefficient. -/
example (F : ℝ) : NegSobMult F (fun _ => (2 : ℝ)) 2 := by
  simpa using negSobMult_const F 2

/-- The `√2` table entries are at most `1`. -/
example : |cT 1| ≤ 1 := abs_cT_le 1

/--
info: 'MathlibExt.Analysis.Scattering.GaugePenaltyLocalization3D.divScatCurvedOp_cut'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms divScatCurvedOp_cut

/--
info: 'MathlibExt.Analysis.Scattering.GaugePenaltyLocalization3D.yuk_form'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms yuk_form

/--
info: 'MathlibExt.Analysis.Scattering.GaugePenaltyLocalization3D.rateKernel_yKer'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rateKernel_yKer

/--
info: 'MathlibExt.Analysis.Scattering.GaugePenaltyLocalization3D.exists_comm_core'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_comm_core

/--
info: 'MathlibExt.Analysis.Scattering.GaugePenaltyLocalization3D.exists_comm_bound'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_comm_bound

/--
info: 'MathlibExt.Analysis.Scattering.GaugePenaltyLocalization3D.exists_errComm_bound'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_errComm_bound

/--
info: 'MathlibExt.Analysis.Scattering.GaugePenaltyLocalization3D.errOp_cut_bound'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms errOp_cut_bound

/--
info: 'MathlibExt.Analysis.Scattering.GaugePenaltyLocalization3D.gauge_penalty_localization'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gauge_penalty_localization

/--
info: 'MathlibExt.Analysis.Scattering.GaugePenaltyLocalization3D.sum_frozen_le_scatPenBox'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_frozen_le_scatPenBox

/--
info: 'MathlibExt.Analysis.Scattering.GaugePenaltyLocalization3D.commutator_term_needed'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms commutator_term_needed

/--
info: 'MathlibExt.Analysis.Scattering.GaugePenaltyLocalization3D.negSobMult_const'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms negSobMult_const
