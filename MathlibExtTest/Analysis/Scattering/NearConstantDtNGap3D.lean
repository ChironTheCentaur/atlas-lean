/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantDtNGap3D

/-!
# Axiom Verification for `NearConstantDtNGap3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.dtnGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.dtnGap

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.GapLe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.GapLe

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.dtnGap_eq_bilin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.dtnGap_eq_bilin

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.lift_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.lift_eq_self

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.dtnGap_of_solutions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.dtnGap_of_solutions

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.dtnGap_of_solutions'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.dtnGap_of_solutions'

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.constH1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.constH1

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.h1GradNormSq_constH1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.h1GradNormSq_constH1

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.bilin_constH1_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.bilin_constH1_right

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.bilin_constH1_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.bilin_constH1_left

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.lift_constH1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.lift_constH1

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.pairing_add_const_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.pairing_add_const_left

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.pairing_add_const_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.pairing_add_const_right

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.dtnGap_add_const_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.dtnGap_add_const_left

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.dtnGap_add_const_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.dtnGap_add_const_right

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.bilin_lift_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.bilin_lift_self

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.gradNorm_lift_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.gradNorm_lift_le

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.sqrt_gradNormSq_le_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.sqrt_gradNormSq_le_norm

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.bilin_lift_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.bilin_lift_le

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.bilin_lift_le_dtnGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.bilin_lift_le_dtnGap

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.dtnGap_le_bilin_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.dtnGap_le_bilin_lift

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.lift_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.lift_smul

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.pairingₗ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.pairingₗ

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.abs_pairing_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.abs_pairing_le

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.pairingL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.pairingL

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.pairingL_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.pairingL_apply

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.continuous_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.continuous_pairing

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.dtnGap_eq_zero_of_hasEqual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.dtnGap_eq_zero_of_hasEqual

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.gapLe_zero_of_hasEqual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.gapLe_zero_of_hasEqual

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.hasEqual_of_gapLe_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.hasEqual_of_gapLe_zero
