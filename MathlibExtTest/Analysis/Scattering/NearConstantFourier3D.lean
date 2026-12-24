/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantFourier3D

/-!
# Axiom Verification for `NearConstantFourier3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantFourier3D.nullVec_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantFourier3D.nullVec_zero

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantFourier3D.norm_ew_nullVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantFourier3D.norm_ew_nullVec

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantFourier3D.linear_estimate_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantFourier3D.linear_estimate_zero

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantFourier3D.constC_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantFourier3D.constC_pos

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantFourier3D.linear_estimate_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantFourier3D.linear_estimate_all

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantFourier3D.hasExpSolutions_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantFourier3D.hasExpSolutions_zero

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantFourier3D.norm_ew_imag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantFourier3D.norm_ew_imag

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantFourier3D.memLp_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantFourier3D.memLp_entry

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantFourier3D.integrable_mul_ew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantFourier3D.integrable_mul_ew

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantFourier3D.pairing_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantFourier3D.pairing_identity

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantFourier3D.hatH_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantFourier3D.hatH_div

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantFourier3D.pairing_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantFourier3D.pairing_bound

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantFourier3D.exists_basis_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantFourier3D.exists_basis_pair

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantFourier3D.exists_basis_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantFourier3D.exists_basis_last

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantFourier3D.abs_entries_of_frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantFourier3D.abs_entries_of_frames

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantFourier3D.bil_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantFourier3D.bil_comm

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantFourier3D.frame_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantFourier3D.frame_value

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantFourier3D.expand_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantFourier3D.expand_two

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantFourier3D.entry_expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantFourier3D.entry_expand

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantFourier3D.hatH_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantFourier3D.hatH_symm

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantFourier3D.frame_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantFourier3D.frame_bound

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantFourier3D.fourier_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantFourier3D.fourier_quadratic
