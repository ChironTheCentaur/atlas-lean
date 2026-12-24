/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.DifferenceQuotientL2

/-!
# Axiom Verification for `DifferenceQuotientL2` (AH79B rung 3a)
-/

set_option autoImplicit false

namespace MathlibExtTest.Analysis.Scattering.DifferenceQuotientL2

open MathlibExt.Analysis.Scattering.DifferenceQuotientL2

/-- info: 'MathlibExt.Analysis.Scattering.DifferenceQuotientL2.dq_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dq_apply

/-- info: 'MathlibExt.Analysis.Scattering.DifferenceQuotientL2.dq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dq_add

/-- info: 'MathlibExt.Analysis.Scattering.DifferenceQuotientL2.dq_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dq_smul

/-- info: 'MathlibExt.Analysis.Scattering.DifferenceQuotientL2.dq_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dq_mul

/-- info: 'MathlibExt.Analysis.Scattering.DifferenceQuotientL2.integral_dq_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integral_dq_mul

/-- info: 'MathlibExt.Analysis.Scattering.DifferenceQuotientL2.hasFDerivAt_dq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasFDerivAt_dq

/-- info: 'MathlibExt.Analysis.Scattering.DifferenceQuotientL2.fderiv_dq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fderiv_dq

/-- info: 'MathlibExt.Analysis.Scattering.DifferenceQuotientL2.dq_eq_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dq_eq_integral

/-- info: 'MathlibExt.Analysis.Scattering.DifferenceQuotientL2.sq_intervalIntegral_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sq_intervalIntegral_le

/-- info: 'MathlibExt.Analysis.Scattering.DifferenceQuotientL2.norm_dq_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_dq_sq_le

/-- info: 'MathlibExt.Analysis.Scattering.DifferenceQuotientL2.setLIntegral_comp_add_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms setLIntegral_comp_add_le

/-- info: 'MathlibExt.Analysis.Scattering.DifferenceQuotientL2.lintegral_set_dq_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms lintegral_set_dq_sq_le

/-- info: 'MathlibExt.Analysis.Scattering.DifferenceQuotientL2.lintegral_dq_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms lintegral_dq_sq_le

/-- info: 'MathlibExt.Analysis.Scattering.DifferenceQuotientL2.tendsto_dq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tendsto_dq

/-- info: 'MathlibExt.Analysis.Scattering.DifferenceQuotientL2.lintegral_fderiv_sq_le_of_dq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms lintegral_fderiv_sq_le_of_dq

end MathlibExtTest.Analysis.Scattering.DifferenceQuotientL2
