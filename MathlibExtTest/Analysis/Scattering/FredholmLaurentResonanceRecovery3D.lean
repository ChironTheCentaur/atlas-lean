/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FredholmLaurentResonanceRecovery3D

/-!
# Tests and axiom guards for `FredholmLaurentResonanceRecovery3D` (AH13)
-/

@[expose] public section

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.FredholmLaurentResonanceRecovery3D

/--
info: 'MathlibExt.Analysis.Scattering.FredholmLaurentResonanceRecovery3D.pushThrough_inverse_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pushThrough_inverse_eq

/--
info: 'MathlibExt.Analysis.Scattering.FredholmLaurentResonanceRecovery3D.comp_adjCLM_eq_det' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms comp_adjCLM_eq_det

/--
info: 'MathlibExt.Analysis.Scattering.FredholmLaurentResonanceRecovery3D.adjCLM_comp_eq_det' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms adjCLM_comp_eq_det

/--
info: 'MathlibExt.Analysis.Scattering.FredholmLaurentResonanceRecovery3D.det_smul_inverse_eq_adjCLM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_smul_inverse_eq_adjCLM

/--
info: 'MathlibExt.Analysis.Scattering.FredholmLaurentResonanceRecovery3D.differentiable_adjCLM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_adjCLM

/--
info: 'MathlibExt.Analysis.Scattering.FredholmLaurentResonanceRecovery3D.analytic_fredholm_meromorphic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms analytic_fredholm_meromorphic

/--
info: 'MathlibExt.Analysis.Scattering.FredholmLaurentResonanceRecovery3D.exists_holomorphic_regularized_lsResolvent_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_holomorphic_regularized_lsResolvent_3D

/--
info: 'MathlibExt.Analysis.Scattering.FredholmLaurentResonanceRecovery3D.meromorphicAt_lsResolvent_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms meromorphicAt_lsResolvent_3D

/--
info: 'MathlibExt.Analysis.Scattering.FredholmLaurentResonanceRecovery3D.exists_holomorphic_regularized_complexFarField_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_holomorphic_regularized_complexFarField_3D

/--
info: 'MathlibExt.Analysis.Scattering.FredholmLaurentResonanceRecovery3D.meromorphicAt_complexFarField_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms meromorphicAt_complexFarField_3D

/--
info: 'MathlibExt.Analysis.Scattering.FredholmLaurentResonanceRecovery3D.exists_laurent_resolvent_bound_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_laurent_resolvent_bound_3D

/--
info: 'MathlibExt.Analysis.Scattering.FredholmLaurentResonanceRecovery3D.exists_cauchy_regularized_farField_recovery_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_cauchy_regularized_farField_recovery_3D

/--
info: 'MathlibExt.Analysis.Scattering.FredholmLaurentResonanceRecovery3D.norm_cauchy_regularized_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cauchy_regularized_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.FredholmLaurentResonanceRecovery3D.real_resonance_detuned_recovery_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms real_resonance_detuned_recovery_3D

/--
info: 'MathlibExt.Analysis.Scattering.FredholmLaurentResonanceRecovery3D.fredholm_laurent_resonance_recovery_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fredholm_laurent_resonance_recovery_3D_capstone
