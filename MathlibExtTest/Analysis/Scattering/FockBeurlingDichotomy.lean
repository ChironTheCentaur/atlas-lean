/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.FockBeurlingDichotomy

/-!
# Fock Heat-Flow, Beurling–Ahlfors & FUP Dichotomy: API & Axiom Checks

Verifies the headline theorems of `MathlibExt.Analysis.Scattering.FockBeurlingDichotomy`
and confirms they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.FockBeurlingDichotomy

open MathlibExt.Analysis.Scattering.FockBeurlingDichotomy

/--
info: 'MathlibExt.Analysis.Scattering.FockBeurlingDichotomy.heatFlowR2_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms heatFlowR2_add

/--
info: 'MathlibExt.Analysis.Scattering.FockBeurlingDichotomy.isSelfAdjoint_heatFlowR2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isSelfAdjoint_heatFlowR2

/--
info: 'MathlibExt.Analysis.Scattering.FockBeurlingDichotomy.heatFlowC_quarter_eq_heatTransform_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms heatFlowC_quarter_eq_heatTransform_ae

/--
info: 'MathlibExt.Analysis.Scattering.FockBeurlingDichotomy.norm_heatTransform_L2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_heatTransform_L2_le

/--
info: 'MathlibExt.Analysis.Scattering.FockBeurlingDichotomy.heatFlowR2_comm_beurlingR2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms heatFlowR2_comm_beurlingR2

/--
info: 'MathlibExt.Analysis.Scattering.FockBeurlingDichotomy.heatFlowR2_comm_conjR2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms heatFlowR2_comm_conjR2

/--
info: 'MathlibExt.Analysis.Scattering.FockBeurlingDichotomy.heat_beurling_fractal_uncertainty_principle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms heat_beurling_fractal_uncertainty_principle

/--
info: 'MathlibExt.Analysis.Scattering.FockBeurlingDichotomy.supercritical_heat_beltrami_masked_closedForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms supercritical_heat_beltrami_masked_closedForm

/--
info: 'MathlibExt.Analysis.Scattering.FockBeurlingDichotomy.lp_top_fock_toeplitz_and_heat_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lp_top_fock_toeplitz_and_heat_bounded

/--
info: 'MathlibExt.Analysis.Scattering.FockBeurlingDichotomy.not_memLp_top_counterSymbol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_memLp_top_counterSymbol

/--
info: 'MathlibExt.Analysis.Scattering.FockBeurlingDichotomy.fock_beurling_fup_dichotomy_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fock_beurling_fup_dichotomy_capstone

end MathlibExtTest.Analysis.Scattering.FockBeurlingDichotomy
