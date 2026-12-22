/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.PDE.FractionalCalderonExplicitStability

/-!
# Tests and axiom guards for `FractionalCalderonExplicitStability` (AH49)

Checks that every public theorem of `FractionalCalderonExplicitStability` depends only on
the standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

set_option autoImplicit false

open MathlibExt.Analysis.PDE.FractionalCalderonExplicitStability

/-- info: 'MathlibExt.Analysis.PDE.FractionalCalderonExplicitStability.AdmPot.adj_M' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms AdmPot.adj_M

/-- info: 'MathlibExt.Analysis.PDE.FractionalCalderonExplicitStability.poissonConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms poissonConst_nonneg

/-- info: 'MathlibExt.Analysis.PDE.FractionalCalderonExplicitStability.sol_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sol_norm_le

/-- info: 'MathlibExt.Analysis.PDE.FractionalCalderonExplicitStability.rst_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rst_norm_le

/-- info: 'MathlibExt.Analysis.PDE.FractionalCalderonExplicitStability.dn_sub_eq_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dn_sub_eq_inner

/-- info: 'MathlibExt.Analysis.PDE.FractionalCalderonExplicitStability.mulOp_sub_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mulOp_sub_eq

/-- info: 'MathlibExt.Analysis.PDE.FractionalCalderonExplicitStability.dn_lipschitz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dn_lipschitz

/-- info: 'MathlibExt.Analysis.PDE.FractionalCalderonExplicitStability.norm_fracLaplacianExt_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_fracLaplacianExt_le

/-- info: 'MathlibExt.Analysis.PDE.FractionalCalderonExplicitStability.log_stability_choice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms log_stability_choice

/-- info: 'MathlibExt.Analysis.PDE.FractionalCalderonExplicitStability.explicit_log_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms explicit_log_stability

/-- info: 'MathlibExt.Analysis.PDE.FractionalCalderonExplicitStability.mandache_pigeonhole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mandache_pigeonhole

/-- info: 'MathlibExt.Analysis.PDE.FractionalCalderonExplicitStability.mandache_modulus_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mandache_modulus_lower_bound

/-- info: 'MathlibExt.Analysis.PDE.FractionalCalderonExplicitStability.fractional_calderon_explicit_stability_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fractional_calderon_explicit_stability_capstone
