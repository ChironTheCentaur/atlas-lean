/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.ODE.FlowDifference

set_option autoImplicit false

open MathlibExt.Analysis.ODE.FlowDifference

/--
info: 'MathlibExt.Analysis.ODE.FlowDifference.gronwallBound_zero_eq_mul' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gronwallBound_zero_eq_mul

/--
info: 'MathlibExt.Analysis.ODE.FlowDifference.gronwallBound_zero_one_nonneg' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gronwallBound_zero_one_nonneg

/--
info: 'MathlibExt.Analysis.ODE.FlowDifference.gronwallBound_zero_one_mono' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gronwallBound_zero_one_mono

/--
info: 'MathlibExt.Analysis.ODE.FlowDifference.norm_odeGlobalFlow_sub_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_odeGlobalFlow_sub_le

/--
info: 'MathlibExt.Analysis.ODE.FlowDifference.norm_odeGlobalFlow_sub_le_mul' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_odeGlobalFlow_sub_le_mul

/--
info: 'MathlibExt.Analysis.ODE.FlowDifference.odeGlobalFlow_congr' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms odeGlobalFlow_congr

/--
info: 'MathlibExt.Analysis.ODE.FlowDifference.norm_fderiv_odeGlobalFlow_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_fderiv_odeGlobalFlow_le

/--
info: 'MathlibExt.Analysis.ODE.FlowDifference.differentiable_odeGlobalFlow' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms differentiable_odeGlobalFlow

/--
info: 'MathlibExt.Analysis.ODE.FlowDifference.fderiv_odeGlobalFlow_add' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_odeGlobalFlow_add

/--
info: 'MathlibExt.Analysis.ODE.FlowDifference.hasDerivAt_fderiv_odeGlobalFlow_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_fderiv_odeGlobalFlow_zero

/--
info: 'MathlibExt.Analysis.ODE.FlowDifference.hasDerivAt_fderiv_odeGlobalFlow' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_fderiv_odeGlobalFlow

/--
info: 'MathlibExt.Analysis.ODE.FlowDifference.norm_fderiv_odeGlobalFlow_sub_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_fderiv_odeGlobalFlow_sub_le

/--
info: 'MathlibExt.Analysis.ODE.FlowDifference.fderiv_odeGlobalFlow_eq_tlift' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_odeGlobalFlow_eq_tlift

/--
info: 'MathlibExt.Analysis.ODE.FlowDifference.lipschitzWith_of_iteratedFDeriv_one_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lipschitzWith_of_iteratedFDeriv_one_le

/--
info: 'MathlibExt.Analysis.ODE.FlowDifference.flowDiffBound_one' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms flowDiffBound_one

/--
info: 'MathlibExt.Analysis.ODE.FlowDifference.flowDiffBound_succ' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms flowDiffBound_succ

/--
info: 'MathlibExt.Analysis.ODE.FlowDifference.flowDiffBound' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms flowDiffBound
