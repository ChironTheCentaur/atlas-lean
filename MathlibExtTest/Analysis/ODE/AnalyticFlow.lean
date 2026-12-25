/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.ODE.AnalyticFlow

set_option autoImplicit false

open MathlibExt.Analysis.ODE.AnalyticFlow

/--
info: 'MathlibExt.Analysis.ODE.AnalyticFlow.norm_primLin_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_primLin_le

/--
info: 'MathlibExt.Analysis.ODE.AnalyticFlow.theta_base' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms theta_base

/--
info: 'MathlibExt.Analysis.ODE.AnalyticFlow.analyticAt_theta' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticAt_theta

/--
info: 'MathlibExt.Analysis.ODE.AnalyticFlow.hasFDerivAt_theta' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasFDerivAt_theta

/--
info: 'MathlibExt.Analysis.ODE.AnalyticFlow.analyticAt_of_eq_const_add_smul_prim' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticAt_of_eq_const_add_smul_prim

/--
info: 'MathlibExt.Analysis.ODE.AnalyticFlow.analyticAt_flow' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticAt_flow
