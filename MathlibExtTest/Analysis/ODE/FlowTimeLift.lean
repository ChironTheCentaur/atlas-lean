/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.ODE.FlowTimeLift

set_option autoImplicit false

open MathlibExt.Analysis.ODE.FlowTimeLift

/--
info: 'MathlibExt.Analysis.ODE.FlowTimeLift.odeGlobalFlow_timeLift_one' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms odeGlobalFlow_timeLift_one

/--
info: 'MathlibExt.Analysis.ODE.FlowTimeLift.norm_iteratedFDeriv_timeLift_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_iteratedFDeriv_timeLift_le

/--
info: 'MathlibExt.Analysis.ODE.FlowTimeLift.exists_bound_timeWeight' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_bound_timeWeight
