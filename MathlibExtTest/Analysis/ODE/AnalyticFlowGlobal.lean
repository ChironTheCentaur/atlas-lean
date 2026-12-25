/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.ODE.AnalyticFlowGlobal

set_option autoImplicit false

open MathlibExt.Analysis.ODE.AnalyticFlowGlobal

/--
info: 'MathlibExt.Analysis.ODE.AnalyticFlowGlobal.smul_mem_uIcc' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms smul_mem_uIcc

/--
info: 'MathlibExt.Analysis.ODE.AnalyticFlowGlobal.analyticAt_flow_of_trajectory' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticAt_flow_of_trajectory
