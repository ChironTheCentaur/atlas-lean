/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.ODE.AnalyticSubstitution

set_option autoImplicit false

open MathlibExt.Analysis.ODE.AnalyticSubstitution

/--
info: 'MathlibExt.Analysis.ODE.AnalyticSubstitution.norm_pointwiseMM_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_pointwiseMM_le

/--
info: 'MathlibExt.Analysis.ODE.AnalyticSubstitution.norm_pointwiseCMM_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_pointwiseCMM_le

/--
info: 'MathlibExt.Analysis.ODE.AnalyticSubstitution.radius_le_radius_pointwiseSeries' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms radius_le_radius_pointwiseSeries

/--
info: 'MathlibExt.Analysis.ODE.AnalyticSubstitution.hasFPowerSeriesOnBall_compLeft' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasFPowerSeriesOnBall_compLeft

/--
info: 'MathlibExt.Analysis.ODE.AnalyticSubstitution.analyticAt_compLeft_const' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticAt_compLeft_const
