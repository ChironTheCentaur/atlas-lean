/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricFieldDifference

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.MetricFieldDifference

/--
info: 'MathlibExt.Analysis.Scattering.MetricFieldDifference.exists_fieldDiff' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_fieldDiff

/--
info: 'MathlibExt.Analysis.Scattering.MetricFieldDifference.exists_inverseDiff' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_inverseDiff

/--
info: 'MathlibExt.Analysis.Scattering.MetricFieldDifference.hamCutoffField_eq_fieldModel' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hamCutoffField_eq_fieldModel
