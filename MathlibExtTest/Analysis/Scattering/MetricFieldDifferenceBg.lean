/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricFieldDifferenceBg

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.MetricFieldDifferenceBg

/--
info: 'MathlibExt.Analysis.Scattering.MetricFieldDifferenceBg.norm_iteratedFDeriv_smul_le'' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_iteratedFDeriv_smul_le'

/--
info: 'MathlibExt.Analysis.Scattering.MetricFieldDifferenceBg.contDiff_fieldModelBg' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_fieldModelBg

/--
info: 'MathlibExt.Analysis.Scattering.MetricFieldDifferenceBg.hamCutoffField_eq_fieldModelBg' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hamCutoffField_eq_fieldModelBg

/--
info: 'MathlibExt.Analysis.Scattering.MetricFieldDifferenceBg.exists_coercive' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_coercive

/--
info: 'MathlibExt.Analysis.Scattering.MetricFieldDifferenceBg.exists_fieldDiffBg' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_fieldDiffBg
