/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ShellMetricExtension3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ShellMetricExtension3D`

Axiom guards for every theorem of the module.
-/

namespace MathlibExtTest.Analysis.Scattering.ShellMetricExtension3D

open MathlibExt.Analysis.Scattering.ShellMetricExtension3D

/--
info: 'MathlibExt.Analysis.Scattering.ShellMetricExtension3D.blendMetric_symm'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms blendMetric_symm

/--
info: 'MathlibExt.Analysis.Scattering.ShellMetricExtension3D.smoothMetric_blendMetric'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms smoothMetric_blendMetric

/--
info: 'MathlibExt.Analysis.Scattering.ShellMetricExtension3D.exists_smoothMetric_extension'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_smoothMetric_extension

end MathlibExtTest.Analysis.Scattering.ShellMetricExtension3D
