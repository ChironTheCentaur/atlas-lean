/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ShellChartAt3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ShellChartAt3D`

Axiom guards (the adapter's facts are `rfl` or one-line consequences of `ShellBridgeData`).
-/

namespace MathlibExtTest.Analysis.Scattering.ShellChartAt3D

/--
info: 'MathlibExt.Analysis.Scattering.ShellChartAt3D.Kof_toChartClass'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellChartAt3D.Kof_toChartClass

/--
info: 'MathlibExt.Analysis.Scattering.ShellChartAt3D.chartAt_η'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellChartAt3D.chartAt_η

/--
info: 'MathlibExt.Analysis.Scattering.ShellChartAt3D.chartAt_region'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellChartAt3D.chartAt_region

/--
info: 'MathlibExt.Analysis.Scattering.ShellChartAt3D.image_collar_subset'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellChartAt3D.image_collar_subset

end MathlibExtTest.Analysis.Scattering.ShellChartAt3D
