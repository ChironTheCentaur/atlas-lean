/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ChordChartPart3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ChordChartPart3D`

* Axiom guards for every theorem of the module.
-/

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.ChordChartPart3D.hasFDerivAt_metric_apply'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordChartPart3D.hasFDerivAt_metric_apply

/--
info: 'MathlibExt.Analysis.Scattering.ChordChartPart3D.speed_const'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordChartPart3D.speed_const

/--
info: 'MathlibExt.Analysis.Scattering.ChordChartPart3D.chart_geodesicOn'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordChartPart3D.chart_geodesicOn

/--
info: 'MathlibExt.Analysis.Scattering.ChordChartPart3D.phase_of_geodesicOn'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordChartPart3D.phase_of_geodesicOn

/--
info: 'MathlibExt.Analysis.Scattering.ChordChartPart3D.chord_eq_chart'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordChartPart3D.chord_eq_chart
