/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GaugeMap3D

/-!
# Axiom Verification for `GaugeMap3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.GaugeMap3D.exists_gauge_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeMap3D.exists_gauge_map

/-- info: 'MathlibExt.Analysis.Scattering.GaugeMap3D.small_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeMap3D.small_sum

/-- info: 'MathlibExt.Analysis.Scattering.GaugeMap3D.small_comp_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeMap3D.small_comp_param
