/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SemigeodesicGauge3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.SemigeodesicGauge3D

/--
info: 'MathlibExt.Analysis.Scattering.SemigeodesicGauge3D.contDiff_gaugeMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_gaugeMap

/--
info: 'MathlibExt.Analysis.Scattering.SemigeodesicGauge3D.gaugeMap_pullback_e0' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gaugeMap_pullback_e0

/--
info: 'MathlibExt.Analysis.Scattering.SemigeodesicGauge3D.gaugeTensor_zero_left' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gaugeTensor_zero_left

/--
info: 'MathlibExt.Analysis.Scattering.SemigeodesicGauge3D.metricFlow_lineDatum' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms metricFlow_lineDatum

/--
info: 'MathlibExt.Analysis.Scattering.SemigeodesicGauge3D.gaugeMap_eq_self_of_segment' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gaugeMap_eq_self_of_segment

/--
info: 'MathlibExt.Analysis.Scattering.SemigeodesicGauge3D.gaugeMap_eq_self_of_lens' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gaugeMap_eq_self_of_lens

/--
info: 'MathlibExt.Analysis.Scattering.SemigeodesicGauge3D.gaugeMap_eq_self' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gaugeMap_eq_self
