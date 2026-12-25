/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LensStabilityGauge3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.SemigeodesicGauge3D

/--
info: 'MathlibExt.Analysis.Scattering.SemigeodesicGauge3D.norm_metricFlow_sub_le_of_join' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_metricFlow_sub_le_of_join

/--
info: 'MathlibExt.Analysis.Scattering.SemigeodesicGauge3D.norm_gaugeMap_sub_le_of_chord' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_gaugeMap_sub_le_of_chord
