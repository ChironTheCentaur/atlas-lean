/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LensStabilityChord3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.norm_metricFlow_sub_le_of_boundaryDist_close' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_metricFlow_sub_le_of_boundaryDist_close
