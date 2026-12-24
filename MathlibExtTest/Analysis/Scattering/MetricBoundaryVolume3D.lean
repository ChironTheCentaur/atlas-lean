/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricBoundaryVolume3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.volume_eq_of_boundaryDist_eq_of_simple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_eq_of_boundaryDist_eq_of_simple
