/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.VerticalLensFromDistance3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.SemigeodesicGauge3D

/--
info: 'MathlibExt.Analysis.Scattering.SemigeodesicGauge3D.metricExitPoint_eq_of_boundaryDist_eq_tangential' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms metricExitPoint_eq_of_boundaryDist_eq_tangential

/--
info: 'MathlibExt.Analysis.Scattering.SemigeodesicGauge3D.verticalLensAgree_of_boundaryDist_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms verticalLensAgree_of_boundaryDist_eq

/--
info: 'MathlibExt.Analysis.Scattering.SemigeodesicGauge3D.gaugeMap_eq_self_of_boundaryDist_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gaugeMap_eq_self_of_boundaryDist_eq
