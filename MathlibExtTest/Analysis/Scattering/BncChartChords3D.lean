/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BncChartChords3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.BncDistanceTransport3D

/--
info: 'MathlibExt.Analysis.Scattering.BncDistanceTransport3D.dNor_eq_of_agree' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dNor_eq_of_agree

/--
info: 'MathlibExt.Analysis.Scattering.BncDistanceTransport3D.chartChordsMinimize_of_strictlyConvex' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chartChordsMinimize_of_strictlyConvex

/--
info: 'MathlibExt.Analysis.Scattering.BncDistanceTransport3D.pb_eq_near_of_analytic_of_riemDist_eq'' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pb_eq_near_of_analytic_of_riemDist_eq'
