/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.VerticalLensBall3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.SemigeodesicGauge3D

/--
info: 'MathlibExt.Analysis.Scattering.SemigeodesicGauge3D.norm_linePoint_sq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_linePoint_sq

/--
info: 'MathlibExt.Analysis.Scattering.SemigeodesicGauge3D.verticalLensAgree_ball' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms verticalLensAgree_ball

/--
info: 'MathlibExt.Analysis.Scattering.SemigeodesicGauge3D.gaugeMap_eq_self_ball' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gaugeMap_eq_self_ball

/--
info: 'MathlibExt.Analysis.Scattering.SemigeodesicGauge3D.isMetricSimpleOn_hyp_ball' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isMetricSimpleOn_hyp_ball

/--
info: 'MathlibExt.Analysis.Scattering.SemigeodesicGauge3D.isMetricBallConvex_hyp_of_eqOn' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isMetricBallConvex_hyp_of_eqOn

/--
info: 'MathlibExt.Analysis.Scattering.SemigeodesicGauge3D.gaugeMap_eq_self_hyp_ball' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gaugeMap_eq_self_hyp_ball
