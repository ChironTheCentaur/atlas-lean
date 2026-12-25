/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GaugeWithDefect3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.GaugeWithDefect3D

/--
info: 'MathlibExt.Analysis.Scattering.GaugeWithDefect3D.gL_eq_metric0' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gL_eq_metric0

/--
info: 'MathlibExt.Analysis.Scattering.GaugeWithDefect3D.metric0_comp_G₀' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms metric0_comp_G₀

/--
info: 'MathlibExt.Analysis.Scattering.GaugeWithDefect3D.gaugedTensorH_eq_pullTensor' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gaugedTensorH_eq_pullTensor

/--
info: 'MathlibExt.Analysis.Scattering.GaugeWithDefect3D.gaugedTensorH_eq_gaugeTensor' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gaugedTensorH_eq_gaugeTensor

/--
info: 'MathlibExt.Analysis.Scattering.GaugeWithDefect3D.exp_two_hypMu_ge' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exp_two_hypMu_ge

/--
info: 'MathlibExt.Analysis.Scattering.GaugeWithDefect3D.annulus_jet_bounds' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms annulus_jet_bounds

/--
info: 'MathlibExt.Analysis.Scattering.GaugeWithDefect3D.gauge_confined_defect' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gauge_confined_defect

/--
info: 'MathlibExt.Analysis.Scattering.GaugeWithDefect3D.gaugeWithDefectHyp_of_distanceDefect' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gaugeWithDefectHyp_of_distanceDefect

/--
info: 'MathlibExt.Analysis.Scattering.GaugeWithDefect3D.gaugeWithDefectHyp_hyp' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gaugeWithDefectHyp_hyp

/--
info: 'MathlibExt.Analysis.Scattering.GaugeWithDefect3D.local_boundary_stability_hyperbolic_ball_final' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms local_boundary_stability_hyperbolic_ball_final
