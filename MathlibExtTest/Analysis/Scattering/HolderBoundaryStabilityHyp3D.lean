/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HolderBoundaryStabilityHyp3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.HolderBoundaryStabilityHyp3D

/--
info: 'MathlibExt.Analysis.Scattering.HolderBoundaryStabilityHyp3D.local_boundary_stability_hyperbolic_ball_of_gauge' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms local_boundary_stability_hyperbolic_ball_of_gauge

/--
info: 'MathlibExt.Analysis.Scattering.HolderBoundaryStabilityHyp3D.sub_expConformalMetric_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sub_expConformalMetric_eq
