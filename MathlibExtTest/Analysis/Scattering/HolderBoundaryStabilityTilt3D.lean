/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HolderBoundaryStabilityTilt3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.HolderBoundaryStabilityTilt3D

/--
info: 'MathlibExt.Analysis.Scattering.HolderBoundaryStabilityTilt3D.exists_holder_of_gauge_defect_tilt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_holder_of_gauge_defect_tilt

/--
info: 'MathlibExt.Analysis.Scattering.HolderBoundaryStabilityTilt3D.sub_expConformalMetric_eq_tilt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sub_expConformalMetric_eq_tilt

/--
info: 'MathlibExt.Analysis.Scattering.HolderBoundaryStabilityTilt3D.local_boundary_stability_tilt_ball_of_gauge' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms local_boundary_stability_tilt_ball_of_gauge

/--
info: 'MathlibExt.Analysis.Scattering.HolderBoundaryStabilityTilt3D.local_boundary_stability_tilt_ball_final' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms local_boundary_stability_tilt_ball_final
