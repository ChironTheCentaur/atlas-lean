/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering

/-- The flat foliation is a witness: `NoReturn` holds for the flat ball, unconditionally. -/
example {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) :
    CurvedPestovFlowSolution3D.NoReturn ConformalGeodesicFlow3D.contDiff_zero_fun hR
      (Metric.ball (0 : Ed 3) ρ) :=
  noReturn_of_convexFoliation ConformalGeodesicFlow3D.contDiff_zero_fun hR
    (contDiff_ballDefining ρ) (convexFoliation_flat hR ρ) (ball_eq_ballDefining hρ)

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D.conformalGeodesicFlow_eq_self_of_cutoffField_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformalGeodesicFlow_eq_self_of_cutoffField_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D.not_isLocalMax_of_convexFoliation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_isLocalMax_of_convexFoliation

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D.no_bump_of_convexFoliation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms no_bump_of_convexFoliation

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D.noReturn_of_convexFoliation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noReturn_of_convexFoliation

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D.oneSidedAtBoundary_of_convexFoliation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms oneSidedAtBoundary_of_convexFoliation

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D.nonTrappingOn_of_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonTrappingOn_of_uniform

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D.exists_transport_solution_of_convexFoliation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_transport_solution_of_convexFoliation

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D.convexFoliation_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms convexFoliation_flat

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D.nonTrappingOn_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonTrappingOn_flat

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D.exists_transport_solution_flat_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_transport_solution_flat_ball

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D.convexFoliation_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms convexFoliation_ball

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D.curvForm_tilt_nonpos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curvForm_tilt_nonpos

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D.convexFoliation_tilt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms convexFoliation_tilt

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D.nonTrappingOn_tilt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonTrappingOn_tilt

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D.exists_transport_solution_tilt_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_transport_solution_tilt_ball

/-- The curved witness is non-flat: for `ε > 0` the conformal factor `ε x₀` is not constant. -/
example {ε : ℝ} (hε : 0 < ε) :
    tilt ε (EuclideanSpace.single 0 1) ≠ tilt ε 0 := by
  simp [tilt, hε.ne']
