/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalMukhometov3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.ConformalMukhometov3D

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.santalo_le_of_pointwise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms santalo_le_of_pointwise

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.eqOn_closure_of_cross_ineqs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eqOn_closure_of_cross_ineqs

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.riemSpeed_expConformalMetric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms riemSpeed_expConformalMetric

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.riemDist_le_riemCurveLen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms riemDist_le_riemCurveLen

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.riemCurveLen_geodesicChord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms riemCurveLen_geodesicChord

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.chord_le_of_equal_distances' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chord_le_of_equal_distances

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.volume_le_cross' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_le_cross

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.mukhometov_conformal_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mukhometov_conformal_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.mukhometov_conformal_flat_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mukhometov_conformal_flat_3D

/-- The equality step on a concrete set: equal constants pass, and the conclusion is `a = b`. -/
example : Set.EqOn (fun _ : MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.Ed 3 =>
    (2 : ℝ)) (fun _ => 2)
    (closure (MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.openCube 3 1)) :=
  eqOn_closure_of_cross_ineqs
    (MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.isOpen_openCube 1)
    (isCompact_closure_openCube 3 1) continuous_const continuous_const
    (fun _ => by norm_num) (fun _ => by norm_num) (le_of_eq (by norm_num))
    (le_of_eq (by norm_num))
