/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

import MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D

set_option autoImplicit false

open Set Real InnerProductGeometry
  MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D

/-! Test twin of `HerglotzRadialBoundaryRigidity3D`: statement re-checks in `ℝ³`, concrete
arbitrary-amplitude non-near-flat witness instantiation, and exact axiom checks. -/

example {n₁ n₂ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (h₁ : IsSimpleHerglotzRadial n₁ R) (h₂ : IsSimpleHerglotzRadial n₂ R)
    (hdist : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      radialBdryDist n₁ R x y = radialBdryDist n₂ R x y) :
    EqOn n₁ n₂ (Icc 0 R) :=
  radial_boundary_rigidity_3D hR h₁ h₂ hdist

example {n : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (h : IsSimpleHerglotzRadial n R)
    (hdist : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      radialBdryDist n R x y = radialBdryDist (quadIndex 1 10) R x y) :
    ∀ r ∈ Icc 0 R, n r = 1 + 10 * r ^ 2 :=
  quadIndex_boundary_rigidity_3D_example hR h hdist

example : IsSimpleHerglotzRadial (quadIndex 1 100) 2 :=
  quadIndex_isSimpleHerglotzRadial two_pos one_pos (by norm_num)

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D.radialLen_ge_of_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radialLen_ge_of_origin

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D.delayTime_add_mul_ge_rayTime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms delayTime_add_mul_ge_rayTime

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D.exists_clairaut_curve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_clairaut_curve

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D.radialBdryDist_eq_rayTime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radialBdryDist_eq_rayTime

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D.radialBdryDist_antipodal_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radialBdryDist_antipodal_eq

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D.hasDerivAt_travelTime_of_benndorf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_travelTime_of_benndorf

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D.radial_boundary_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radial_boundary_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D.isSimpleHerglotzRadial_of_ratio_antitone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isSimpleHerglotzRadial_of_ratio_antitone

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D.quadIndex_isSimpleHerglotzRadial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadIndex_isSimpleHerglotzRadial

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D.quadIndex_boundary_rigidity_3D_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadIndex_boundary_rigidity_3D_example
