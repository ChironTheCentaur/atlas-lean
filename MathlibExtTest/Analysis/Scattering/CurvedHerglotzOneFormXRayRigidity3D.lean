/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

import MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayRigidity3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayRigidity3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayRigidity3D.exists_minimizing_clairaut_oneForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_minimizing_clairaut_oneForm

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayRigidity3D.exists_minimizing_clairaut_between' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_minimizing_clairaut_between

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayRigidity3D.ibp_sin_psi_mode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ibp_sin_psi_mode

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayRigidity3D.oneForm_mode_radial_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms oneForm_mode_radial_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayRigidity3D.oneForm_mode_integrated_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms oneForm_mode_integrated_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayRigidity3D.oneForm_plane_curl_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms oneForm_plane_curl_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayRigidity3D.oneForm_radial_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms oneForm_radial_symm

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayRigidity3D.poincare_potential_hasFDerivAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms poincare_potential_hasFDerivAt

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayRigidity3D.curved_herglotz_oneForm_xray_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_herglotz_oneForm_xray_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayRigidity3D.quadIndex_oneForm_xray_rigidity_3D_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadIndex_oneForm_xray_rigidity_3D_example

/-- Concrete 3D re-instantiation check on `B_1 ⊂ ℝ³` for `n(r) = 1 + 10 r²`. -/
example {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hA : IsC1VectorFieldOnBall A DA 1)
    (hxray : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ c : AdmissibleRadialCurve 1 x y,
        radialLen (quadIndex 1 10) c.γ c.γ' = radialBdryDist (quadIndex 1 10) 1 x y →
        oneFormXRayIntegral A c.γ c.γ' = 0) :
    (∃ v : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContinuousOn v (Metric.closedBall 0 1) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, v x = 0) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        HasFDerivAt v (innerSL ℝ (A x)) x)) ∧
    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 3), inner ℝ (DA x w₁) w₂ = inner ℝ (DA x w₂) w₁) :=
  quadIndex_oneForm_xray_rigidity_3D_example one_pos hA hxray
