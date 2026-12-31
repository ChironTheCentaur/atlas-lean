/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

import MathlibExt.Analysis.Scattering.CurvedHerglotzSymmetric2TensorXRayRigidity3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzSymmetric2TensorXRayRigidity3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSymmetric2TensorXRayRigidity3D.exists_minimizing_clairaut_sym2Tensor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_minimizing_clairaut_sym2Tensor

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSymmetric2TensorXRayRigidity3D.sym2Tensor_radial_gauge_plane_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sym2Tensor_radial_gauge_plane_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSymmetric2TensorXRayRigidity3D.curved_herglotz_radial_gauge_xray_injectivity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_herglotz_radial_gauge_xray_injectivity_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSymmetric2TensorXRayRigidity3D.hasFDerivAt_radialTailIntegral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_radialTailIntegral

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSymmetric2TensorXRayRigidity3D.exists_radial_gauge_potential_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_radial_gauge_potential_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSymmetric2TensorXRayRigidity3D.curved_herglotz_sym2Tensor_xray_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_herglotz_sym2Tensor_xray_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSymmetric2TensorXRayRigidity3D.quadIndex_sym2Tensor_xray_rigidity_3D_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadIndex_sym2Tensor_xray_rigidity_3D_example

/-- Concrete 3D re-instantiation check on `B_1 ⊂ ℝ³` for `n(r) = 1 + 10 r²`
(arbitrary-amplitude strongly curved metric, not near flat). -/
example
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hh : IsC2Sym2TensorOnBall h Dh D2h 1)
    (hxray : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ c : AdmissibleRadialCurve 1 x y,
        radialLen (quadIndex 1 10) c.γ c.γ' = radialBdryDist (quadIndex 1 10) 1 x y →
        sym2TensorXRayIntegral (quadIndex 1 10) h c.γ c.γ' = 0) :
    ∃ (n' : ℝ → ℝ)
      (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Dv : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (v₀ : EuclideanSpace ℝ (Fin 3)),
      (∀ r ∈ Ioo 0 1, HasDerivAt (quadIndex 1 10) (n' r) r) ∧
      ContinuousOn v (Metric.closedBall 0 1 \ {0}) ∧
      ContinuousOn Dv (Metric.closedBall 0 1 \ {0}) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 \ {0}, HasFDerivAt v (Dv x) x) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, v x = 0) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 \ {0},
        ∀ u w : EuclideanSpace ℝ (Fin 3),
          h x u w = conformalLieDeriv (quadIndex 1 10) n' v Dv x u w) ∧
      Filter.Tendsto v (𝓝[Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 \ {0}] 0) (𝓝 v₀) :=
  quadIndex_sym2Tensor_xray_rigidity_3D_example one_pos hh hxray

/-- The data hypothesis is boundary data only: zero integrals between ANY two points of the ball
(the form before 2026-12-31) imply it, so the theorem now assumes less. -/
example (n : ℝ → ℝ) (R : ℝ)
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hold : ∀ (x y : EuclideanSpace ℝ (Fin 3)) (c : AdmissibleRadialCurve R x y),
      radialLen n c.γ c.γ' = radialBdryDist n R x y → sym2TensorXRayIntegral n h c.γ c.γ' = 0) :
    ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y → sym2TensorXRayIntegral n h c.γ c.γ' = 0 :=
  fun x _ y _ c => hold x y c
