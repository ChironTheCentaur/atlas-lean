/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

import MathlibExt.Analysis.Scattering.CurvedHerglotzLinearizedRandersRigidity3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzSymmetric2TensorXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzLinearizedRandersRigidity3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzLinearizedRandersRigidity3D.sym2TensorXRayIntegral_reverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sym2TensorXRayIntegral_reverse

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzLinearizedRandersRigidity3D.oneFormXRayIntegral_reverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms oneFormXRayIntegral_reverse

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzLinearizedRandersRigidity3D.hasDerivAt_randersLen_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_randersLen_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzLinearizedRandersRigidity3D.randers_gauge_kernel_zero_on_clairaut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms randers_gauge_kernel_zero_on_clairaut

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzLinearizedRandersRigidity3D.curved_herglotz_linearized_randers_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_herglotz_linearized_randers_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzLinearizedRandersRigidity3D.curved_herglotz_nonlinear_randers_stationary_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_herglotz_nonlinear_randers_stationary_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzLinearizedRandersRigidity3D.quadIndex_linearized_randers_rigidity_3D_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadIndex_linearized_randers_rigidity_3D_example

/-- Concrete 3D strongly curved Randers–Finsler re-instantiation check on `B_1 ⊂ ℝ³`
for `n(r) = 1 + 10 r²` (`quadIndex 1 10`, arbitrary amplitude). -/
example
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hh : IsC2Sym2TensorOnBall h Dh D2h 1) (hA : IsC1VectorFieldOnBall A DA 1)
    (hstat : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ c : AdmissibleRadialCurve 1 x y,
        radialLen (quadIndex 1 10) c.γ c.γ' = radialBdryDist (quadIndex 1 10) 1 x y →
        HasDerivAt (fun ε : ℝ => randersLen (quadIndex 1 10) h A ε c.γ c.γ') 0 0) :
    (∃ (n' : ℝ → ℝ)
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
      Filter.Tendsto v (𝓝[Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 \ {0}] 0) (𝓝 v₀)) ∧
    ((∃ φ : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContinuousOn φ (Metric.closedBall 0 1) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, φ x = 0) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        HasFDerivAt φ (innerSL ℝ (A x)) x)) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 3), inner ℝ (DA x w₁) w₂ = inner ℝ (DA x w₂) w₁)) :=
  quadIndex_linearized_randers_rigidity_3D_example one_pos hh hA hstat
