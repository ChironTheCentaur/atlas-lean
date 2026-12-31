/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

import MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellXRayRigidity3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzSymmetric2TensorXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzLinearizedRandersRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellXRayRigidity3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellXRayRigidity3D.exists_minimizing_clairaut_outerShell_curve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_minimizing_clairaut_outerShell_curve

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellXRayRigidity3D.curved_herglotz_outerShell_xray_injectivity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_herglotz_outerShell_xray_injectivity_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellXRayRigidity3D.outerShellPotential_hasFDerivAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms outerShellPotential_hasFDerivAt

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellXRayRigidity3D.curved_herglotz_outerShell_oneForm_xray_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_herglotz_outerShell_oneForm_xray_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellXRayRigidity3D.curved_herglotz_outerShell_sym2Tensor_xray_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_herglotz_outerShell_sym2Tensor_xray_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellXRayRigidity3D.curved_herglotz_outerShell_nonlinear_randers_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_herglotz_outerShell_nonlinear_randers_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellXRayRigidity3D.outerShell_interior_cloaking_converse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms outerShell_interior_cloaking_converse

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellXRayRigidity3D.quadIndex_outerShell_nonlinear_randers_rigidity_3D_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadIndex_outerShell_nonlinear_randers_rigidity_3D_example

/-- Concrete 3D outer-shell strongly curved Randers–Finsler re-instantiation check on
`{1/2 ≤ ‖x‖ ≤ 1} ⊂ ℝ³` for `n(r) = 1 + 10 r²` (`quadIndex 1 10`, arbitrary amplitude). -/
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
        (∀ t ∈ Icc (0 : ℝ) 1, (1 / 2 : ℝ) < ‖c.γ t‖) →
        HasDerivAt (fun ε : ℝ => randersLen (quadIndex 1 10) h A ε c.γ c.γ') 0 0) :
    (∃ (n' : ℝ → ℝ)
      (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Dv : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      (∀ r ∈ Ioo 0 1, HasDerivAt (quadIndex 1 10) (n' r) r) ∧
      ContinuousOn v (Metric.closedBall 0 1 \ Metric.ball 0 (1 / 2)) ∧
      ContinuousOn Dv (Metric.closedBall 0 1 \ Metric.ball 0 (1 / 2)) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 \ Metric.closedBall 0 (1 / 2),
        HasFDerivAt v (Dv x) x) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, v x = 0) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 \ Metric.ball 0 (1 / 2),
        ∀ u w : EuclideanSpace ℝ (Fin 3),
          h x u w = conformalLieDeriv (quadIndex 1 10) n' v Dv x u w)) ∧
    ((∃ φ : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContinuousOn φ (Metric.closedBall 0 1 \ Metric.ball 0 (1 / 2)) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, φ x = 0) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 \ Metric.closedBall 0 (1 / 2),
        HasFDerivAt φ (innerSL ℝ (A x)) x)) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 \ Metric.ball 0 (1 / 2),
        ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 3), inner ℝ (DA x w₁) w₂ = inner ℝ (DA x w₂) w₁)) :=
  quadIndex_outerShell_nonlinear_randers_rigidity_3D_example one_pos (by norm_num) (by norm_num)
    hh hA hstat
