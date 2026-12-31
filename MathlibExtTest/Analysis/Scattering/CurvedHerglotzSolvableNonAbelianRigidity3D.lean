/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.CurvedHerglotzSolvableNonAbelianRigidity3D

set_option autoImplicit false

open MeasureTheory Set
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzJointDopplerXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzNonAbelianConnectionRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzSolvableNonAbelianRigidity3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSolvableNonAbelianRigidity3D.borelParallelTransport_isSol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms borelParallelTransport_isSol

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSolvableNonAbelianRigidity3D.borelParallelTransport_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms borelParallelTransport_unique

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSolvableNonAbelianRigidity3D.borelParallelTransport_det' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms borelParallelTransport_det

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSolvableNonAbelianRigidity3D.borel_gauge_invariance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms borel_gauge_invariance

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSolvableNonAbelianRigidity3D.curved_herglotz_borel_diagonal_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_herglotz_borel_diagonal_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSolvableNonAbelianRigidity3D.curved_herglotz_borel_det_trace_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_herglotz_borel_det_trace_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSolvableNonAbelianRigidity3D.curved_herglotz_nonlinear_borel_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_herglotz_nonlinear_borel_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSolvableNonAbelianRigidity3D.curved_herglotz_nonlinear_central_solvable_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_herglotz_nonlinear_central_solvable_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSolvableNonAbelianRigidity3D.curved_herglotz_outerShell_nonlinear_borel_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_herglotz_outerShell_nonlinear_borel_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSolvableNonAbelianRigidity3D.outerShell_borel_cloaking_converse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms outerShell_borel_cloaking_converse

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSolvableNonAbelianRigidity3D.quadIndex_nonlinear_borel_rigidity_3D_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadIndex_nonlinear_borel_rigidity_3D_example

/-- Concrete smoke-test instantiating full nonlinear positive Borel `B_3^+(ℝ)` rigidity on the
unit ball for the strongly curved 3D index `quadIndex 1 10` (`n(r) = 1 + 10 r²`). -/
example
    (A₁ A₂ : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (DA₁ DA₂ : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (Φ₁ Φ₂ : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (a₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (φ₁ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hA₁ : ∀ i j : Fin 3, IsC1VectorFieldOnBall (A₁ i j) (DA₁ i j) 1)
    (hA₂ : ∀ i j : Fin 3, IsC1VectorFieldOnBall (A₂ i j) (DA₂ i j) 1)
    (hΦ₁ : ∀ i j : Fin 3, ContinuousOn (Φ₁ i j) (Metric.closedBall 0 1))
    (hΦ₂ : ∀ i j : Fin 3, ContinuousOn (Φ₂ i j) (Metric.closedBall 0 1))
    (hu₁ : IsUpperTriangularField A₁ Φ₁ (Metric.closedBall 0 1))
    (hu₂ : IsUpperTriangularField A₂ Φ₂ (Metric.closedBall 0 1))
    (hdiag₁ : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ i : Fin 3,
      A₁ i i x = a₁ x ∧ Φ₁ i i x = φ₁ x)
    (hscat : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ c : AdmissibleRadialCurve 1 x y,
        radialLen (quadIndex 1 10) c.γ c.γ' = radialBdryDist (quadIndex 1 10) 1 x y →
        borelParallelTransport (quadIndex 1 10) A₁ Φ₁ c 1 =
          borelParallelTransport (quadIndex 1 10) A₂ Φ₂ c 1) :
    ∃ (G : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
      (gradG : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (DgradG : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      IsC1BorelGaugeOnBall G gradG DgradG 1 ∧
      (∀ i j : Fin 3, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
        gaugeTransformConn G (fun z => borelInv (G z)) gradG A₁ i j x = A₂ i j x) ∧
      (∀ i j : Fin 3, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
        gaugeTransformHiggs G (fun z => borelInv (G z)) Φ₁ i j x = Φ₂ i j x) :=
  quadIndex_nonlinear_borel_rigidity_3D_example one_pos hA₁ hA₂ hΦ₁ hΦ₂ hu₁ hu₂ hdiag₁ hscat
