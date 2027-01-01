/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

import MathlibExt.Analysis.Scattering.CurvedHerglotzNonAbelianConnectionRigidity3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzSymmetric2TensorXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzLinearizedRandersRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzJointDopplerXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzNonAbelianConnectionRigidity3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzNonAbelianConnectionRigidity3D.nonAbelian_glN_gauge_invariance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonAbelian_glN_gauge_invariance

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzNonAbelianConnectionRigidity3D.nonAbelian_pseudolinearization_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonAbelian_pseudolinearization_identity

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzNonAbelianConnectionRigidity3D.curved_herglotz_linearized_nonAbelian_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_herglotz_linearized_nonAbelian_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzNonAbelianConnectionRigidity3D.curved_herglotz_outerShell_linearized_nonAbelian_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_herglotz_outerShell_linearized_nonAbelian_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzNonAbelianConnectionRigidity3D.curved_herglotz_stationary_nonAbelian_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_herglotz_stationary_nonAbelian_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzNonAbelianConnectionRigidity3D.unipotentParallelTransport_isSol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unipotentParallelTransport_isSol

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzNonAbelianConnectionRigidity3D.unipotentParallelTransport_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unipotentParallelTransport_unique

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzNonAbelianConnectionRigidity3D.curved_herglotz_nonlinear_unipotent_nonAbelian_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_herglotz_nonlinear_unipotent_nonAbelian_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzNonAbelianConnectionRigidity3D.curved_herglotz_outerShell_nonlinear_unipotent_nonAbelian_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_herglotz_outerShell_nonlinear_unipotent_nonAbelian_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzNonAbelianConnectionRigidity3D.outerShell_nonAbelian_cloaking_converse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms outerShell_nonAbelian_cloaking_converse

/-- Concrete strongly curved 3D finite-amplitude nonlinear unipotent `U_N(ℝ)` non-abelian
connection & Higgs rigidity re-instantiation check on `B_1 ⊂ ℝ³` for `n(r) = 1 + 10 r²`
(`quadIndex 1 10`, arbitrary amplitude, arbitrary matrix dimension `N : ℕ`). -/
example {N : ℕ}
    {A₁ A₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA₁ DA₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {Φ₁ Φ₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hA₁ : ∀ i j : Fin N, IsC1VectorFieldOnBall (A₁ i j) (DA₁ i j) 1)
    (hA₂ : ∀ i j : Fin N, IsC1VectorFieldOnBall (A₂ i j) (DA₂ i j) 1)
    (hΦ₁ : ∀ i j : Fin N, ContinuousOn (Φ₁ i j) (Metric.closedBall 0 1))
    (hΦ₂ : ∀ i j : Fin N, ContinuousOn (Φ₂ i j) (Metric.closedBall 0 1))
    (hsu₁ : IsStrictlyUpperTriangularField A₁ Φ₁ (Metric.closedBall 0 1))
    (hsu₂ : IsStrictlyUpperTriangularField A₂ Φ₂ (Metric.closedBall 0 1))
    (hscat : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ c : AdmissibleRadialCurve 1 x y,
        radialLen (quadIndex 1 10) c.γ c.γ' = radialBdryDist (quadIndex 1 10) 1 x y →
        unipotentParallelTransport (quadIndex 1 10) A₁ Φ₁ c 1 =
          unipotentParallelTransport (quadIndex 1 10) A₂ Φ₂ c 1) :
    ∃ (G : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℝ)
      (gradG : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (DgradG : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      IsC1UnipotentGaugeOnBall G gradG DgradG 1 ∧
      (∀ i j : Fin N, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
        gaugeTransformConn G (fun z => unipotentInv (G z)) gradG A₁ i j x = A₂ i j x) ∧
      (∀ i j : Fin N, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
        gaugeTransformHiggs G (fun z => unipotentInv (G z)) Φ₁ i j x = Φ₂ i j x) :=
  quadIndex_nonlinear_unipotent_nonAbelian_rigidity_3D_example one_pos hA₁ hA₂ hΦ₁ hΦ₂
    hsu₁ hsu₂ hscat
