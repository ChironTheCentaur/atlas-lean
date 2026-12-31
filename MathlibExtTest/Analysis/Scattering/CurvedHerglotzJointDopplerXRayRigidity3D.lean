/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

import MathlibExt.Analysis.Scattering.CurvedHerglotzJointDopplerXRayRigidity3D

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

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzJointDopplerXRayRigidity3D.hasDerivAt_movingMediumLen_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_movingMediumLen_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzJointDopplerXRayRigidity3D.doppler_gauge_kernel_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms doppler_gauge_kernel_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzJointDopplerXRayRigidity3D.outerShell_doppler_gauge_kernel_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms outerShell_doppler_gauge_kernel_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzJointDopplerXRayRigidity3D.curved_herglotz_joint_doppler_xray_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_herglotz_joint_doppler_xray_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzJointDopplerXRayRigidity3D.curved_herglotz_nonlinear_movingMedium_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_herglotz_nonlinear_movingMedium_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzJointDopplerXRayRigidity3D.curved_herglotz_joint_doppler_difference_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_herglotz_joint_doppler_difference_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzJointDopplerXRayRigidity3D.curved_herglotz_outerShell_joint_doppler_xray_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_herglotz_outerShell_joint_doppler_xray_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzJointDopplerXRayRigidity3D.curved_herglotz_outerShell_nonlinear_movingMedium_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_herglotz_outerShell_nonlinear_movingMedium_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzJointDopplerXRayRigidity3D.outerShell_movingMedium_cloaking_converse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms outerShell_movingMedium_cloaking_converse

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzJointDopplerXRayRigidity3D.quadIndex_outerShell_nonlinear_movingMedium_rigidity_3D_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadIndex_outerShell_nonlinear_movingMedium_rigidity_3D_example

/-- Concrete 3D outer-shell strongly curved moving-medium Doppler re-instantiation check on
`{1/2 ≤ ‖x‖ ≤ 1} ⊂ ℝ³` for `n(r) = 1 + 10 r²` (`quadIndex 1 10`, arbitrary amplitude). -/
example
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hf : ContinuousOn f (Metric.closedBall 0 1 \ Metric.ball 0 (1 / 2)))
    (hA : IsC1VectorFieldOnBall A DA 1)
    (hstat : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ c : AdmissibleRadialCurve 1 x y,
        radialLen (quadIndex 1 10) c.γ c.γ' = radialBdryDist (quadIndex 1 10) 1 x y →
        (∀ t ∈ Icc (0 : ℝ) 1, (1 / 2 : ℝ) < ‖c.γ t‖) →
        HasDerivAt (fun ε : ℝ => movingMediumLen (quadIndex 1 10) f A ε c.γ c.γ') 0 0) :
    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 \ Metric.ball 0 (1 / 2), f x = 0) ∧
      ((∃ φ : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContinuousOn φ (Metric.closedBall 0 1 \ Metric.ball 0 (1 / 2)) ∧
        (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, φ x = 0) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 \ Metric.closedBall 0 (1 / 2),
          HasFDerivAt φ (innerSL ℝ (A x)) x)) ∧
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 \ Metric.ball 0 (1 / 2),
          ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 3), inner ℝ (DA x w₁) w₂ = inner ℝ (DA x w₂) w₁)) :=
  quadIndex_outerShell_nonlinear_movingMedium_rigidity_3D_example one_pos (by norm_num)
    (by norm_num) hf hA hstat
