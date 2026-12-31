/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

import MathlibExt.Analysis.Scattering.CurvedHerglotzOrder34TensorXRayRigidity3D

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
  MathlibExt.Analysis.Scattering.CurvedHerglotzOrder34TensorXRayRigidity3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOrder34TensorXRayRigidity3D.symMultilinear_eq_zero_of_diag_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms symMultilinear_eq_zero_of_diag_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOrder34TensorXRayRigidity3D.symMTensor_eq_zero_of_radial_gauge_and_tan_diag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms symMTensor_eq_zero_of_radial_gauge_and_tan_diag

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOrder34TensorXRayRigidity3D.exists_minimizing_clairaut_symMTensor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_minimizing_clairaut_symMTensor

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOrder34TensorXRayRigidity3D.curved_herglotz_outerShell_symMTensor_radial_gauge_xray_injectivity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_herglotz_outerShell_symMTensor_radial_gauge_xray_injectivity_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOrder34TensorXRayRigidity3D.curved_herglotz_symMTensor_radial_gauge_xray_injectivity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_herglotz_symMTensor_radial_gauge_xray_injectivity_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOrder34TensorXRayRigidity3D.hasDerivAt_quarticFinslerLen_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_quarticFinslerLen_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOrder34TensorXRayRigidity3D.curved_herglotz_outerShell_nonlinear_quarticFinsler_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_herglotz_outerShell_nonlinear_quarticFinsler_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOrder34TensorXRayRigidity3D.curved_herglotz_nonlinear_quarticFinsler_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_herglotz_nonlinear_quarticFinsler_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOrder34TensorXRayRigidity3D.outerShell_quarticFinsler_cloaking_converse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms outerShell_quarticFinsler_cloaking_converse

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOrder34TensorXRayRigidity3D.quadIndex_outerShell_nonlinear_quarticFinsler_rigidity_3D_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadIndex_outerShell_nonlinear_quarticFinsler_rigidity_3D_example

/-- Concrete 3D outer-shell strongly curved quartic-Finsler (`qP`-Hooke + cubic drift) witness on
`{1/2 ≤ ‖x‖ ≤ 1} ⊂ ℝ³` for `n(r) = 1 + 10 r²` (`quadIndex 1 10`, arbitrary amplitude). -/
example
    {C : EuclideanSpace ℝ (Fin 3) →
      ContinuousMultilinearMap ℝ (fun _ : Fin 4 => EuclideanSpace ℝ (Fin 3)) ℝ}
    {T : EuclideanSpace ℝ (Fin 3) →
      ContinuousMultilinearMap ℝ (fun _ : Fin 3 => EuclideanSpace ℝ (Fin 3)) ℝ}
    (hC_cont : ContinuousOn C (Metric.closedBall 0 1 \ Metric.ball 0 (1 / 2)))
    (hT_cont : ContinuousOn T (Metric.closedBall 0 1 \ Metric.ball 0 (1 / 2)))
    (hC_sym : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 \ Metric.ball 0 (1 / 2),
      IsSymMultilinear 4 (C x))
    (hT_sym : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 \ Metric.ball 0 (1 / 2),
      IsSymMultilinear 3 (T x))
    (hC_rad : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 \ Metric.ball 0 (1 / 2),
      IsRadialGaugeMultilinear 4 x (C x))
    (hT_rad : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 \ Metric.ball 0 (1 / 2),
      IsRadialGaugeMultilinear 3 x (T x))
    (hstat : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ c : AdmissibleRadialCurve 1 x y,
        radialLen (quadIndex 1 10) c.γ c.γ' = radialBdryDist (quadIndex 1 10) 1 x y →
        (∀ t ∈ Icc (0 : ℝ) 1, (1 / 2 : ℝ) < ‖c.γ t‖) →
        HasDerivAt (fun ε : ℝ => quarticFinslerLen (quadIndex 1 10) C T ε c.γ c.γ') 0 0) :
    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 \ Metric.ball 0 (1 / 2), C x = 0) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 \ Metric.ball 0 (1 / 2), T x = 0) :=
  quadIndex_outerShell_nonlinear_quarticFinsler_rigidity_3D_example one_pos (by norm_num)
    (by norm_num) hC_cont hT_cont hC_sym hT_sym hC_rad hT_rad hstat
