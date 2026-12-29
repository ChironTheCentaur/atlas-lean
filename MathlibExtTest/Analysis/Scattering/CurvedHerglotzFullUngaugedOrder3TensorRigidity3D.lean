/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.CurvedHerglotzFullUngaugedOrder3TensorRigidity3D

set_option autoImplicit false

open MeasureTheory Set
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOrder34TensorXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzFullUngaugedOrder3TensorRigidity3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzFullUngaugedOrder3TensorRigidity3D.conformalSymCovDeriv3_isSym' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformalSymCovDeriv3_isSym

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzFullUngaugedOrder3TensorRigidity3D.conformalSymCovDeriv3_diag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformalSymCovDeriv3_diag

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzFullUngaugedOrder3TensorRigidity3D.order3RadialGaugePot_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms order3RadialGaugePot_spec

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzFullUngaugedOrder3TensorRigidity3D.conformalSymCovDeriv3_clairaut_xray_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformalSymCovDeriv3_clairaut_xray_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzFullUngaugedOrder3TensorRigidity3D.curved_herglotz_outerShell_full_ungauged_order3_tensor_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_herglotz_outerShell_full_ungauged_order3_tensor_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzFullUngaugedOrder3TensorRigidity3D.curved_herglotz_full_ungauged_order3_tensor_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_herglotz_full_ungauged_order3_tensor_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzFullUngaugedOrder3TensorRigidity3D.outerShell_order3_cloaking_converse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms outerShell_order3_cloaking_converse

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzFullUngaugedOrder3TensorRigidity3D.quadIndex_full_ungauged_order3_tensor_rigidity_3D_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadIndex_full_ungauged_order3_tensor_rigidity_3D_example

/-- Concrete smoke-test instantiating the strongly curved 3D full ungauged order-3 solenoidal
injectivity theorem on the unit ball for `quadIndex 1 10` (`n(r) = 1 + 10 r²`). -/
example
    (T : EuclideanSpace ℝ (Fin 3) →
      ContinuousMultilinearMap ℝ (fun _ : Fin 3 => EuclideanSpace ℝ (Fin 3)) ℝ)
    (hT_cd : ContDiffOn ℝ 3 T {x : EuclideanSpace ℝ (Fin 3) | x ≠ 0})
    (hT_sym : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 \ {0},
      IsSymMultilinear 3 (T x))
    (hxray : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ c : AdmissibleRadialCurve 1 x y,
        radialLen (quadIndex 1 10) c.γ c.γ' = radialBdryDist (quadIndex 1 10) 1 x y →
        symTensorXRayIntegral 3 (quadIndex 1 10) T c.γ c.γ' = 0) :
    ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 \ {0},
      T x = conformalSymCovDeriv3 (quadIndex 1 10) (derivWithin (quadIndex 1 10) (Icc 0 1))
        (order3RadialGaugePot (quadIndex 1 10)
          (derivWithin (rho (quadIndex 1 10)) (Icc 0 1)) 1 T)
        (order3RadialGaugePotDeriv (quadIndex 1 10)
          (derivWithin (rho (quadIndex 1 10)) (Icc 0 1)) 1 T) x :=
  (quadIndex_full_ungauged_order3_tensor_rigidity_3D_example one_pos hT_cd hT_sym hxray).2.2.2.2.2
