/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

import MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D

open Set
open MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
open MathlibExt.Analysis.Scattering.CurvedHerglotzSymmetric2TensorXRayRigidity3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D

namespace MathlibExtTest.Analysis.Scattering.NonRadialMetricGeodesicVariation3D

set_option autoImplicit false

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D.riemBdryDist_diffeo_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms riemBdryDist_diffeo_invariant

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D.riemBdryDist_add_le_concavity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms riemBdryDist_add_le_concavity

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D.riemLen_add_ge_radialLen_add_half_xray_sub_quad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms riemLen_add_ge_radialLen_add_half_xray_sub_quad

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D.curved_herglotz_sym2Tensor_bdry_xray_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms curved_herglotz_sym2Tensor_bdry_xray_rigidity_3D

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D.nonradial_nonlinear_deformation_boundary_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonradial_nonlinear_deformation_boundary_rigidity_3D

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D.quadIndex_nonradial_deformation_rigidity_3D_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms quadIndex_nonradial_deformation_rigidity_3D_example

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D.IsNonRadialGeodesic.speed_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms IsNonRadialGeodesic.speed_const

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D.nonradial_geodesic_first_variation_energy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonradial_geodesic_first_variation_energy

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D.christoffel_sub_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms christoffel_sub_norm_le

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D.nonradial_geodesic_gronwall_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonradial_geodesic_gronwall_stability

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D.stefanov_uhlmann_pseudolinearization_bound_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms stefanov_uhlmann_pseudolinearization_bound_3D

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D.local_nonradial_nonlinear_stability_fusion_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms local_nonradial_nonlinear_stability_fusion_3D

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D.stefanov_uhlmann_nonlinear_contraction_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms stefanov_uhlmann_nonlinear_contraction_rigidity_3D

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D.sym2TensorXRayIntegral_conformalPerturb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sym2TensorXRayIntegral_conformalPerturb

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D.nonradial_conformal_pseudolinearization_bound_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonradial_conformal_pseudolinearization_bound_3D

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D.nonradial_conformal_contraction_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonradial_conformal_contraction_rigidity_3D

/-- Concrete smoke test: exact non-perturbative concavity + quadratic lower bound on
`quadIndex 1 10` (`n(r) = 1 + 10 r²`) in 3D, and trivial zero-perturbation witness for
`quadIndex_nonradial_deformation_rigidity_3D_example`. -/
example :
    ∃ (n' : ℝ → ℝ)
      (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Dv : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      (∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (quadIndex 1 10) (n' r) r) ∧
      ContinuousOn v (Metric.closedBall 0 1 \ {0}) ∧
      ContinuousOn Dv (Metric.closedBall 0 1 \ {0}) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 \ {0}, HasFDerivAt v (Dv x) x) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, v x = 0) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 \ {0},
        ∀ u w : EuclideanSpace ℝ (Fin 3),
          (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) u w =
            conformalLieDeriv (quadIndex 1 10) n' v Dv x u w) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let h0 : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ := fun _ => 0
  let Dh0 : E3 → E3 → E3 → E3 →L[ℝ] ℝ := fun _ _ _ => 0
  let D2h0 : E3 → E3 → E3 → E3 → E3 →L[ℝ] ℝ := fun _ _ _ _ => 0
  have hh0 : IsC2Sym2TensorOnBall h0 Dh0 D2h0 1 :=
    { symm := fun _ _ _ _ => rfl
      cont_h := continuousOn_const
      hasFDeriv_h := fun x _ _ _ => hasFDerivWithinAt_const _ _ _
      hasFDeriv_Dh := fun x _ _ _ _ => hasFDerivWithinAt_const _ _ _
      cont_Dh := fun _ _ => continuousOn_const
      cont_D2h := fun _ _ _ => continuousOn_const }
  exact quadIndex_nonradial_deformation_rigidity_3D_example (R := 1)
    (h := h0) (Dh := Dh0) (D2h := D2h0) (rem := fun _ _ => 0)
    one_pos hh0 (fun _ => continuousOn_const)
    ⟨1, one_pos, fun _ _ z _ v => by
      simp only [h0, add_apply, smul_apply, zero_apply]
      simp only [conformalMetric_self, smul_eq_mul, mul_zero, add_zero]
      positivity⟩
    (fun η hη => ⟨1, one_pos, fun ε hε _ _ _ => by
      rw [ContinuousLinearMap.opNorm_zero]
      positivity⟩)
    (fun x _ y _ => ⟨1, one_pos, fun ε _ => by
      have hnn : ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ quadIndex 1 10 r := fun r _ => by
        simp only [quadIndex]; positivity
      have hfun : (fun z => conformalMetric (quadIndex 1 10) z +
          (ε • h0 z + (0 : E3 →L[ℝ] E3 →L[ℝ] ℝ))) = conformalMetric (quadIndex 1 10) := by
        funext z; ext u w
        simp only [h0, add_apply, smul_apply, zero_apply]
        simp only [smul_eq_mul, mul_zero, add_zero]
      rw [hfun]
      exact riemBdryDist_conformalMetric (V := E3) (R := 1) (x := x) (y := y) hnn⟩)

end MathlibExtTest.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
