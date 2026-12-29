/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

import MathlibExt.Analysis.Scattering.NonRadialConformalGeodesicShooting3D

open Set
open MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonRadialConformalGeodesicShooting3D

namespace MathlibExtTest.Analysis.Scattering.NonRadialConformalGeodesicShooting3D

set_option autoImplicit false

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialConformalGeodesicShooting3D.riemBdryDist_conformalPerturb_le_chord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms riemBdryDist_conformalPerturb_le_chord

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialConformalGeodesicShooting3D.riemBdryDist_conformalPerturb_ge_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms riemBdryDist_conformalPerturb_ge_local

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialConformalGeodesicShooting3D.nonradial_conformal_boundary_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonradial_conformal_boundary_stability_3D

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialConformalGeodesicShooting3D.nonradial_conformal_boundary_determination_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonradial_conformal_boundary_determination_3D

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialConformalGeodesicShooting3D.conformal_christoffel_exact_cancellation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms conformal_christoffel_exact_cancellation

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialConformalGeodesicShooting3D.conformalChristoffelDiff_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms conformalChristoffelDiff_norm_le

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialConformalGeodesicShooting3D.admissible_inward_initial_velocity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms admissible_inward_initial_velocity

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialConformalGeodesicShooting3D.equal_speed_tan_inward_implies_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms equal_speed_tan_inward_implies_eq

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialConformalGeodesicShooting3D.conformal_equal_bdryDist_implies_equal_initial_velocity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms conformal_equal_bdryDist_implies_equal_initial_velocity

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialConformalGeodesicShooting3D.nonradial_conformal_equal_lens_shooting_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonradial_conformal_equal_lens_shooting_stability

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialConformalGeodesicShooting3D.nonradial_conformal_bvp_nonconjugate_shooting_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonradial_conformal_bvp_nonconjugate_shooting_stability

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialConformalGeodesicShooting3D.nonradial_conformal_discharged_pseudolinearization_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonradial_conformal_discharged_pseudolinearization_3D

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialConformalGeodesicShooting3D.landau_kolmogorov_Icc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms landau_kolmogorov_Icc

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialConformalGeodesicShooting3D.nonradial_conformal_holder_contraction_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonradial_conformal_holder_contraction_rigidity_3D

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialConformalGeodesicShooting3D.nonradial_conformal_C1_holder_contraction_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonradial_conformal_C1_holder_contraction_rigidity_3D

/-- Concrete strongly curved 3D smoke test: `quadIndex 1 10` (`n(r) = 1 + 10 r²`) boundary
determination on `Metric.sphere 0 1` for a zero conformal perturbation. -/
example :
    ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, (fun _ => (0 : ℝ)) x = 0 := by
  have hn_c : ContinuousOn (quadIndex 1 10) (Icc 0 1) := by
    unfold quadIndex; fun_prop
  have hn_pos : ∀ r ∈ Icc (0 : ℝ) 1, 0 < quadIndex 1 10 r := fun r _ => by
    simp only [quadIndex]; positivity
  refine nonradial_conformal_boundary_determination_3D one_pos hn_c hn_pos continuousOn_const
    (fun _ _ => by norm_num) fun x _ y _ => ?_
  have hfun : conformalPerturbMetric (quadIndex 1 10)
      (fun _ : EuclideanSpace ℝ (Fin 3) => (0 : ℝ)) =
      conformalMetric (quadIndex 1 10) :=
    funext (conformalPerturbMetric_zero_eq (quadIndex 1 10))
  rw [hfun]
  exact riemBdryDist_conformalMetric (fun r hr => (hn_pos r hr).le)

end MathlibExtTest.Analysis.Scattering.NonRadialConformalGeodesicShooting3D
