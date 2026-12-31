/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

import MathlibExt.Analysis.Scattering.NonRadialConformalHerglotzBackground3D

/-!
# Axiom Guards & Smoke Tests for `NonRadialConformalHerglotzBackground3D` (`B2c-conf`)
-/

namespace MathlibExtTest.Analysis.Scattering.NonRadialConformalHerglotzBackground3D

open Set ContinuousLinearMap
open MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonRadialConformalGeodesicShooting3D
open MathlibExt.Analysis.Scattering.NonRadialConformalHerglotzBackground3D

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialConformalHerglotzBackground3D.hasFDerivAt_norm_sq_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasFDerivAt_norm_sq_real

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialConformalHerglotzBackground3D.radialMetric_sq_hasFDerivWithinAt_of_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms radialMetric_sq_hasFDerivWithinAt_of_deriv

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialConformalHerglotzBackground3D.radialConformalChristoffel_koszul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms radialConformalChristoffel_koszul

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialConformalHerglotzBackground3D.radialConformalChristoffel_lipschitz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms radialConformalChristoffel_lipschitz

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialConformalHerglotzBackground3D.geodesicXRayIntegral_reparam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms geodesicXRayIntegral_reparam

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialConformalHerglotzBackground3D.clairaut_sym_radius_second_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms clairaut_sym_radius_second_deriv

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialConformalHerglotzBackground3D.exists_constant_speed_clairaut_geodesic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_constant_speed_clairaut_geodesic

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialConformalHerglotzBackground3D.conformalPerturbChristoffel_koszul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms conformalPerturbChristoffel_koszul

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialConformalHerglotzBackground3D.conformalChristoffelDiff_lipschitz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms conformalChristoffelDiff_lipschitz

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialConformalHerglotzBackground3D.exists_nonradial_conformal_geodesic_flow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_nonradial_conformal_geodesic_flow

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialConformalHerglotzBackground3D.nonradial_conformal_geodesic_ode_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonradial_conformal_geodesic_ode_unique

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialConformalHerglotzBackground3D.nonradial_conformal_geodesic_speed_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonradial_conformal_geodesic_speed_const

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialConformalHerglotzBackground3D.conformal_geodesic_iff_hamilton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms conformal_geodesic_iff_hamilton

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialConformalHerglotzBackground3D.conformal_hamiltonian_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms conformal_hamiltonian_const

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialConformalHerglotzBackground3D.conformal_hamiltonianVF_div_eq_zero_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms conformal_hamiltonianVF_div_eq_zero_3D

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialConformalHerglotzBackground3D.quadIndex_radialConformalChristoffel_lipschitz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms quadIndex_radialConformalChristoffel_lipschitz

/-- info: 'MathlibExt.Analysis.Scattering.NonRadialConformalHerglotzBackground3D.quadIndex_discharged_conformal_shooting_and_pseudolinearization_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms quadIndex_discharged_conformal_shooting_and_pseudolinearization_3D

/-- Concrete strongly curved 3D smoke test: `quadIndex 1 10` (`n(r) = 1 + 10 r²`) exact 6D
Liouville divergence-free identity at any `(x, p) ∈ ℝ³ × ℝ³`. -/
example (x p : EuclideanSpace ℝ (Fin 3)) :
    let lam : EuclideanSpace ℝ (Fin 3) → ℝ := fun z => quadIndex 1 10 ‖z‖ ^ 2
    let gradLam : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun z => (4 * 10 * quadIndex 1 10 ‖z‖) • z
    let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => EuclideanSpace.single i 1
    let X := conformalHamiltonianVF lam gradLam
    ∑ i : Fin 3, deriv (fun s : ℝ => (X (x + s • e i, p)).1 i) 0 +
      ∑ i : Fin 3, deriv (fun s : ℝ => (X (x, p + s • e i)).2 i) 0 = 0 := by
  have hpos : 0 < quadIndex 1 10 ‖x‖ ^ 2 := by
    have h1 : 0 < quadIndex 1 10 ‖x‖ := by dsimp only [quadIndex]; positivity
    exact sq_pos_of_pos h1
  have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => quadIndex 1 10 ‖z‖ ^ 2)
      (innerSL ℝ ((4 * 10 * quadIndex 1 10 ‖x‖) • x)) x := by
    have h := quadIndex_sq_hasFDerivAt (V := EuclideanSpace ℝ (Fin 3)) 1 10 x
    convert h using 1
    ext d
    simp only [innerSL_apply_apply, smul_apply, smul_eq_mul,
      inner_smul_left, conj_trivial]
  exact (conformal_hamiltonianVF_div_eq_zero_3D hpos hd).2

end MathlibExtTest.Analysis.Scattering.NonRadialConformalHerglotzBackground3D
