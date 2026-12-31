/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/

module

import MathlibExt.Analysis.Scattering.NonRadialConformalLiouvilleSantalo3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry Matrix
open scoped NNReal ENNReal
open MathlibExt.Analysis.Scattering.NonRadialConformalLiouvilleSantalo3D

/-! ## Axiom Audits for `NonRadialConformalLiouvilleSantalo3D` -/

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalLiouvilleSantalo3D.hasDerivWithinAt_det_of_linear_ode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivWithinAt_det_of_linear_ode

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalLiouvilleSantalo3D.conformal_hamiltonian_flow_det_eq_one_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformal_hamiltonian_flow_det_eq_one_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalLiouvilleSantalo3D.liouville_integral_image_eq_6D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms liouville_integral_image_eq_6D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalLiouvilleSantalo3D.liouville_volume_image_eq_6D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms liouville_volume_image_eq_6D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalLiouvilleSantalo3D.volume_unitCoball_eq_four_thirds_pi_mul_riemVol3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_unitCoball_eq_four_thirds_pi_mul_riemVol3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalLiouvilleSantalo3D.det_flowBox_jacobian_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_flowBox_jacobian_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalLiouvilleSantalo3D.conformal_boundary_flux_weight_eq_of_equal_bdryDist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformal_boundary_flux_weight_eq_of_equal_bdryDist

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalLiouvilleSantalo3D.conformal_hamiltonian_exitTime_eq_bdryDist_of_equal_bdryDist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformal_hamiltonian_exitTime_eq_bdryDist_of_equal_bdryDist

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalLiouvilleSantalo3D.liouville_flowBox_unitCoball_volume_6D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms liouville_flowBox_unitCoball_volume_6D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalLiouvilleSantalo3D.nonradial_conformal_santalo_equal_volume_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_conformal_santalo_equal_volume_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalLiouvilleSantalo3D.quadIndex_unitCoball_volume_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadIndex_unitCoball_volume_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalLiouvilleSantalo3D.quadIndex_hamiltonian_flow_det_eq_one_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadIndex_hamiltonian_flow_det_eq_one_3D

/-! ## Concrete 3D Smoke Tests (Unit-Coball Volume & Flow-Box Jacobian) -/

example :
    volume (unitCoball (fun z : EuclideanSpace ℝ (Fin 3) =>
        MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D.quadIndex 1 10 ‖z‖ ^ 2) 1) =
      ENNReal.ofReal ((4 / 3) * π *
        riemVol3D (fun z : EuclideanSpace ℝ (Fin 3) =>
          MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D.quadIndex 1 10 ‖z‖ ^ 2) 1) :=
  quadIndex_unitCoball_volume_3D.1

example (p : EuclideanSpace ℝ (Fin 3)) (C : Matrix (Fin 3) (Fin 3) ℝ) :
    |((1 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ) *
        flowBoxInitMatrix (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) p 2 C).det| =
      |p 2| / 2 := by
  have h := det_flowBox_jacobian_3D (u₁ := EuclideanSpace.single 0 1)
    (u₂ := EuclideanSpace.single 1 1) (ν := EuclideanSpace.single 2 1) (p := p)
    (lam_x := 2) (C := C) (M := 1) (by norm_num)
    (by simp [PiLp.norm_single])
    (by simp [PiLp.norm_single])
    (by simp [PiLp.norm_single])
    (by rw [EuclideanSpace.inner_single_left]; simp)
    (by rw [EuclideanSpace.inner_single_left]; simp)
    (by rw [EuclideanSpace.inner_single_left]; simp)
    (by rw [Matrix.det_one, abs_one])
  rw [h, EuclideanSpace.inner_single_right]
  simp
