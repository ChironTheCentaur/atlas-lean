/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

import MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D`

Axiom hygiene checks: every public theorem depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D

open MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.rigidImage_eq_preimage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rigidImage_eq_preimage

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.measurableSet_rigidImage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurableSet_rigidImage

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.rigidImage_subset_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rigidImage_subset_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.measurableSet_boundaryLayer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurableSet_boundaryLayer

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.norm_rigid_displacement_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_rigid_displacement_le

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.symmDiff_rigidImage_subset_boundaryLayer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms symmDiff_rigidImage_subset_boundaryLayer

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.volume_symmDiff_rigidImage_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_symmDiff_rigidImage_le

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.toReal_volume_symmDiff_rigidImage_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms toReal_volume_symmDiff_rigidImage_le

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.boundaryLayer_closedBall_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boundaryLayer_closedBall_subset

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.hasBoundaryLayerBound_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasBoundaryLayerBound_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.se3_term_le_of_tolerances' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms se3_term_le_of_tolerances

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.ball_se3_term_le_fraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ball_se3_term_le_fraction

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.misaligned_helmholtz_log_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms misaligned_helmholtz_log_stability

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.misaligned_helmholtz_increasing_stability_KU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms misaligned_helmholtz_increasing_stability_KU

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.fiber_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fiber_subset

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.volume_fiber_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_fiber_le

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.volume_disk_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_disk_le

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.volume_coord_shell_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_coord_shell_le

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.volume_closedBall_diff_single_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_closedBall_diff_single_le

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.volume_closedBall_diff_closedBall_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_closedBall_diff_closedBall_le

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.volume_symmDiff_closedBall_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_symmDiff_closedBall_le

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.rigidImage_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rigidImage_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.toReal_volume_symmDiff_rigidImage_closedBall_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms toReal_volume_symmDiff_rigidImage_closedBall_le

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.norm_map_center_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_map_center_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.ball_sharp_term_le_fraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ball_sharp_term_le_fraction

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.misaligned_ball_helmholtz_log_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms misaligned_ball_helmholtz_log_stability

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.misaligned_ball_helmholtz_increasing_stability_KU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms misaligned_ball_helmholtz_increasing_stability_KU

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.misalignment_hyps_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms misalignment_hyps_consistent

/-! ### A misalignment with a genuine rotation

`Q` is the reflection in the line `ℝ e₂`, that is `(x, y, z) ↦ (-x, -y, z)`: the rotation by `π`
about the `e₂` axis (a reflection in a line of `ℝ³` has determinant `+1`). It is not the identity,
it meets the rotation hypothesis with `εr = 2 = 2 sin (π / 2)`, and a ball centred on its axis
meets the centre hypothesis of the sharp ball theorems with `ρ = 0`: the misregistered prior is
the ball itself, so the rotation costs nothing, as `rigidImage_closedBall` says. -/
open Metric in
theorem rotation_witness (r : ℝ) :
    ∃ Q : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 ≃ₗᵢ[ℝ]
        MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3,
      Q ≠ LinearIsometryEquiv.refl ℝ _ ∧ (∀ x, ‖Q x - x‖ ≤ 2 * ‖x‖) ∧
      ‖Q (EuclideanSpace.single 2 1) - EuclideanSpace.single 2 1‖ ≤ 2 * 0 ∧
      rigidImage Q 0 (closedBall (EuclideanSpace.single 2 1) r) =
        closedBall (EuclideanSpace.single 2 1) r := by
  set e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  set e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := ℝ ∙ e2
  have hfix : K.reflection e2 = e2 :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self e2)
  have hneg : K.reflection e0 = -e0 := by
    refine Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [e2, e0, EuclideanSpace.inner_single_left]
  refine ⟨K.reflection, ?_, fun x => ?_, ?_, ?_⟩
  · intro h
    have h0 : K.reflection e0 = e0 := by rw [h]; rfl
    rw [hneg] at h0
    have : (e0 : EuclideanSpace ℝ (Fin 3)) = 0 := by
      have h2 : (2 : ℝ) • e0 = 0 := by rw [two_smul]; nth_rewrite 1 [← h0]; simp
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have h1 : ‖e0‖ = 1 := by simp [e0]
    rw [this, norm_zero] at h1
    exact zero_ne_one h1
  · calc ‖K.reflection x - x‖ ≤ ‖K.reflection x‖ + ‖x‖ := norm_sub_le _ _
      _ = 2 * ‖x‖ := by rw [LinearIsometryEquiv.norm_map]; ring
  · rw [hfix, sub_self, norm_zero]; norm_num
  · rw [rigidImage_closedBall, hfix, add_zero]

/--
info: '_private.MathlibExtTest.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.0.MathlibExtTest.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.rotation_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rotation_witness

end MathlibExtTest.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D
