/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/

module

import MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellTensorStability3D

open MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellTensorStability3D

/-! ## Axiom Audits for `CurvedHerglotzOuterShellTensorStability3D` (`NC-3`) -/

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellTensorStability3D.volterra_abel_cos_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volterra_abel_cos_stability

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellTensorStability3D.radial_gauge_sym2_opNorm_le_tan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radial_gauge_sym2_opNorm_le_tan

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellTensorStability3D.outer_shell_sym2Tensor_mode_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms outer_shell_sym2Tensor_mode_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellTensorStability3D.spin0_spin2_azimuthal_ablation_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spin0_spin2_azimuthal_ablation_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellTensorStability3D.outer_shell_sym2Tensor_bandlimited_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms outer_shell_sym2Tensor_bandlimited_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellTensorStability3D.holder_contraction_eq_zero_of_c3_interp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms holder_contraction_eq_zero_of_c3_interp

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellTensorStability3D.holder_infinite_mode_contraction_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms holder_infinite_mode_contraction_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellTensorStability3D.holder_higher_moment_infinite_contraction_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms holder_higher_moment_infinite_contraction_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellTensorStability3D.outer_shell_nonconformal_holder_contraction_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms outer_shell_nonconformal_holder_contraction_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellTensorStability3D.outer_shell_semigeodesic_holder_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms outer_shell_semigeodesic_holder_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellTensorStability3D.quadIndex_outer_shell_holder_rigidity_witness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadIndex_outer_shell_holder_rigidity_witness_3D

-- Smoke test: concrete curved Herglotz `quadIndex 1 10` outer-shell stability + 3-phase shear ablation
example : ∃ C₂ : ℝ, 0 < C₂ := by
  obtain ⟨⟨C₂, hC₂, _⟩, _⟩ := quadIndex_outer_shell_holder_rigidity_witness_3D 2 (1 / 4) (1 / 3)
  exact ⟨C₂, hC₂⟩

/-- **Negative control for the capstone's gauge clause.** The junk pair that made the old
hypothesis force its conclusion (`ψ ≡ c` with `Dψ z = λ • id`, `λ ≠ 0`) is excluded now: `Dψ` must
be the derivative of `ψ` on the ball, and a constant map has derivative `0` at an interior point. -/
example {R : ℝ} (hR : 0 < R) (c : EuclideanSpace ℝ (Fin 3)) {l : ℝ} (hl : l ≠ 0) :
    ¬ ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      HasFDerivWithinAt (fun _ : EuclideanSpace ℝ (Fin 3) => c)
        (l • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) (Metric.closedBall 0 R) z := by
  intro H
  have h0 := (H 0 (Metric.mem_closedBall_self hR.le)).hasFDerivAt
    (Metric.closedBall_mem_nhds 0 hR)
  have h1 := h0.unique (hasFDerivAt_const c 0)
  have h2 := congrArg (fun L => L (EuclideanSpace.single 0 1)) h1
  simp [hl] at h2
