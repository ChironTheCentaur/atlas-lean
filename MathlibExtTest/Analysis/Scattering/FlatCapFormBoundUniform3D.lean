/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.FlatCapFormBoundUniform3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.FlatCapFormBoundUniform3D`

* Axiom guards for every theorem of the module.
* `one_kappa_two_depths`: on the cap `d = r = R = 1` with core radius `1/4`, one `κ` and one
  cut-off serve every depth `η ∈ [0, 1/2]`; the cut-off is `C²` (what `SlopeCut` asks).
* Negative controls: the dual form needs the duality and the primal bound; the uniform bound needs
  the lens inequality at the largest depth.
-/

namespace MathlibExtTest.Analysis.Scattering.FlatCapFormBoundUniform3D

open MeasureTheory Set Real
open scoped ContDiff
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D
open MathlibExt.Analysis.Scattering.GlobalCapDuality3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.FlatCapFormBoundUniform3D
open MathlibExt.Analysis.Scattering

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.FlatCapFormBoundUniform3D.exists_even_cutoff_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_even_cutoff_smooth

/--
info: 'MathlibExt.Analysis.Scattering.FlatCapFormBoundUniform3D.exists_cutoff_symbol_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_cutoff_symbol_smooth

/--
info: 'MathlibExt.Analysis.Scattering.FlatCapFormBoundUniform3D.exists_kernel_lower_unif' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_kernel_lower_unif

/--
info: 'MathlibExt.Analysis.Scattering.FlatCapFormBoundUniform3D.exists_capForm_lower_unif' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_capForm_lower_unif

/--
info: 'MathlibExt.Analysis.Scattering.FlatCapFormBoundUniform3D.exists_vec_cap_duality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_vec_cap_duality

/--
info: 'MathlibExt.Analysis.Scattering.FlatCapFormBoundUniform3D.vec_dual_of_primal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vec_dual_of_primal

/-! ## One constant for every depth -/

/-- The centre of the test cap. -/
noncomputable abbrev x₁ : E3 := EuclideanSpace.single 2 1

theorem norm_x₁ : ‖x₁‖ = 1 := by simp [x₁]

/-- **One `κ`, one cut-off, every depth `η ∈ [0, 1/2]`.** The constant is chosen before `η`. -/
theorem one_kappa_two_depths : ∃ (O : E3 ≃ₗᵢ[ℝ] E3) (κ : ℝ) (ψ : ℝ → ℝ), 0 < κ ∧
    ContDiff ℝ 2 ψ ∧ ∀ η ∈ Icc (0 : ℝ) (1 / 2), ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀, ∀ F,
      CapFn x₁ 1 1 η F → κ * capHalfNorm 1 O x₁ 1 ((1 + 1) * 1 - η) h F ≤
        (h ^ 3)⁻¹ * capForm FlatCapLineForm3D.euclidG FlatCapLineForm3D.euclidDg (1 / 4) 1 x₁ 1 1 η
          (fun h => capWeight ψ x₁ 1 h) h F := by
  obtain ⟨O, hO⟩ := exists_frame x₁
  rw [norm_x₁] at hO
  obtain ⟨S, κ, ψ, -, hκ, hψ, -, -, -, H⟩ := exists_capForm_lower_unif (R := 1) (η₀ := 1 / 2)
    (lam := 1) one_pos le_rfl one_pos norm_x₁ one_pos (by norm_num) (by norm_num) hO one_pos
  refine ⟨O, κ, ψ, hκ, hψ.of_le (by simp), fun η hη => ?_⟩
  obtain ⟨h₀, hh₀, -, -, hb⟩ := H η hη (1 / 4) (by norm_num) (by linarith [hη.2])
  exact ⟨h₀, hh₀, hb⟩

/-! ## Negative controls -/

/-- The dual form uses both the duality and the primal bound. -/
example {κ K h P Q I : ℝ} {N : Fin 3 → ℝ} (hκ : 0 < κ) (hK : 0 < K) (hh : 0 < h) (hP : 0 ≤ P)
    (hdual : I ^ 2 ≤ 3 * K * h ^ 2 * P * ∑ i, N i) (hprimal : κ * ∑ i, N i ≤ (h ^ 3)⁻¹ * Q) :
    κ / (3 * K) * h * I ^ 2 ≤ P * Q := by
  fail_if_success (clear hdual; exact vec_dual_of_primal hκ hK hh hP ‹_› hprimal)
  fail_if_success (clear hprimal; exact vec_dual_of_primal hκ hK hh hP hdual ‹_›)
  exact vec_dual_of_primal hκ hK hh hP hdual hprimal

/-- The uniform bound needs the lens inequality at the largest depth: it is not found without it. -/
example (O : E3 ≃ₗᵢ[ℝ] E3) (hO : O x₁ = (1 : ℝ) • EuclideanSpace.single 2 1)
    (hlens : (1 - (1 : ℝ) ^ 2) * 1 ^ 2 < ((1 + 1) * 1 - 1 / 2) ^ 2) : True := by
  fail_if_success
    clear hlens
    have := exists_capForm_lower_unif (R := 1) (η₀ := 1 / 2) (O := O) (lam := 1) one_pos le_rfl
      one_pos norm_x₁ one_pos (by norm_num) ‹_› hO one_pos
  have := exists_capForm_lower_unif (R := 1) (η₀ := 1 / 2) (O := O) (lam := 1) one_pos le_rfl
    one_pos norm_x₁ one_pos (by norm_num) hlens hO one_pos
  trivial

end MathlibExtTest.Analysis.Scattering.FlatCapFormBoundUniform3D
