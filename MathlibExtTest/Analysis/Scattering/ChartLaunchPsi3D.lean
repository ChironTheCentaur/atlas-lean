module

import MathlibExt.Analysis.Scattering.ChartLaunchPsi3D

/-! Non-vacuity of `ChartLaunchPsi3D`: the Euclidean metric satisfies every hypothesis, so the
package is inhabited, and its conclusions can be read off at a concrete point. -/

open MathlibExt.Analysis.Scattering.ChartLaunchPsi3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The Euclidean metric as a constant form. -/
noncomputable def flatG : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ := fun _ => innerSL ℝ

theorem flatG_contDiff : ContDiff ℝ 4 flatG := contDiff_const

theorem flatG_coercive (x : E3) : IsCoercive (flatG x) :=
  isCoercive_of_pos fun a ha => by
    change 0 < (innerSL ℝ a : E3 →L[ℝ] ℝ) a
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.2 ha) 2

/-- The package at the flat metric, `ρ = 1`: `ψ(0, 0) = 0` and `∂_yψ(0, 0) = id`. -/
example : ∃ (ψ : E3 × E3 → E3), ψ (0, 0) = 0 ∧ ∀ v : E3, fderiv ℝ ψ (0, 0) ((0 : E3), v) = v := by
  obtain ⟨C, S, φ, ε, ε₁, ρψ, M₂, M₃, -, -, -, -, -, -, hdiag, -, -⟩ :=
    exists_chartLaunchPsi flatG_contDiff flatG_coercive (ρ := 1) zero_le_one
  obtain ⟨h0, h1, -, -⟩ := hdiag 0 (by norm_num)
  exact ⟨_, h0, h1⟩

/-- `isCoercive_of_pos` really uses positivity: the zero form is not coercive. -/
example : ¬ IsCoercive (0 : E3 →L[ℝ] E3 →L[ℝ] ℝ) := by
  rintro ⟨C, hC, h⟩
  have := h (EuclideanSpace.single 0 1)
  simp at this
  linarith
