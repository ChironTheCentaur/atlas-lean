module

import MathlibExt.Analysis.Scattering.ChartLaunchPsiCap3D

/-! Non-vacuity of `ChartLaunchPsiCap3D`: the Euclidean class metric satisfies every hypothesis
with `r ∈ [1, 2]`, `d ∈ [1/4, 1/2]`, `η ∈ [0, 1/2]`, so the chart package is inhabited, and at the
identity rotation its conclusions can be read off. -/

open Set MathlibExt.Analysis.Scattering.ChartLaunchPsi3D
  MathlibExt.Analysis.Scattering.ChartLaunchPsiCap3D
  MathlibExt.Analysis.Scattering.PolarCapScatChart3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The Euclidean form. -/
noncomputable def B0 : E3 →L[ℝ] E3 →L[ℝ] ℝ := innerSL ℝ

/-- The Euclidean class metric. -/
noncomputable def flatG : Form3D := fun _ => B0

theorem flatG_coercive (z : E3) : IsCoercive (flatG z) :=
  isCoercive_of_pos fun a ha => by
    change 0 < (innerSL ℝ a : E3 →L[ℝ] ℝ) a
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.2 ha) 2

example : ∃ (ρψ M₂ : ℝ) (ψ : ℝ → E3 × E3 → E3), 0 < ρψ ∧ ∀ η ∈ Icc (0 : ℝ) (1 / 2),
    ψ η (0, 0) = 0 ∧ (∀ v : E3, fderiv ℝ (ψ η) (0, 0) ((0 : E3), v) = v) ∧
    ‖iteratedFDeriv ℝ 2 (ψ η) (0, 0)‖ ≤ M₂ := by
  obtain ⟨φ, ε, ε₁, ρψ, M₂, M₃, -, -, hρψ, -, -, h⟩ :=
    exists_capLaunchPsi (G := flatG) contDiff_const flatG_coercive (rlo := 1) (rhi := 2)
      (dlo := 1 / 4) (dhi := 1 / 2) (η₁ := 1 / 2) (ρ := 1) one_pos (by norm_num) (by norm_num)
      zero_le_one
  refine ⟨ρψ, M₂, fun η => launchPsi (pullMetric (LinearIsometryEquiv.refl ℝ E3) 1 (1 / 4) η flatG)
    (φ (capParam (LinearIsometryEquiv.refl ℝ E3) 1 (1 / 4) η)) ε₁, hρψ, fun η hη => ?_⟩
  obtain ⟨-, hdiag, hunif, -⟩ := h (LinearIsometryEquiv.refl ℝ E3) 1 (1 / 4) η
    ⟨le_rfl, by norm_num⟩ ⟨le_rfl, by norm_num⟩ hη
  obtain ⟨h0, h1, -, -⟩ := hdiag 0 (by norm_num)
  obtain ⟨-, b2, -, -⟩ := hunif 0 0 (by norm_num) (by simpa using hρψ.le)
  exact ⟨h0, h1, b2⟩

/-- The height bound is needed: at `η = (1 + d) r` the artificial boundary radius `s₀` is `0`, so
the parameter leaves the open set where the chart metric is positive. -/
example : capParam (LinearIsometryEquiv.refl ℝ E3) 1 0 1 ∉ capU := by
  rintro ⟨-, h⟩
  change 0 < (1 + 0) * 1 - 1 at h
  norm_num at h
