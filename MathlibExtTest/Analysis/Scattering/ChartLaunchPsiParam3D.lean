module

import MathlibExt.Analysis.Scattering.ChartLaunchPsiParam3D

/-! Non-vacuity of `ChartLaunchPsiParam3D`: the family `G(l, x) = (1 + l²) ⟪·, ·⟫` over `Λ = ℝ`
(genuinely depending on the parameter) satisfies every hypothesis on `UΛ = univ`, `Kc = [-1, 1]`,
so the package is inhabited with common constants. -/

open Set MathlibExt.Analysis.Scattering.ChartLaunchPsi3D
  MathlibExt.Analysis.Scattering.ChartLaunchPsiParam3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The Euclidean form. -/
noncomputable def B0 : E3 →L[ℝ] E3 →L[ℝ] ℝ := innerSL ℝ

theorem B0_pos {a : E3} (ha : a ≠ 0) : 0 < B0 a a := by
  change 0 < (innerSL ℝ a : E3 →L[ℝ] ℝ) a
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  exact pow_pos (norm_pos_iff.2 ha) 2

/-- A parameter-dependent conformally flat family. -/
noncomputable def famG : ℝ × E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ := fun q => (1 + q.1 ^ 2) • B0

set_option maxSynthPendingDepth 2 in
theorem famG_contDiff : ContDiffOn ℝ 4 famG (univ ×ˢ univ) := by
  have h : ContDiff ℝ 4 (fun q : ℝ × E3 => (1 + q.1 ^ 2) • B0) :=
    (contDiff_const.add (contDiff_fst.pow 2)).smul contDiff_const
  exact h.contDiffOn

theorem famG_coercive (l : ℝ) (_ : l ∈ (univ : Set ℝ)) (x : E3) : IsCoercive (famG (l, x)) :=
  isCoercive_of_pos fun a ha => by
    change 0 < ((1 + l ^ 2) • B0) a a
    rw [smul_apply, smul_apply, smul_eq_mul]
    exact mul_pos (by positivity) (B0_pos ha)

/-- The package for the family, `Kc = [-1, 1]`, `ρ = 1`: at every parameter of `Kc`,
`ψ_l(0, 0) = 0` and `∂_yψ_l(0, 0) = id`, with ONE `ρψ, M₂, M₃`. -/
example : ∃ (ρψ M₂ M₃ : ℝ) (ψ : ℝ → E3 × E3 → E3), 0 < ρψ ∧ ∀ l ∈ Icc (-1 : ℝ) 1,
    ψ l (0, 0) = 0 ∧ (∀ v : E3, fderiv ℝ (ψ l) (0, 0) ((0 : E3), v) = v) ∧
    ‖iteratedFDeriv ℝ 2 (ψ l) (0, 0)‖ ≤ M₂ ∧ ‖iteratedFDeriv ℝ 3 (ψ l) (0, 0)‖ ≤ M₃ := by
  obtain ⟨φ, ε, ε₁, ρψ, M₂, M₃, -, -, hρψ, -, -, h⟩ :=
    exists_paramLaunchPsi (G := famG) isOpen_univ famG_contDiff famG_coercive isCompact_Icc
      (subset_univ _) (ρ := 1) zero_le_one
  refine ⟨ρψ, M₂, M₃, fun l => launchPsi (slice famG l) (φ l) ε₁, hρψ, fun l hl => ?_⟩
  obtain ⟨-, hdiag, hunif, -⟩ := h l hl
  obtain ⟨h0, h1, -, -⟩ := hdiag 0 (by norm_num)
  obtain ⟨-, b2, b3, -⟩ := hunif 0 0 (by norm_num) (by simpa using hρψ.le)
  exact ⟨h0, h1, b2, b3⟩

/-- The family really depends on the parameter: the two slices at `l = 0` and `l = 1` differ. -/
example : slice famG 0 ≠ slice famG 1 := by
  intro h
  have := congrArg (fun g => g 0 (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)) h
  simp only [slice, famG, smul_apply, smul_eq_mul] at this
  have hp := B0_pos (a := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (by simp)
  norm_num at this
  linarith
