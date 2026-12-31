/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D

/-!
# The frozen normal kernel with a direction weight: its Fourier transform (nonlinear rigidity W3c-2)

W3c (`br-nl/w3/STATEMENT_W3C.md`) needs the frozen symbol of the weighted normal operator whose
weight, frozen at the own point, depends on the launch direction. At frozen data a multiplier
`m₀(ω)` of the launch direction `ω = Δ_⊥/|Δ_⊥|` enters the kernel as a factor (W2,
`frozen_weighted_launchKernel_eq`, with the sheet average even in `ω`). This file proves the
Fourier transform of `dirKernel μ = μ(ω) · frozenNormalKernel` for a bounded, even direction weight
`μ`: it is the frozen symbol with the angular weight `μ(ω(θ)) · w_χ(κ(θ))` in place of `w_χ(κ(θ))`
(`fourier_dirKernel`), by the polar-coordinate route of `fourier_frozenNormalKernel` (planner
RULING 23: one generalised copy, with the unweighted transform as the instance `μ ≡ 1`,
`fourier_dirKernel_one`).

## Main results

* `scatNormalMatSymθ`: the frozen symbol matrix with an angular weight `wθ(θ)`;
  `scatNormalMatSym w = scatNormalMatSymθ (w ∘ κ)` (`scatNormalMatSym_eq_θ`, `rfl`).
* `integrable_dirKernel`, `fourier_dirKernel`, `dirKernel_one`, `fourier_dirKernel_one`.

Credit: the route is that of `ScatteringTensorFrozenKernel3D.fourier_frozenNormalKernel`; method of
Stefanov–Uhlmann–Vasy, Ann. of Math. 194 (2021). No mathematical novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.WeightedFrozenSymbol3D

open Real MeasureTheory Set Filter FourierTransform
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D

/-- The frozen symbol matrix with an angular weight `wθ` (`scatNormalMatSym` has `w ∘ κ`). -/
def scatNormalMatSymθ (F a₁ a₂ b ξ e₁ e₂ : ℝ) (wθ : ℝ → ℝ) (i j : Fin 6) : ℂ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ((wθ θ *
      (1 / ‖zParam F ξ‖) *
      Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
        (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2)) : ℝ) : ℂ) *
      starRingEnd ℂ (rayVec F a₁ a₂ b ξ e₁ e₂ θ i) * rayVec F a₁ a₂ b ξ e₁ e₂ θ j

theorem scatNormalMatSym_eq_θ (F a₁ a₂ b ξ e₁ e₂ : ℝ) (w : ℝ → ℝ) (i j : Fin 6) :
    scatNormalMatSym F a₁ a₂ b ξ e₁ e₂ w i j =
      scatNormalMatSymθ F a₁ a₂ b ξ e₁ e₂
        (fun θ => w (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))) i j := rfl

/-- The direction `ω = Δ_⊥ / |Δ_⊥|` read by a weight `μ`, and `0` on the axis `Δ_⊥ = 0`. -/
def dirFactor (μ : ℝ → ℝ → ℝ) (Δ : E3) : ℝ :=
  if Δ 1 ^ 2 + Δ 2 ^ 2 = 0 then 0
  else μ (Δ 1 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2)) (Δ 2 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2))

/-- **The direction-weighted frozen kernel** `μ(ω) · K_{ij}(Δ)`. -/
def dirKernel (F a₁ a₂ b S : ℝ) (χ : ℝ → ℝ) (μ : ℝ → ℝ → ℝ) (i j : Fin 6) (Δ : E3) : ℝ :=
  dirFactor μ Δ * frozenNormalKernel F a₁ a₂ b S χ i j Δ

theorem measurable_dirFactor {μ : ℝ → ℝ → ℝ} (hμm : Measurable (Function.uncurry μ)) :
    Measurable (dirFactor μ) := by
  unfold dirFactor
  refine Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const) measurable_const ?_
  exact hμm.comp (Measurable.prodMk (by fun_prop) (by fun_prop))

theorem abs_dirFactor_le {μ : ℝ → ℝ → ℝ} {Mμ : ℝ} (hMμ : 0 ≤ Mμ)
    (hμb : ∀ w₁ w₂ : ℝ, w₁ ^ 2 + w₂ ^ 2 = 1 → |μ w₁ w₂| ≤ Mμ) (Δ : E3) :
    |dirFactor μ Δ| ≤ Mμ := by
  unfold dirFactor
  split_ifs with h
  · simpa using hMμ
  · refine hμb _ _ ?_
    have hp : 0 < Δ 1 ^ 2 + Δ 2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    rw [div_pow, div_pow, Real.sq_sqrt hp.le, ← add_div, div_self hp.ne']

theorem integrable_dirKernel {F κ_min κ_max a₁ a₂ b S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) {μ : ℝ → ℝ → ℝ} {Mμ : ℝ}
    (hμm : Measurable (Function.uncurry μ)) (hMμ : 0 ≤ Mμ)
    (hμb : ∀ w₁ w₂ : ℝ, w₁ ^ 2 + w₂ ^ 2 = 1 → |μ w₁ w₂| ≤ Mμ) (i j : Fin 6) :
    Integrable (dirKernel F a₁ a₂ b S χ μ i j) := by
  have hK := integrable_frozenNormalKernel hF hκmin hS hbend hχ_cont i j
  refine (hK.norm.const_mul Mμ).mono'
    ((measurable_dirFactor hμm).aestronglyMeasurable.mul hK.aestronglyMeasurable)
    (.of_forall fun Δ => ?_)
  simp only [dirKernel, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_dirFactor_le hMμ hμb Δ) (abs_nonneg _)

/-- **W3c-2: the Fourier transform of the direction-weighted frozen kernel.** For a bounded,
measurable, even direction weight `μ` with `θ ↦ μ(cos θ, sin θ)` continuous,
`∫ μ(ω) K_{ij}(Δ) e^{2π i ⟨Δ, ν⟩} dΔ` is the frozen symbol with angular weight
`μ(cos θ, sin θ) · w_χ(κ(θ))`. -/
theorem fourier_dirKernel
    {F κ_min κ_max a₁ a₂ b S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) {μ : ℝ → ℝ → ℝ} {Mμ : ℝ}
    (hμm : Measurable (Function.uncurry μ)) (hMμ : 0 ≤ Mμ)
    (hμb : ∀ w₁ w₂ : ℝ, w₁ ^ 2 + w₂ ^ 2 = 1 → |μ w₁ w₂| ≤ Mμ)
    (hμc : Continuous fun θ : ℝ => μ (Real.cos θ) (Real.sin θ))
    (hμe : ∀ w₁ w₂ : ℝ, μ (-w₁) (-w₂) = μ w₁ w₂) (i j : Fin 6) (ν : E3) :
    ∫ Δ : E3,
      ((dirKernel F a₁ a₂ b S χ μ i j Δ : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ Δ ν) : ℂ) =
      scatNormalMatSymθ F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
        (fun θ => μ (Real.cos θ) (Real.sin θ) *
          scatChiWeight F S χ (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))) i j := by
  set ξ : ℝ := 2 * Real.pi * ν 0
  set e₁ : ℝ := 2 * Real.pi * ν 1
  set e₂ : ℝ := 2 * Real.pi * ν 2
  have hK_int := integrable_dirKernel hF hκmin hS hbend hχ_cont hμm hMμ hμb i j
  have hchar_cont : Continuous (fun Δ : E3 => (Real.fourierChar (inner ℝ Δ ν) : ℂ)) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_inner.comp (continuous_id.prodMk continuous_const)))
  have hfull_int : Integrable (fun Δ : E3 =>
      ((dirKernel F a₁ a₂ b S χ μ i j Δ : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ Δ ν) : ℂ)) := by
    refine (hK_int.norm).mono'
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hK_int.aestronglyMeasurable).mul
        hchar_cont.aestronglyMeasurable) (.of_forall fun Δ => ?_)
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one]
  -- Step 1: Map `E3 ≃ᵐ ℝ × (ℝ × ℝ)` and Fubini to put `ℝ × ℝ` outside
  have hprod_int : Integrable (fun q : ℝ × (ℝ × ℝ) =>
      ((dirKernel F a₁ a₂ b S χ μ i j (e3ToProd.symm q) : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ (e3ToProd.symm q) ν) : ℂ)) :=
    volume_preserving_e3ToProd.symm.integrable_comp_of_integrable hfull_int
  have hstep1 : ∫ Δ : E3,
      ((dirKernel F a₁ a₂ b S χ μ i j Δ : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ Δ ν) : ℂ) =
      ∫ p : ℝ × ℝ, ∫ d₀ : ℝ,
        ((dirKernel F a₁ a₂ b S χ μ i j (e3ToProd.symm (d₀, p)) : ℝ) : ℂ) *
          (Real.fourierChar (inner ℝ (e3ToProd.symm (d₀, p)) ν) : ℂ) := by
    rw [← volume_preserving_e3ToProd.symm.integral_comp e3ToProd.symm.measurableEmbedding]
    exact integral_prod_symm _ hprod_int
  -- Step 2: 2D polar coordinates on `ℝ × ℝ` (`integral_comp_polarCoord_symm`)
  rw [hstep1, ← integral_comp_polarCoord_symm]
  -- Simplify integrand on `polarCoord.target = Ioi 0 ×ˢ Ioo (-π) π` via `d₀ = r * u`
  set G : ℝ → ℝ → ℝ → ℂ := fun θ r u =>
    (μ (Real.cos θ) (Real.sin θ) : ℂ) * polarG F a₁ a₂ b S ξ e₁ e₂ χ i j θ r u
  have hpolar_eq : ∀ p ∈ polarCoord.target,
      p.1 • ∫ d₀ : ℝ,
        ((dirKernel F a₁ a₂ b S χ μ i j (e3ToProd.symm (d₀, polarCoord.symm p)) : ℝ) : ℂ) *
          (Real.fourierChar (inner ℝ (e3ToProd.symm (d₀, polarCoord.symm p)) ν) : ℂ) =
      ∫ u : ℝ, G p.2 p.1 u := by
    rintro ⟨r, θ⟩ ⟨hr, _⟩
    dsimp only at hr ⊢
    set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
    set q := e₁ * Real.cos θ + e₂ * Real.sin θ
    have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      have := Real.cos_sq_add_sin_sq θ; linear_combination r ^ 2 * this
    have hsqrt : Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) = r := by
      rw [hsq, Real.sqrt_sq hr.le]
    have hmul := Measure.integral_comp_mul_left (fun d₀ : ℝ =>
      ((dirKernel F a₁ a₂ b S χ μ i j
          (e3ToProd.symm (d₀, polarCoord.symm (r, θ))) : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ (e3ToProd.symm (d₀, polarCoord.symm (r, θ))) ν) : ℂ)) r
    rw [abs_of_pos (inv_pos.2 hr)] at hmul
    have hr_cancel : r • ∫ d₀ : ℝ,
        ((dirKernel F a₁ a₂ b S χ μ i j
            (e3ToProd.symm (d₀, polarCoord.symm (r, θ))) : ℝ) : ℂ) *
          (Real.fourierChar (inner ℝ (e3ToProd.symm (d₀, polarCoord.symm (r, θ))) ν) : ℂ) =
        r ^ 2 • ∫ u : ℝ,
          ((dirKernel F a₁ a₂ b S χ μ i j
              (e3ToProd.symm (r * u, polarCoord.symm (r, θ))) : ℝ) : ℂ) *
            (Real.fourierChar (inner ℝ (e3ToProd.symm (r * u, polarCoord.symm (r, θ))) ν) : ℂ) := by
      rw [hmul, smul_smul]
      congr 1; field_simp [hr.ne']
    rw [hr_cancel, ← integral_smul]
    refine integral_congr_ae (.of_forall fun u => ?_)
    have he := e3ToProd_symm_apply (r * u) (polarCoord.symm (r, θ))
    have he1 : (e3ToProd.symm (r * u, polarCoord.symm (r, θ))) 1 = r * Real.cos θ := by
      rw [he.2.1, polarCoord_symm_apply]
    have he2 : (e3ToProd.symm (r * u, polarCoord.symm (r, θ))) 2 = r * Real.sin θ := by
      rw [he.2.2, polarCoord_symm_apply]
    have hinner_val : inner ℝ (e3ToProd.symm (r * u, polarCoord.symm (r, θ))) ν =
        (r * u) * ν 0 + (r * Real.cos θ) * ν 1 + (r * Real.sin θ) * ν 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp only [star_trivial, he.1, he1, he2]
      ring
    have hchar_eq : (Real.fourierChar
        (inner ℝ (e3ToProd.symm (r * u, polarCoord.symm (r, θ))) ν) : ℂ) =
        Complex.exp (Complex.I * ((ξ * (r * u) + q * r : ℝ) : ℂ)) := by
      rw [hinner_val, Real.fourierChar_apply]
      congr 1; dsimp only [ξ, e₁, e₂, q]; push_cast; ring
    have hK_val : dirKernel F a₁ a₂ b S χ μ i j
        (e3ToProd.symm (r * u, polarCoord.symm (r, θ))) =
        μ (Real.cos θ) (Real.sin θ) * ((chiMoment F S χ κ / (κ * r ^ 2)) *
          Real.exp (-F * (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) *
          kernelTensorVec (u - κ * r) (Real.cos θ) (Real.sin θ) i *
          kernelTensorVec (u + κ * r) (Real.cos θ) (Real.sin θ) j) := by
      unfold dirKernel dirFactor frozenNormalKernel
      simp only [he.1, he1, he2, hsq, Real.sqrt_sq hr.le,
        (pow_pos hr 2).ne', ↓reduceIte, mul_div_cancel_left₀ _ hr.ne']
      rfl
    dsimp only
    rw [hK_val, hchar_eq, Complex.real_smul]
    dsimp only [G, polarG]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← mul_assoc (μ (Real.cos θ) (Real.sin θ) : ℂ),
      ← Complex.ofReal_mul]
    congr 1
    congr 1
    dsimp only [κ]
    field_simp [hr.ne']
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hpolar_eq,
    polarCoord_target]
  -- Integrability and joint continuity of `G` via extracted helpers
  obtain ⟨hG0_int_θ, M0, a_r_min, a_u_min, hM0_nn, har_min, hau_min, hG0_bound⟩ :=
    polarG_int_and_unif_bound (ξ := ξ) (e₁ := e₁) (e₂ := e₂) hF hκmin hS hbend hχ_cont i j
  set M_unif : ℝ := Mμ * M0
  have hMunif_nn : 0 ≤ M_unif := mul_nonneg hMμ hM0_nn
  have hμθ : ∀ θ : ℝ, |μ (Real.cos θ) (Real.sin θ)| ≤ Mμ :=
    fun θ => hμb _ _ (Real.cos_sq_add_sin_sq θ)
  have hG_int_θ : ∀ θ : ℝ, Integrable (fun p : ℝ × ℝ => G θ p.1 p.2) :=
    fun θ => (hG0_int_θ θ).const_mul _
  have hG_bound_unif : ∀ θ r u : ℝ, ‖G θ r u‖ ≤
      M_unif * (Real.exp (-a_r_min * r ^ 2) * Real.exp (-a_u_min * u ^ 2)) := by
    intro θ r u
    dsimp only [G, M_unif]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul (hμθ θ) (hG0_bound θ r u) (norm_nonneg _) hMμ
  have hG_joint_cont : Continuous (fun q : (ℝ × ℝ) × ℝ => G q.1.2 q.1.1 q.2) :=
    (Complex.continuous_ofReal.comp (hμc.comp (continuous_snd.comp continuous_fst))).mul
      (polarG_joint_cont (F := F) (S := S) (ξ := ξ) (e₁ := e₁) (e₂ := e₂) hκmin hbend hχ_cont i j)
  have hG_u_int : ∀ θ r : ℝ, Integrable (fun u : ℝ => ‖G θ r u‖) volume := by
    intro θ r
    have hslice : Continuous (fun u : ℝ => ((r, θ), u)) :=
      continuous_const.prodMk continuous_id
    have hcont_u := hG_joint_cont.comp hslice
    dsimp only [Function.comp_def] at hcont_u
    have hdom_u : Integrable (fun u : ℝ =>
        M_unif * (Real.exp (-a_r_min * r ^ 2) * Real.exp (-a_u_min * u ^ 2))) volume :=
      ((integrable_exp_neg_mul_sq hau_min).const_mul (Real.exp (-a_r_min * r ^ 2))).const_mul M_unif
    refine hdom_u.mono' hcont_u.norm.aestronglyMeasurable (.of_forall fun u => ?_)
    rw [norm_norm]
    exact hG_bound_unif θ r u
  have hF_polar_int : IntegrableOn (fun p : ℝ × ℝ => ∫ u : ℝ, G p.2 p.1 u)
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume := by
    have hmeas : StronglyMeasurable (fun p : ℝ × ℝ => ∫ u : ℝ, G p.2 p.1 u) :=
      hG_joint_cont.stronglyMeasurable.integral_prod_right
    have hI_u : 0 ≤ ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2) :=
      integral_nonneg fun _ => (Real.exp_pos _).le
    have hdom : IntegrableOn (fun p : ℝ × ℝ =>
        (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) * Real.exp (-a_r_min * p.1 ^ 2))
        (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume := by
      have hr_int : IntegrableOn (fun r : ℝ =>
          (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) * Real.exp (-a_r_min * r ^ 2))
          (Ioi (0 : ℝ)) volume :=
        ((integrable_exp_neg_mul_sq har_min).const_mul _).integrableOn
      have hθ_int : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-Real.pi) Real.pi) volume :=
        integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      simpa only [mul_one] using hr_int.mul_prod hθ_int
    refine hdom.mono' hmeas.aestronglyMeasurable (.of_forall fun ⟨r, θ⟩ => ?_)
    calc ‖∫ u : ℝ, G θ r u‖
        ≤ ∫ u : ℝ, ‖G θ r u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u : ℝ, M_unif * (Real.exp (-a_r_min * r ^ 2) * Real.exp (-a_u_min * u ^ 2)) :=
          integral_mono (hG_u_int θ r)
            (((integrable_exp_neg_mul_sq hau_min).const_mul _).const_mul _) (hG_bound_unif θ r)
      _ = (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) * Real.exp (-a_r_min * r ^ 2) := by
          rw [integral_const_mul, integral_const_mul]; ring
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_symm _ (by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod])]
  -- Step 4: Convert `θ ∈ Ioo (-π) π` to `0..(2π)` by `2π`-periodicity & fold `r < 0` via `θ + π`
  set fθ : ℝ → ℂ := fun θ => ∫ r in Ioi (0 : ℝ), ∫ u : ℝ, G θ r u
  have hfθ_per : Function.Periodic fθ (2 * Real.pi) := by
    intro θ; dsimp only [fθ, G, polarG]
    simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hfθ_pi : ∀ θ : ℝ, fθ (θ + Real.pi) = ∫ r in Iic (0 : ℝ), ∫ u : ℝ, G θ r u := by
    intro θ
    dsimp only [fθ]
    have hneg := integral_comp_neg_Ioi (0 : ℝ) (fun r : ℝ => ∫ u : ℝ, G θ r u)
    rw [neg_zero] at hneg
    rw [← hneg]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    rw [← integral_neg_eq_self (f := fun u : ℝ => G θ (-r) u)]
    refine integral_congr_ae (.of_forall fun u => ?_)
    dsimp only [G, polarG]
    rw [Real.cos_add_pi, Real.sin_add_pi, hμe]
    have hκ : bendForm a₁ a₂ b (-Real.cos θ) (-Real.sin θ) =
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) := by unfold bendForm; ring
    rw [hκ, neg_sq, neg_sq]
    have hv1 : -u - bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * (-r) =
        -(u - bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * r) := by ring
    have hv2 : -u + bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * (-r) =
        -(u + bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * r) := by ring
    have hneg1 : kernelTensorVec (u - bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * r)
        (-Real.cos θ) (-Real.sin θ) i =
        kernelTensorVec (-(u - bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * r))
        (Real.cos θ) (Real.sin θ) i := by
      have := kernelTensorVec_neg (u - bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * r)
        (-Real.cos θ) (-Real.sin θ) i
      simpa [neg_neg] using this.symm
    have hneg2 : kernelTensorVec (u + bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * r)
        (-Real.cos θ) (-Real.sin θ) j =
        kernelTensorVec (-(u + bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * r))
        (Real.cos θ) (Real.sin θ) j := by
      have := kernelTensorVec_neg (u + bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * r)
        (-Real.cos θ) (-Real.sin θ) j
      simpa [neg_neg] using this.symm
    rw [hv1, hv2, ← hneg1, ← hneg2]
    congr 3; push_cast; ring
  have hθ_to_02pi : ∫ θ in Ioo (-Real.pi) Real.pi, fθ θ = ∫ θ in (0 : ℝ)..(2 * Real.pi), fθ θ := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos])]
    have h1 := hfθ_per.intervalIntegral_add_eq (-Real.pi) 0
    rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h1
    exact h1
  have hfθ_int : IntervalIntegrable fθ volume 0 (2 * Real.pi) := by
    have hsm : StronglyMeasurable fθ := by
      have hG_sm : StronglyMeasurable (fun q : (ℝ × ℝ) × ℝ => G q.1.1 q.1.2 q.2) := by
        have hswap : Continuous (fun q : (ℝ × ℝ) × ℝ => ((q.1.2, q.1.1), q.2)) := by fun_prop
        exact (hG_joint_cont.comp hswap).stronglyMeasurable
      exact hG_sm.integral_prod_right.integral_prod_right
    have hbd_c : ∀ θ : ℝ, ‖fθ θ‖ ≤
        (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) * ∫ r : ℝ, Real.exp (-a_r_min * r ^ 2) := by
      intro θ
      calc ‖∫ r in Ioi (0 : ℝ), ∫ u : ℝ, G θ r u‖
          ≤ ∫ r in Ioi (0 : ℝ), ‖∫ u : ℝ, G θ r u‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ r in Ioi (0 : ℝ),
              (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) * Real.exp (-a_r_min * r ^ 2) := by
            refine setIntegral_mono_on (hG_int_θ θ).integral_prod_left.norm.integrableOn
              (((integrable_exp_neg_mul_sq har_min).const_mul _).integrableOn) measurableSet_Ioi
              fun r _ => ?_
            calc ‖∫ u : ℝ, G θ r u‖
                ≤ ∫ u : ℝ, ‖G θ r u‖ := norm_integral_le_integral_norm _
              _ ≤ ∫ u : ℝ, M_unif * (Real.exp (-a_r_min * r ^ 2) * Real.exp (-a_u_min * u ^ 2)) :=
                  integral_mono (hG_u_int θ r)
                    (((integrable_exp_neg_mul_sq hau_min).const_mul _).const_mul _)
                    (hG_bound_unif θ r)
              _ = (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) *
                    Real.exp (-a_r_min * r ^ 2) := by
                  rw [integral_const_mul, integral_const_mul]; ring
        _ ≤ ∫ r : ℝ, (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) *
              Real.exp (-a_r_min * r ^ 2) :=
            setIntegral_le_integral ((integrable_exp_neg_mul_sq har_min).const_mul _)
              (.of_forall fun _ => mul_nonneg (mul_nonneg hMunif_nn
                (integral_nonneg fun _ => (Real.exp_pos _).le)) (Real.exp_pos _).le)
        _ = (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) *
              ∫ r : ℝ, Real.exp (-a_r_min * r ^ 2) :=
            integral_const_mul _ _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    refine (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
      hsm.aestronglyMeasurable (.of_forall hbd_c)
  have hfold : ∫ θ in (0 : ℝ)..(2 * Real.pi), fθ θ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 / 2 : ℂ) * ∫ r : ℝ, ∫ u : ℝ, G θ r u := by
    have hshift_pi : ∫ θ in (0 : ℝ)..(2 * Real.pi), fθ (θ + Real.pi) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), fθ θ := by
      have h1 := intervalIntegral.integral_comp_add_right fθ Real.pi (a := 0) (b := 2 * Real.pi)
      rw [zero_add, add_comm (2 * Real.pi) Real.pi] at h1
      rw [h1, hfθ_per.intervalIntegral_add_eq Real.pi 0, zero_add]
    have hfθ_int_pi : IntervalIntegrable (fun θ => fθ (θ + Real.pi)) volume 0 (2 * Real.pi) := by
      have hsm : StronglyMeasurable (fun θ => fθ (θ + Real.pi)) := by
        have hG_sm : StronglyMeasurable (fun q : (ℝ × ℝ) × ℝ => G (q.1.1 + Real.pi) q.1.2 q.2) := by
          have hswap : Continuous (fun q : (ℝ × ℝ) × ℝ => ((q.1.2, q.1.1 + Real.pi), q.2)) := by
            fun_prop
          exact (hG_joint_cont.comp hswap).stronglyMeasurable
        exact hG_sm.integral_prod_right.integral_prod_right
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
      refine (integrableOn_const
        (C := (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) *
          ∫ r : ℝ, Real.exp (-a_r_min * r ^ 2))
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
        hsm.aestronglyMeasurable (.of_forall fun θ => ?_)
      calc ‖fθ (θ + Real.pi)‖
          ≤ ∫ r in Ioi (0 : ℝ), ‖∫ u : ℝ, G (θ + Real.pi) r u‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ r in Ioi (0 : ℝ),
              (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) * Real.exp (-a_r_min * r ^ 2) := by
            refine setIntegral_mono_on (hG_int_θ (θ + Real.pi)).integral_prod_left.norm.integrableOn
              (((integrable_exp_neg_mul_sq har_min).const_mul _).integrableOn) measurableSet_Ioi
              fun r _ => ?_
            calc ‖∫ u : ℝ, G (θ + Real.pi) r u‖
                ≤ ∫ u : ℝ, ‖G (θ + Real.pi) r u‖ := norm_integral_le_integral_norm _
              _ ≤ ∫ u : ℝ, M_unif * (Real.exp (-a_r_min * r ^ 2) * Real.exp (-a_u_min * u ^ 2)) :=
                  integral_mono (hG_u_int (θ + Real.pi) r)
                    (((integrable_exp_neg_mul_sq hau_min).const_mul _).const_mul _)
                    (hG_bound_unif (θ + Real.pi) r)
              _ = (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) *
                    Real.exp (-a_r_min * r ^ 2) := by
                  rw [integral_const_mul, integral_const_mul]; ring
        _ ≤ ∫ r : ℝ, (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) *
              Real.exp (-a_r_min * r ^ 2) :=
            setIntegral_le_integral ((integrable_exp_neg_mul_sq har_min).const_mul _)
              (.of_forall fun _ => mul_nonneg (mul_nonneg hMunif_nn
                (integral_nonneg fun _ => (Real.exp_pos _).le)) (Real.exp_pos _).le)
        _ = (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) *
              ∫ r : ℝ, Real.exp (-a_r_min * r ^ 2) :=
            integral_const_mul _ _
    have hadd : ∫ θ in (0 : ℝ)..(2 * Real.pi), (fθ (θ + Real.pi) + fθ θ) =
        2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), fθ θ := by
      rw [intervalIntegral.integral_add hfθ_int_pi hfθ_int, hshift_pi]; ring
    have hhalf : ∫ θ in (0 : ℝ)..(2 * Real.pi), fθ θ =
        (1 / 2 : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (fθ (θ + Real.pi) + fθ θ) := by
      rw [hadd]; ring
    rw [hhalf, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    congr 1
    rw [hfθ_pi θ]
    dsimp only [fθ]
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hG_int_θ θ).integral_prod_left.integrableOn
      (hG_int_θ θ).integral_prod_left.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
  change ∫ θ in Ioo (-Real.pi) Real.pi, fθ θ = _
  rw [hθ_to_02pi, hfold]
  -- Step 5: For each `θ`, pull `chiMoment` out and evaluate via `inner_kernel_fourier_1d`!
  unfold scatNormalMatSymθ
  refine intervalIntegral.integral_congr fun θ _ => ?_
  set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
  set q := e₁ * Real.cos θ + e₂ * Real.sin θ
  have hκp : 0 < κ := lt_of_lt_of_le hκmin (hbend θ).1
  have hSle : -S ≤ S := by linarith
  -- Factor `chiMoment F S χ κ` out of `G θ r u`
  set G0 : ℝ → ℝ → ℂ := fun r u =>
    ((Real.exp (-F * (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) *
      kernelTensorVec (u - κ * r) (Real.cos θ) (Real.sin θ) i *
      kernelTensorVec (u + κ * r) (Real.cos θ) (Real.sin θ) j : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((ξ * (r * u) + q * r : ℝ) : ℂ))
  have hfactor_G : (1 / 2 : ℂ) * ∫ r : ℝ, ∫ u : ℝ, G θ r u =
      ((μ (Real.cos θ) (Real.sin θ) * chiMoment F S χ κ : ℝ) : ℂ) *
        (((1 / (2 * κ) : ℝ) : ℂ) * ∫ r : ℝ, ∫ u : ℝ, G0 r u) := by
    have h1 : ∀ r : ℝ, ∫ u : ℝ, G θ r u =
        ((μ (Real.cos θ) (Real.sin θ) * (chiMoment F S χ κ / κ) : ℝ) : ℂ) * ∫ u : ℝ, G0 r u := by
      intro r
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun u => ?_)
      dsimp only [G, polarG, G0, κ, q]
      push_cast
      ring
    simp_rw [h1]
    rw [integral_const_mul, ← mul_assoc, ← mul_assoc]
    congr 1
    push_cast; ring
  rw [hfactor_G]
  -- Evaluate `((1/(2κ)) : ℂ) * ∫ r, ∫ u, G0 r u` by setting `lam = 0` in `inner_kernel_fourier_1d`!
  have h0 := inner_kernel_fourier_1d (F := F) (a₁ := a₁) (a₂ := a₂) (b := b)
    (ξ := ξ) (e₁ := e₁) (e₂ := e₂) (lam := 0) (θ := θ) hF hκp i j
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    Real.exp_zero, one_mul, mul_one] at h0
  dsimp only [G0, κ, q] at h0 ⊢
  rw [h0, scatChiWeight_eq_chiMoment]
  have hcoeff : ((μ (Real.cos θ) (Real.sin θ) *
      chiMoment F S χ (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) : ℝ) : ℂ) *
      ((Real.pi / (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖) *
        Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
          (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2)) : ℝ) : ℂ) =
      ((μ (Real.cos θ) (Real.sin θ) * (Real.pi / bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) *
        chiMoment F S χ (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))) : ℝ) : ℂ) *
      ((1 / ‖zParam F ξ‖ *
        Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
          (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    field_simp [hκp.ne', (norm_zParam_pos hF ξ).ne']
  rw [← mul_assoc, ← mul_assoc, hcoeff, ← Complex.ofReal_mul]
  congr 3
  ring


/-! ## W3c-2b: a bounded angular weight is dominated by the unweighted diagonal -/

/-- The nonnegative angular density `w(κ(θ)) · ‖z‖⁻¹ · e^{-F q² / (2 κ ‖z‖²)}` of the symbol. -/
def angDens (F a₁ a₂ b ξ e₁ e₂ : ℝ) (wθ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  wθ θ * (1 / ‖zParam F ξ‖) *
    Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
      (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2))

/-- A diagonal entry of the angular-weight symbol is the real integral `∫ D ‖v_k‖²`. -/
theorem scatNormalMatSymθ_diag (F a₁ a₂ b ξ e₁ e₂ : ℝ) (wθ : ℝ → ℝ) (k : Fin 6) :
    scatNormalMatSymθ F a₁ a₂ b ξ e₁ e₂ wθ k k =
      ((∫ θ in (0 : ℝ)..(2 * Real.pi),
        angDens F a₁ a₂ b ξ e₁ e₂ wθ θ * ‖rayVec F a₁ a₂ b ξ e₁ e₂ θ k‖ ^ 2 : ℝ) : ℂ) := by
  rw [← intervalIntegral.integral_ofReal]
  unfold scatNormalMatSymθ angDens
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [mul_assoc _ (starRingEnd ℂ _), Complex.conj_mul']
  push_cast
  ring

/-- **W3c-2b (domination).** For a nonnegative continuous bend weight `w` and a continuous angular
multiplier `m` with `|m| ≤ M`, every entry of the symbol with angular weight `m · (w ∘ κ)` is at
most `M` times the mean of two diagonal entries of the unweighted symbol:
`‖a^{m}_{ij}‖ ≤ M (Re a_{ii} + Re a_{jj}) / 2`. -/
theorem norm_scatNormalMatSymθ_mul_le {F κ_min a₁ a₂ b ξ e₁ e₂ : ℝ} (hF : 0 < F)
    (hκmin : 0 < κ_min) (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))
    {w : ℝ → ℝ}
    (hw_cont : Continuous (fun θ : ℝ => w (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))))
    (hw0 : ∀ θ : ℝ, 0 ≤ w (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)))
    {m : ℝ → ℝ} {M : ℝ} (hmc : Continuous m) (hm : ∀ θ, |m θ| ≤ M) (i j : Fin 6) :
    ‖scatNormalMatSymθ F a₁ a₂ b ξ e₁ e₂
        (fun θ => m θ * w (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))) i j‖ ≤
      M * ((scatNormalMatSym F a₁ a₂ b ξ e₁ e₂ w i i).re +
        (scatNormalMatSym F a₁ a₂ b ξ e₁ e₂ w j j).re) / 2 := by
  set wk : ℝ → ℝ := fun θ => w (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) with hwk
  set D : ℝ → ℝ := angDens F a₁ a₂ b ξ e₁ e₂ wk with hD
  set v : ℝ → Fin 6 → ℂ := fun θ => rayVec F a₁ a₂ b ξ e₁ e₂ θ with hv
  have hD0 : ∀ θ, 0 ≤ D θ := fun θ =>
    mul_nonneg (mul_nonneg (hw0 θ) (by positivity)) (Real.exp_pos _).le
  have hg := fun k l => continuous_scatNormalMat_integrand (ξ := ξ) (e₁ := e₁) (e₂ := e₂) hF
    hκmin hbend hw_cont k l
  have hgD : ∀ k l, (fun θ : ℝ => ((w (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) *
      (1 / ‖zParam F ξ‖) * Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
        (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2)) : ℝ) : ℂ) *
      starRingEnd ℂ (rayVec F a₁ a₂ b ξ e₁ e₂ θ k) * rayVec F a₁ a₂ b ξ e₁ e₂ θ l) =
      fun θ => ((D θ : ℝ) : ℂ) * starRingEnd ℂ (v θ k) * v θ l := fun k l => rfl
  have hf_eq : (fun θ : ℝ => (((m θ * wk θ) * (1 / ‖zParam F ξ‖) *
      Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
        (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2)) : ℝ) : ℂ) *
      starRingEnd ℂ (v θ i) * v θ j) =
      fun θ => (m θ : ℂ) * (((D θ : ℝ) : ℂ) * starRingEnd ℂ (v θ i) * v θ j) := by
    funext θ; simp only [hD, angDens]; push_cast; ring
  have hfc : Continuous fun θ : ℝ =>
      (m θ : ℂ) * (((D θ : ℝ) : ℂ) * starRingEnd ℂ (v θ i) * v θ j) :=
    (Complex.continuous_ofReal.comp hmc).mul (by rw [← hgD]; exact hg i j)
  have hnk : ∀ k, Continuous fun θ : ℝ => D θ * ‖v θ k‖ ^ 2 := fun k => by
    have := (by rw [← hgD]; exact hg k k :
      Continuous fun θ : ℝ => ((D θ : ℝ) : ℂ) * starRingEnd ℂ (v θ k) * v θ k).norm
    refine this.congr fun θ => ?_
    rw [mul_assoc, Complex.conj_mul', norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hD0 θ)]
    rw [Complex.norm_pow, Complex.norm_real, norm_norm]
  have h2π : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hdiag : ∀ k, (scatNormalMatSym F a₁ a₂ b ξ e₁ e₂ w k k).re =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), D θ * ‖v θ k‖ ^ 2 := fun k => by
    rw [scatNormalMatSym_eq_θ, scatNormalMatSymθ_diag, Complex.ofReal_re]
  unfold scatNormalMatSymθ
  rw [hf_eq, hdiag i, hdiag j]
  calc ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          (m θ : ℂ) * (((D θ : ℝ) : ℂ) * starRingEnd ℂ (v θ i) * v θ j)‖
      ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖(m θ : ℂ) * (((D θ : ℝ) : ℂ) * starRingEnd ℂ (v θ i) * v θ j)‖ :=
        intervalIntegral.norm_integral_le_integral_norm h2π
    _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), M * (D θ * ‖v θ i‖ ^ 2 + D θ * ‖v θ j‖ ^ 2) / 2 := by
        refine intervalIntegral.integral_mono_on h2π (hfc.norm.intervalIntegrable _ _)
          ((((hnk i).add (hnk j)).const_mul M).div_const 2 |>.intervalIntegrable _ _)
          fun θ _ => ?_
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg (hD0 θ), Complex.norm_conj]
        have hmθ := hm θ
        have hD := hD0 θ
        have ha := norm_nonneg (v θ i)
        have hb := norm_nonneg (v θ j)
        have hM : 0 ≤ M := (abs_nonneg _).trans hmθ
        have hab : ‖v θ i‖ * ‖v θ j‖ ≤ (‖v θ i‖ ^ 2 + ‖v θ j‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖v θ i‖ - ‖v θ j‖)]
        calc |m θ| * (D θ * ‖v θ i‖ * ‖v θ j‖) ≤ M * (D θ * ((‖v θ i‖ ^ 2 + ‖v θ j‖ ^ 2) / 2)) := by
              rw [mul_assoc (D θ)]
              exact mul_le_mul hmθ (mul_le_mul_of_nonneg_left hab hD) (by positivity) hM
          _ = M * (D θ * ‖v θ i‖ ^ 2 + D θ * ‖v θ j‖ ^ 2) / 2 := by ring
    _ = M * ((∫ θ in (0 : ℝ)..(2 * Real.pi), D θ * ‖v θ i‖ ^ 2) +
          ∫ θ in (0 : ℝ)..(2 * Real.pi), D θ * ‖v θ j‖ ^ 2) / 2 := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add ((hnk i).intervalIntegrable _ _)
            ((hnk j).intervalIntegrable _ _)]

/-- The bend weight `w_χ ∘ κ` is continuous in `θ` and nonnegative. -/
theorem scatChiWeight_bend_cont_nonneg {F κ_min κ_max a₁ a₂ b S : ℝ} (hF : 0 < F)
    (hκmin : 0 < κ_min) (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) :
    Continuous (fun θ : ℝ => scatChiWeight F S χ (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))) ∧
      ∀ θ : ℝ, 0 ≤ scatChiWeight F S χ (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) := by
  have hbc : Continuous (fun θ : ℝ => bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) := by
    unfold bendForm; fun_prop
  have hne : ∀ θ : ℝ, bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≠ 0 :=
    fun θ => (lt_of_lt_of_le hκmin (hbend θ).1).ne'
  have hchi_c : Continuous (fun θ : ℝ => chiMoment F S χ
      (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))) := by
    have h2ne : ∀ p : ℝ × ℝ, 2 * bendForm a₁ a₂ b (Real.cos p.1) (Real.sin p.1) ≠ 0 :=
      fun p => mul_ne_zero two_ne_zero (hne p.1)
    have hjoint : Continuous (fun p : ℝ × ℝ =>
        χ p.2 ^ 2 *
          Real.exp (F * p.2 ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos p.1) (Real.sin p.1)))) :=
      ((hχ_cont.comp continuous_snd).pow 2).mul (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_snd.pow 2)).div
          (continuous_const.mul (hbc.comp continuous_fst)) h2ne))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint (-S) S
  refine ⟨?_, fun θ => ?_⟩
  · simp_rw [scatChiWeight_eq_chiMoment]
    exact (continuous_const.div hbc hne).mul hchi_c
  · rw [scatChiWeight_eq_chiMoment]
    exact mul_nonneg (div_nonneg Real.pi_pos.le (lt_of_lt_of_le hκmin (hbend θ).1).le)
      (chiMoment_bounds hF hκmin hS (hbend θ).1 (hbend θ).2 hχ_cont).1

/-- **W3c-2, the order `-1` bound.** With the exact cut-off weight `w_χ` and a continuous
angular multiplier `|m| ≤ M`, every entry of the weighted frozen symbol is at most
`M · C / ⟨ζ⟩`, `⟨ζ⟩ = √(F² + ξ² + |η|²)`, with `C` uniform over the admissible bends. With
`fourier_dirKernel` this is the symbol of the direction-weighted frozen kernel
(`m(θ) = μ(cos θ, sin θ)`). -/
theorem norm_scatNormalMatSymθ_chi_le {F κ_min κ_max S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hκle : κ_min ≤ κ_max) (hS : 0 < S) {χ : ℝ → ℝ} (hχ : Continuous χ) :
    ∃ C > 0, ∀ (a₁ a₂ b ξ e₁ e₂ : ℝ),
      (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      ∀ {m : ℝ → ℝ} {M : ℝ}, Continuous m → (∀ θ, |m θ| ≤ M) → ∀ i j : Fin 6,
        ‖scatNormalMatSymθ F a₁ a₂ b ξ e₁ e₂
            (fun θ => m θ * scatChiWeight F S χ (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)))
            i j‖ ≤ M * (C / Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2)) := by
  obtain ⟨C, hC, h⟩ := scatNormalOpSym_upper_bound hF hκmin hκle hS hχ
  refine ⟨C, hC, fun a₁ a₂ b ξ e₁ e₂ hbend m M hmc hm i j => ?_⟩
  have hM : 0 ≤ M := (abs_nonneg _).trans (hm 0)
  obtain ⟨hwc, hw0⟩ := scatChiWeight_bend_cont_nonneg hF hκmin hS hbend hχ
  have hpos : 0 ≤ C / Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2) := by positivity
  have hdiag : ∀ k : Fin 6, (scatNormalMatSym F a₁ a₂ b ξ e₁ e₂ (scatChiWeight F S χ) k k).re ≤
      C / Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2) := by
    intro k
    have hu := h a₁ a₂ b ξ e₁ e₂ hbend (Pi.single k 1)
    have h1 : normSq6 (Pi.single k (1 : ℂ)) = 1 := by
      fin_cases k <;> simp [normSq6]
    have hj : scatNormalOpSym F a₁ a₂ b ξ e₁ e₂ (scatChiWeight F S χ) (Pi.single k 1) k =
        scatNormalMatSym F a₁ a₂ b ξ e₁ e₂ (scatChiWeight F S χ) k k := by
      simp [scatNormalOpSym, Pi.single_apply]
    set A := scatNormalOpSym F a₁ a₂ b ξ e₁ e₂ (scatChiWeight F S χ) (Pi.single k 1)
    have hle : ‖A k‖ ^ 2 ≤ normSq6 A := by
      unfold normSq6
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        nlinarith [sq_nonneg ‖A 0‖, sq_nonneg ‖A 1‖, sq_nonneg ‖A 2‖, sq_nonneg ‖A 3‖,
          sq_nonneg ‖A 4‖, sq_nonneg ‖A 5‖]
    rw [h1, mul_one] at hu
    rw [← hj]
    exact (Complex.re_le_norm _).trans
      ((pow_le_pow_iff_left₀ (norm_nonneg _) hpos two_ne_zero).1 (hle.trans hu))
  refine (norm_scatNormalMatSymθ_mul_le hF hκmin (fun θ => (hbend θ).1) hwc hw0 hmc hm i j).trans ?_
  have := add_le_add (hdiag i) (hdiag j)
  nlinarith

/-! ## W3c-2c: the Loewner form of the domination (review point 2 of `REVIEW_W3C2.md`) -/

/-- The symbol operator `u ↦ a^{wθ}(ζ) u` with an angular weight. -/
def scatNormalOpSymθ (F a₁ a₂ b ξ e₁ e₂ : ℝ) (wθ : ℝ → ℝ) (u : Fin 6 → ℂ) : Fin 6 → ℂ :=
  fun i => ∑ j : Fin 6, scatNormalMatSymθ F a₁ a₂ b ξ e₁ e₂ wθ i j * u j

/-- Its quadratic form `∫ wθ · ‖z‖⁻¹ e^{…} ‖v(θ) · u‖²`. -/
def scatNormalQuadθ (F a₁ a₂ b ξ e₁ e₂ : ℝ) (wθ : ℝ → ℝ) (u : Fin 6 → ℂ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    angDens F a₁ a₂ b ξ e₁ e₂ wθ θ * ‖rayEval F a₁ a₂ b ξ e₁ e₂ θ u‖ ^ 2

theorem scatNormalOpSym_eq_θ (F a₁ a₂ b ξ e₁ e₂ : ℝ) (w : ℝ → ℝ) (u : Fin 6 → ℂ) :
    scatNormalOpSym F a₁ a₂ b ξ e₁ e₂ w u =
      scatNormalOpSymθ F a₁ a₂ b ξ e₁ e₂
        (fun θ => w (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))) u := rfl

theorem continuous_scatNormalMatθ_integrand {F κ_min a₁ a₂ b ξ e₁ e₂ : ℝ}
    (hF : 0 < F) (hκmin : 0 < κ_min)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))
    {wθ : ℝ → ℝ} (hw_cont : Continuous wθ)
    (i j : Fin 6) :
    Continuous (fun θ : ℝ =>
      ((wθ θ *
        (1 / ‖zParam F ξ‖) *
        Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
          (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2)) : ℝ) : ℂ) *
        starRingEnd ℂ (rayVec F a₁ a₂ b ξ e₁ e₂ θ i) * rayVec F a₁ a₂ b ξ e₁ e₂ θ j) := by
  have hzp : 0 < ‖zParam F ξ‖ := norm_zParam_pos hF ξ
  have hbc : Continuous (fun θ : ℝ => bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) := by
    unfold bendForm; fun_prop
  have hbne : ∀ θ : ℝ, 2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2 ≠ 0 :=
    fun θ => (mul_pos (mul_pos two_pos (lt_of_lt_of_le hκmin (hbend θ))) (sq_pos_of_pos hzp)).ne'
  have hwt : Continuous (fun θ : ℝ =>
      wθ θ * (1 / ‖zParam F ξ‖) *
        Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
          (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2))) :=
    (hw_cont.mul continuous_const).mul (Real.continuous_exp.comp
      ((continuous_const.mul ((continuous_const.mul Real.continuous_cos
        |>.add (continuous_const.mul Real.continuous_sin)).pow 2)).neg.div
        ((continuous_const.mul hbc).mul continuous_const) hbne))
  have hray : ∀ k : Fin 6, Continuous (fun θ : ℝ => rayVec F a₁ a₂ b ξ e₁ e₂ θ k) := fun k => by
    fin_cases k <;> (unfold rayVec bendForm; dsimp only; fun_prop)
  exact ((Complex.continuous_ofReal.comp hwt).mul (Complex.continuous_conj.comp (hray i))).mul
    (hray j)


/-- The quadratic form identity with an angular weight (copy of `inner6_scatNormalOpSym_self`):
`⟨u, a^{wθ}(ζ) u⟩ = ∫ D_{wθ} ‖v · u‖²`. -/
theorem inner6_scatNormalOpSymθ_self {F κ_min a₁ a₂ b ξ e₁ e₂ : ℝ}
    (hF : 0 < F) (hκmin : 0 < κ_min)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))
    {wθ : ℝ → ℝ} (hw_cont : Continuous wθ)
    (u : Fin 6 → ℂ) :
    inner6 u (scatNormalOpSymθ F a₁ a₂ b ξ e₁ e₂ wθ u) =
      ((scatNormalQuadθ F a₁ a₂ b ξ e₁ e₂ wθ u : ℝ) : ℂ) := by
  have hint : ∀ i j : Fin 6, IntervalIntegrable (fun θ : ℝ =>
      ((wθ θ * (1 / ‖zParam F ξ‖) *
        Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
          (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2)) : ℝ) : ℂ) *
        starRingEnd ℂ (rayVec F a₁ a₂ b ξ e₁ e₂ θ i) * rayVec F a₁ a₂ b ξ e₁ e₂ θ j)
      volume 0 (2 * Real.pi) := fun i j =>
    (continuous_scatNormalMatθ_integrand hF hκmin hbend hw_cont i j).intervalIntegrable _ _
  have h1 : inner6 u (scatNormalOpSymθ F a₁ a₂ b ξ e₁ e₂ wθ u) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∑ i : Fin 6, ∑ j : Fin 6,
          starRingEnd ℂ (u i) *
            (((wθ θ * (1 / ‖zParam F ξ‖) *
              Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
                (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2)) : ℝ) : ℂ) *
              starRingEnd ℂ (rayVec F a₁ a₂ b ξ e₁ e₂ θ i) * rayVec F a₁ a₂ b ξ e₁ e₂ θ j) *
            u j := by
    unfold inner6 scatNormalOpSymθ scatNormalMatSymθ
    have hterm_int : ∀ i j : Fin 6, IntegrableOn (fun θ : ℝ =>
        starRingEnd ℂ (u i) *
          (((wθ θ * (1 / ‖zParam F ξ‖) *
            Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
              (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2)) : ℝ) : ℂ) *
            starRingEnd ℂ (rayVec F a₁ a₂ b ξ e₁ e₂ θ i) * rayVec F a₁ a₂ b ξ e₁ e₂ θ j) *
          u j) (Set.Ioc 0 (2 * Real.pi)) volume := fun i j => by
      have h0 := (((hint i j).1.const_mul (starRingEnd ℂ (u i))).mul_const (u j))
      refine h0.congr (.of_forall fun θ => ?_); ring
    have hinner : ∀ i : Fin 6,
        starRingEnd ℂ (u i) * ∑ j : Fin 6, (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((wθ θ * (1 / ‖zParam F ξ‖) *
            Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
              (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2)) : ℝ) : ℂ) *
            starRingEnd ℂ (rayVec F a₁ a₂ b ξ e₁ e₂ θ i) * rayVec F a₁ a₂ b ξ e₁ e₂ θ j) * u j =
        ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∑ j : Fin 6,
          starRingEnd ℂ (u i) *
            (((wθ θ * (1 / ‖zParam F ξ‖) *
              Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
                (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2)) : ℝ) : ℂ) *
              starRingEnd ℂ (rayVec F a₁ a₂ b ξ e₁ e₂ θ i) * rayVec F a₁ a₂ b ξ e₁ e₂ θ j) *
            u j := by
      intro i
      rw [Finset.mul_sum, integral_sum_fin6 fun j => hterm_int i j]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        ← integral_mul_const, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_; ring
    simp_rw [hinner]
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      ← integral_sum_fin6 fun i => integrable_sum_fin6 fun j => hterm_int i j]
  rw [h1]
  unfold scatNormalQuadθ angDens
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hfac :
      (∑ i : Fin 6, ∑ j : Fin 6,
        starRingEnd ℂ (u i) *
          (((wθ θ * (1 / ‖zParam F ξ‖) *
            Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
              (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2)) : ℝ) : ℂ) *
            starRingEnd ℂ (rayVec F a₁ a₂ b ξ e₁ e₂ θ i) * rayVec F a₁ a₂ b ξ e₁ e₂ θ j) *
          u j) =
      ((wθ θ * (1 / ‖zParam F ξ‖) *
        Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
          (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2)) : ℝ) : ℂ) *
        (starRingEnd ℂ (rayEval F a₁ a₂ b ξ e₁ e₂ θ u) * rayEval F a₁ a₂ b ξ e₁ e₂ θ u) := by
    unfold rayEval
    simp only [Fin.sum_univ_six, map_add, map_mul]
    ring
  rw [hfac, Complex.conj_mul']
  push_cast
  ring

/-- **W3c-2c (Loewner domination).** For a nonnegative continuous bend weight `w` and a
continuous angular multiplier `|m| ≤ M`, the weighted symbol is dominated in quadratic form by `M`
times the unweighted one: `|⟨u, a^{m·w}(ζ) u⟩| ≤ M ⟨u, a^{w}(ζ) u⟩` for every `u ∈ ℂ⁶`. -/
theorem norm_inner6_scatNormalOpSymθ_mul_le {F κ_min a₁ a₂ b ξ e₁ e₂ : ℝ} (hF : 0 < F)
    (hκmin : 0 < κ_min) (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))
    {w : ℝ → ℝ}
    (hw_cont : Continuous (fun θ : ℝ => w (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))))
    (hw0 : ∀ θ : ℝ, 0 ≤ w (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)))
    {m : ℝ → ℝ} {M : ℝ} (hmc : Continuous m) (hm : ∀ θ, |m θ| ≤ M) (u : Fin 6 → ℂ) :
    ‖inner6 u (scatNormalOpSymθ F a₁ a₂ b ξ e₁ e₂
        (fun θ => m θ * w (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))) u)‖ ≤
      M * (inner6 u (scatNormalOpSym F a₁ a₂ b ξ e₁ e₂ w u)).re := by
  have hmw : Continuous fun θ : ℝ => m θ * w (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) :=
    hmc.mul hw_cont
  rw [scatNormalOpSym_eq_θ, inner6_scatNormalOpSymθ_self hF hκmin hbend hmw,
    inner6_scatNormalOpSymθ_self hF hκmin hbend hw_cont, Complex.norm_real, Complex.ofReal_re,
    Real.norm_eq_abs]
  set wk : ℝ → ℝ := fun θ => w (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))
  set R : ℝ → ℝ := fun θ => ‖rayEval F a₁ a₂ b ξ e₁ e₂ θ u‖ ^ 2
  have hR : Continuous R := by
    have hray : ∀ k : Fin 6, Continuous (fun θ : ℝ => rayVec F a₁ a₂ b ξ e₁ e₂ θ k) :=
      fun k => by fin_cases k <;> (unfold rayVec bendForm; dsimp only; fun_prop)
    have : Continuous fun θ => rayEval F a₁ a₂ b ξ e₁ e₂ θ u := by
      unfold rayEval; dsimp only
      fun_prop
    exact this.norm.pow 2
  have hDc : ∀ wθ : ℝ → ℝ, Continuous wθ → Continuous (angDens F a₁ a₂ b ξ e₁ e₂ wθ) := by
    intro wθ hc
    have hzp : 0 < ‖zParam F ξ‖ := norm_zParam_pos hF ξ
    have hbc : Continuous (fun θ : ℝ => bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) := by
      unfold bendForm; fun_prop
    have hbne : ∀ θ : ℝ, 2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2 ≠ 0 :=
      fun θ => (mul_pos (mul_pos two_pos (lt_of_lt_of_le hκmin (hbend θ)))
        (sq_pos_of_pos hzp)).ne'
    unfold angDens
    exact (hc.mul continuous_const).mul (Real.continuous_exp.comp
      ((by fun_prop : Continuous fun θ : ℝ =>
        -(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2)).div
        ((continuous_const.mul hbc).mul continuous_const) hbne))
  have h2π : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hD0 : ∀ θ, 0 ≤ angDens F a₁ a₂ b ξ e₁ e₂ wk θ := fun θ =>
    mul_nonneg (mul_nonneg (hw0 θ) (by positivity)) (Real.exp_pos _).le
  have hc1 := ((hDc _ hmw).mul hR)
  have hc2 := ((hDc _ hw_cont).mul hR)
  unfold scatNormalQuadθ
  calc |∫ θ in (0 : ℝ)..(2 * Real.pi),
          angDens F a₁ a₂ b ξ e₁ e₂ (fun θ => m θ * wk θ) θ * R θ|
      ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
          |angDens F a₁ a₂ b ξ e₁ e₂ (fun θ => m θ * wk θ) θ * R θ| :=
        intervalIntegral.abs_integral_le_integral_abs h2π
    _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), M * (angDens F a₁ a₂ b ξ e₁ e₂ wk θ * R θ) := by
        refine intervalIntegral.integral_mono_on h2π (hc1.abs.intervalIntegrable _ _)
          ((hc2.const_mul M).intervalIntegrable _ _) fun θ _ => ?_
        have he : angDens F a₁ a₂ b ξ e₁ e₂ (fun θ => m θ * wk θ) θ * R θ =
            m θ * (angDens F a₁ a₂ b ξ e₁ e₂ wk θ * R θ) := by
          simp only [angDens]; ring
        rw [he, abs_mul, abs_of_nonneg (mul_nonneg (hD0 θ) (by positivity))]
        exact mul_le_mul_of_nonneg_right (hm θ) (mul_nonneg (hD0 θ) (by positivity))
    _ = M * ∫ θ in (0 : ℝ)..(2 * Real.pi), angDens F a₁ a₂ b ξ e₁ e₂ wk θ * R θ :=
        intervalIntegral.integral_const_mul _ _

/-! ## The instance `μ ≡ 1` is the unweighted transform -/

theorem dirKernel_one (F a₁ a₂ b S : ℝ) (χ : ℝ → ℝ) (i j : Fin 6) :
    dirKernel F a₁ a₂ b S χ (fun _ _ => 1) i j = frozenNormalKernel F a₁ a₂ b S χ i j := by
  funext Δ
  unfold dirKernel dirFactor
  split_ifs with h
  · simp [frozenNormalKernel, h]
  · rw [one_mul]

/-- **`μ ≡ 1` recovers `fourier_frozenNormalKernel`**: the weighted theorem at the trivial weight
is the unweighted Fourier transform with the exact `scatChiWeight`. -/
theorem fourier_dirKernel_one
    {F κ_min κ_max a₁ a₂ b S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) (i j : Fin 6) (ν : E3) :
    ∫ Δ : E3,
      ((frozenNormalKernel F a₁ a₂ b S χ i j Δ : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ Δ ν) : ℂ) =
      scatNormalMatSym F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
        (scatChiWeight F S χ) i j := by
  have h := fourier_dirKernel (μ := fun _ _ => 1) (Mμ := 1) hF hκmin hS hbend hχ_cont
    measurable_const zero_le_one (fun _ _ _ => by simp) continuous_const (fun _ _ => rfl) i j ν
  rw [dirKernel_one] at h
  rw [h, scatNormalMatSym_eq_θ]
  simp only [one_mul]

/-- Binding check (review point 3 of `REVIEW_W3C2.md`): `fourier_dirKernel_one` has exactly the
type of `fourier_frozenNormalKernel`. -/
example : @fourier_dirKernel_one = @fourier_frozenNormalKernel := rfl

end MathlibExt.Analysis.Scattering.WeightedFrozenSymbol3D
