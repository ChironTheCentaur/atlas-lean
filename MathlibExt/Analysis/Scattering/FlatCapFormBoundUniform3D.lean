/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FlatCapFormBound3D

/-!
# The flat cap form bound, uniform in the cap depth, and its vector dual form (BR-12j-END, E3 + E2)

`FlatCapFormBound3D.exists_capForm_lower` gives `κ N_h(F) ≤ h⁻³ Q_h(F)` on one lens cap, with `κ`
chosen after the cap depth `η`. An absorption argument picks the error size `A = κ / 2` first, then
`η` (small enough for the error bound), then `h`, so it needs `κ` independent of `η`. This file
proves that version, and the vector dual form that #1600's `VecLensCapCoercivity` asks for.

## Main results

* `exists_even_cutoff_smooth`, `exists_cutoff_symbol_smooth`: the cut-off of `FlatCapSymbol3D`
  is `C^∞`. The original statements export continuity only; the slope cut-off of the
  normalized-weight error bound (`SlopeCut`) needs `C²`. #1615's `slopeCut_of_gaussProfile`
  (`ThinCapCoercivity3D`) gets `SlopeCut` another way; these copies avoid importing it.
* `exists_kernel_lower_unif`: `exists_kernel_lower` with `κ` chosen before the centre `x₀`, the
  frame `O`, the cap depth `η`, the chart height `c` and the lens bound. #1615's
  `ThinCapCoercivity3D.exists_kernel_lower_unif` is uniform in `c` only; it reaches thinner caps
  through `lensCap_mono` instead.
* `exists_capForm_lower_unif`: the flat form bound with `S`, `ψ` and `κ` chosen once for all
  depths `η ≤ η₀` and all inner chord radii `r₀ < r - η`; only `h₀` depends on `η` and `r₀`.
* `exists_vec_cap_duality`: #1607's duality summed over the three components of a vector field.
* `vec_dual_of_primal`: the primal bound `κ Σᵢ N_h(Fᵢ) ≤ h⁻³ Q` and the vector duality give
  `κ/(3K) · h · (∫ e^{D/h} ⟪F, φ⟫)² ≤ ‖φ‖²_{H¹} Q`, the shape of `VecLensCapCoercivity` with
  `k = 1`.

## What is not proved

Nothing about a non-flat weight: the error bound of the weighted form is elsewhere. The proofs of
the first three results are those of `FlatCapSymbol3D` and `FlatCapFormBound3D`, with the order of
the quantifiers changed (and smoothness of the cut-off recorded); no new estimate is made.

## References

No mathematical novelty is claimed (Uhlmann–Vasy, Invent. Math. 205 (2016); Vasy,
arXiv:2012.14307).
-/

open MeasureTheory Set Filter Real SchwartzMap
open scoped Topology ENNReal ComplexConjugate FourierTransform SchwartzMap ContDiff LineDeriv
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.LaunchFormL2Localization3D
open MathlibExt.Analysis.Scattering.FrozenLaunchCoercivityH1Dual3D
open MathlibExt.Analysis.Scattering.FlatCapLineForm3D
open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open MathlibExt.Analysis.Scattering.FlatCapSymbol3D
open MathlibExt.Analysis.Scattering.FlatCapCoercivity3D
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
open MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D
open MathlibExt.Analysis.Scattering.GlobalCapDuality3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.FlatCapFormBound3D

@[expose] public section

namespace MathlibExt.Analysis.Scattering.FlatCapFormBoundUniform3D

noncomputable section

/-! ## The cut-off is smooth -/

/-- `FlatCapSymbol3D.exists_even_cutoff`, recording that the cut-off is `C^∞`. One constant serves
the complements of the dilates of a fixed even bump, to third order. -/
theorem exists_even_cutoff_smooth : ∃ L : ℝ, 0 ≤ L ∧ ∀ S : ℝ, 1 ≤ S → ∃ ψ θ₁ θ₂ θ₃ : ℝ → ℝ,
    ContDiff ℝ ∞ ψ ∧ Continuous ψ ∧ (∀ l, ψ (-l) = ψ l) ∧ (∀ l, 0 ≤ ψ l ∧ ψ l ≤ 1) ∧
    (∀ l, 2 * S ≤ |l| → ψ l = 0) ∧
    GaussProfile (3000 * L * Real.exp (-(S ^ 2 / 8)))
      (fun l => (1 - ψ l) * Real.exp (-l ^ 2)) θ₁ θ₂ θ₃ := by
  let B : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hB : ContDiff ℝ ∞ B := B.contDiff
  have hB1 : ContDiff ℝ ∞ (deriv B) := (contDiff_infty_iff_deriv.1 hB).2
  have hB2 : ContDiff ℝ ∞ (deriv (deriv B)) := (contDiff_infty_iff_deriv.1 hB1).2
  have hB3 : ContDiff ℝ ∞ (deriv (deriv (deriv B))) := (contDiff_infty_iff_deriv.1 hB2).2
  obtain ⟨M₁, h1⟩ := B.hasCompactSupport.deriv.exists_bound_of_continuous hB1.continuous
  obtain ⟨M₂, h2⟩ := B.hasCompactSupport.deriv.deriv.exists_bound_of_continuous hB2.continuous
  obtain ⟨M₃, h3⟩ :=
    B.hasCompactSupport.deriv.deriv.deriv.exists_bound_of_continuous hB3.continuous
  set L := max 1 (max M₁ (max M₂ M₃)) with hL
  have hL1 : 1 ≤ L := le_max_left _ _
  have l1 : M₁ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have l2 : M₂ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have l3 : M₃ ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨L, by linarith, fun S hS => ⟨fun l => B (S⁻¹ * l), ?_⟩⟩
  have hS0 : 0 < S := by linarith
  have hi0 : 0 ≤ S⁻¹ := by positivity
  have hi1 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hS
  have hl : ∀ l : ℝ, HasDerivAt (fun l : ℝ => S⁻¹ * l) S⁻¹ l := fun l => by
    simpa using (hasDerivAt_id l).const_mul S⁻¹
  have dB : ∀ {F : ℝ → ℝ}, ContDiff ℝ ∞ F → ∀ l,
      HasDerivAt (fun l => F (S⁻¹ * l)) (S⁻¹ * deriv F (S⁻¹ * l)) l := fun hF l => by
    have h := ((hF.differentiable (by simp)) (S⁻¹ * l)).hasDerivAt.comp l (hl l)
    exact h.congr_deriv (by ring)
  have habs : ∀ l, |S⁻¹ * l| = S⁻¹ * |l| := fun l => by rw [abs_mul, abs_of_nonneg hi0]
  have hone : ∀ l, |l| ≤ S → B (S⁻¹ * l) = 1 := fun l hl => by
    refine B.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, habs]
    change S⁻¹ * |l| ≤ 1
    rw [inv_mul_le_iff₀ hS0]; linarith
  have shr : ∀ x : ℝ, |S⁻¹ * x| ≤ |x| := fun x => by
    rw [habs]; exact mul_le_of_le_one_left (abs_nonneg _) hi1
  have hev : ∀ l, |l| < S → (fun l => B (S⁻¹ * l)) =ᶠ[𝓝 l] fun _ => 1 := fun l hl => by
    filter_upwards [(continuous_abs.isOpen_preimage _ isOpen_Iio).mem_nhds hl] with x hx
    exact hone x (le_of_lt hx)
  have D1 := dB hB
  have D2 : ∀ l, HasDerivAt (fun l => S⁻¹ * deriv B (S⁻¹ * l))
      (S⁻¹ * (S⁻¹ * deriv (deriv B) (S⁻¹ * l))) l := fun l => (dB hB1 l).const_mul _
  have D3 : ∀ l, HasDerivAt (fun l => S⁻¹ * (S⁻¹ * deriv (deriv B) (S⁻¹ * l)))
      (S⁻¹ * (S⁻¹ * (S⁻¹ * deriv (deriv (deriv B)) (S⁻¹ * l)))) l :=
    fun l => ((dB hB2 l).const_mul _).const_mul _
  have z1 : ∀ l, |l| < S → S⁻¹ * deriv B (S⁻¹ * l) = 0 := fun l hl => by
    rw [← (D1 l).deriv, (hev l hl).deriv_eq, deriv_const]
  have z2 : ∀ l, |l| < S → S⁻¹ * (S⁻¹ * deriv (deriv B) (S⁻¹ * l)) = 0 := fun l hl => by
    have h : (fun l => S⁻¹ * deriv B (S⁻¹ * l)) =ᶠ[𝓝 l] fun _ => 0 := by
      filter_upwards [(continuous_abs.isOpen_preimage _ isOpen_Iio).mem_nhds hl] with x hx
      exact z1 x hx
    rw [← (D2 l).deriv, h.deriv_eq, deriv_const]
  have z3 : ∀ l, |l| < S → S⁻¹ * (S⁻¹ * (S⁻¹ * deriv (deriv (deriv B)) (S⁻¹ * l))) = 0 :=
    fun l hl => by
      have h : (fun l => S⁻¹ * (S⁻¹ * deriv (deriv B) (S⁻¹ * l))) =ᶠ[𝓝 l] fun _ => 0 := by
        filter_upwards [(continuous_abs.isOpen_preimage _ isOpen_Iio).mem_nhds hl] with x hx
        exact z2 x hx
      rw [← (D3 l).deriv, h.deriv_eq, deriv_const]
  have key := gaussProfile_mul (θ := fun l => 1 - B (S⁻¹ * l))
    (θ₁ := fun l => -(S⁻¹ * deriv B (S⁻¹ * l)))
    (θ₂ := fun l => -(S⁻¹ * (S⁻¹ * deriv (deriv B) (S⁻¹ * l))))
    (θ₃ := fun l => -(S⁻¹ * (S⁻¹ * (S⁻¹ * deriv (deriv (deriv B)) (S⁻¹ * l)))))
    hS0.le (by linarith : 0 ≤ L) (fun l => (D1 l).const_sub 1) (fun l => (D2 l).neg)
    (fun l => (D3 l).neg) (by have := hB3.continuous; fun_prop)
    (fun l => ⟨?_, ?_, ?_, ?_⟩)
    (fun l hl => ⟨by simp only [hone l hl.le, sub_self], by simp only [z1 l hl, neg_zero],
      by simp only [z2 l hl, neg_zero], by simp only [z3 l hl, neg_zero]⟩)
  · refine ⟨_, _, _, hB.comp (contDiff_const.mul contDiff_id),
      (hB.continuous.comp (by fun_prop)), fun l => ?_,
      fun l => ⟨B.nonneg, B.le_one⟩, fun l hl => ?_, key⟩
    · simp only [mul_neg]; exact B.neg _
    · refine B.zero_of_le_dist ?_
      rw [dist_zero_right, Real.norm_eq_abs, habs]
      change 2 ≤ S⁻¹ * |l|
      rw [le_inv_mul_iff₀ hS0]; linarith
  · rw [abs_of_nonneg (sub_nonneg.2 B.le_one)]
    have := B.nonneg (x := S⁻¹ * l)
    linarith
  · rw [abs_neg]; exact (shr _).trans ((h1 _).trans l1)
  · rw [abs_neg]; exact (shr _).trans ((shr _).trans ((h2 _).trans l2))
  · rw [abs_neg]; exact (shr _).trans ((shr _).trans ((shr _).trans ((h3 _).trans l3)))


/-- **Symbol bound, with a smooth cut-off.** `FlatCapSymbol3D.exists_cutoff_symbol`, recording that
`ψ` is `C^∞`. For a suitable even compact cut-off `ψ`, every kernel `capKer ψ τ` has a
Fourier transform bounded below by `c / (1 + τ² + |ξ|²)`. -/
theorem exists_cutoff_symbol_smooth : ∃ (S c ε : ℝ) (ψ g₁ g₂ g₃ : ℝ → ℝ), 1 ≤ S ∧ 0 < c ∧
    ContDiff ℝ ∞ ψ ∧ Continuous ψ ∧ (∀ l, ψ (-l) = ψ l) ∧ (∀ l, 0 ≤ ψ l ∧ ψ l ≤ 1) ∧
    (∀ l, 2 * S ≤ |l| → ψ l = 0) ∧
    GaussProfile ε (fun l => ψ l * Real.exp (-l ^ 2)) g₁ g₂ g₃ ∧
    ∀ τ (ξ : E3), c / (1 + τ ^ 2 + ‖ξ‖ ^ 2) ≤
      (∫ v, Complex.exp (2 * π * Complex.I * inner ℝ v ξ) * (capKer ψ τ v : ℂ)).re := by
  obtain ⟨L, hL, hcut⟩ := exists_even_cutoff_smooth
  obtain ⟨a₁, a₂, a₃, hG⟩ := gaussProfile_exp
  set c₀ := Real.exp (-π ^ 2) / 2 with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  have hlim : Tendsto (fun S : ℝ => 40 * decayC * (3000 * L * Real.exp (-(S ^ 2 / 8)))) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun S : ℝ => S ^ 2 / 8) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).atTop_div_const (by positivity)
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul
      (3000 * L)).const_mul (40 * decayC)
  obtain ⟨S, hS1, hS2⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hlim.eventually (ge_mem_nhds (half_pos hc₀0)))).exists
  obtain ⟨ψ, t₁, t₂, t₃, hψs, hψc, hψe, hψb, hψ0, hT⟩ := hcut S hS1
  have hψG : GaussProfile (3000 + 3000 * L * Real.exp (-(S ^ 2 / 8)))
      (fun l => ψ l * Real.exp (-l ^ 2)) (fun l => a₁ l - t₁ l) (fun l => a₂ l - t₂ l)
      (fun l => a₃ l - t₃ l) := by
    have hsub : ∀ {u v l p q : ℝ}, (1 + |l|) * |u| ≤ p → (1 + |l|) * |v| ≤ q →
        (1 + |l|) * |u - v| ≤ p + q := by
      intro u v l p q h1 h2
      have h3 := abs_sub u v
      have : 0 ≤ 1 + |l| := by positivity
      nlinarith
    have e : (fun l => ψ l * Real.exp (-l ^ 2)) =
        fun l => Real.exp (-l ^ 2) - (1 - ψ l) * Real.exp (-l ^ 2) := by funext l; ring
    rw [e]
    exact ⟨fun l => (hG.d₁ l).sub (hT.d₁ l), fun l => (hG.d₂ l).sub (hT.d₂ l),
      fun l => (hG.d₃ l).sub (hT.d₃ l), hG.cont.sub hT.cont,
      fun l => (hsub (hG.b₀ l) (hT.b₀ l)).trans_eq (by ring),
      fun l => (hsub (hG.b₁ l) (hT.b₁ l)).trans_eq (by ring),
      fun l => (hsub (hG.b₂ l) (hT.b₂ l)).trans_eq (by ring),
      fun l => (hsub (hG.b₃ l) (hT.b₃ l)).trans_eq (by ring)⟩
  refine ⟨S, c₀ / 2, _, ψ, _, _, _, hS1, half_pos hc₀0, hψs, hψc, hψe, hψb, hψ0, hψG, fun τ ξ => ?_⟩
  have ha : 0 < (1 + τ ^ 2) / 4 := by positivity
  have hGi := (hG.integrable_radK τ).1
  have hTi := (hT.integrable_radK τ).1
  have hker : ∀ v, capKer ψ τ v = √π * Real.exp (-((1 + τ ^ 2) / 4 * ‖v‖ ^ 2)) / ‖v‖ -
      (radK (profM (fun l => (1 - ψ l) * Real.exp (-l ^ 2)) τ) v).re := by
    intro v
    have e : (fun l => ψ l * Real.exp (-l ^ 2)) =
        fun l => Real.exp (-l ^ 2) - (1 - ψ l) * Real.exp (-l ^ 2) := by funext l; ring
    rw [capKer, radK_re, e, profM_sub hG.cont₀ hT.cont₀ (fun l => le_of_weighted (hG.b₀ l))
      (fun l => le_of_weighted (hT.b₀ l)), profM_gauss, Complex.sub_re, Complex.ofReal_re, sub_div]
  have hKi : Integrable fun v : E3 =>
      √π * Real.exp (-((1 + τ ^ 2) / 4 * ‖v‖ ^ 2)) / ‖v‖ := by
    refine (integrable_re hGi).congr (Eventually.of_forall fun v => ?_)
    simp only
    rw [radK_re, profM_gauss, Complex.ofReal_re]
  obtain ⟨hmi, hms⟩ := gauss_symbol ha hKi ξ
  have hlow := mixSym_integral_lower ha ξ hmi
  have htail := hT.norm_symbol_re_le τ ξ
  have hsplit : ∫ v, Complex.exp (2 * π * Complex.I * inner ℝ v ξ) * (capKer ψ τ v : ℂ) =
      ((∫ s in Ioi (0 : ℝ), mixSym ((1 + τ ^ 2) / 4) ξ s : ℝ) : ℂ) -
      ∫ v, Complex.exp (2 * π * Complex.I * inner ℝ v ξ) *
        ((radK (profM (fun l => (1 - ψ l) * Real.exp (-l ^ 2)) τ) v).re : ℂ) := by
    rw [← hms, ← fourier_real_sub hKi (integrable_re hTi)]
    simp only [hker]
  rw [hsplit, Complex.sub_re, Complex.ofReal_re]
  have hD : 0 < 1 + τ ^ 2 + ‖ξ‖ ^ 2 := by positivity
  have t1 : c₀ / (1 + τ ^ 2 + ‖ξ‖ ^ 2) ≤ c₀ / ((1 + τ ^ 2) / 4 + ‖ξ‖ ^ 2) :=
    div_le_div_of_nonneg_left hc₀0.le (by positivity) (by nlinarith [sq_nonneg τ])
  have t2 := (Complex.re_le_norm _).trans (htail.trans
    (div_le_div_of_nonneg_right hS2 hD.le))
  have t3 : c₀ / 2 / (1 + τ ^ 2 + ‖ξ‖ ^ 2) + c₀ / 2 / (1 + τ ^ 2 + ‖ξ‖ ^ 2) =
      c₀ / (1 + τ ^ 2 + ‖ξ‖ ^ 2) := by rw [← add_div, add_halves]
  linarith


/-! ## The kernel bound with κ chosen before the cap -/

section Main

variable {d r ρ₁ lam : ℝ} {x₀ : E3} {O : E3 ≃ₗᵢ[ℝ] E3}

/-- **`exists_kernel_lower` with `κ` chosen first.** The constant depends on the profile, on `lam`,
`r`, `d` and the lower bound `ρ₁` of the chart's normal coordinate only: it serves every cap depth
`η`, chart height `c` and every lens on which `ρ₁ ≤ (O (z + d x₀))₂`. -/
theorem exists_kernel_lower_unif {ε c₀ : ℝ} {ψ g₁ g₂ g₃ : ℝ → ℝ}
    (H : GaussProfile ε (fun l => ψ l * Real.exp (-l ^ 2)) g₁ g₂ g₃)
    (he : ∀ l, ψ (-l) = ψ l) (hψ : Continuous ψ) (hψ0 : ∀ l, 0 ≤ ψ l) (hc₀ : 0 < c₀)
    (hsym : ∀ τ (ξ : E3), c₀ / (1 + τ ^ 2 + ‖ξ‖ ^ 2) ≤ (convSym (capKer ψ τ) ξ).re)
    (hl : 0 < lam) (hr : 0 < r) (hρ₁ : 0 < ρ₁) (hd : 0 ≤ d) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (x₀ : E3) (O : E3 ≃ₗᵢ[ℝ] E3), ‖x₀‖ = r → ∀ η c : ℝ,
      (∀ z ∈ lensCap x₀ d r η, ρ₁ ≤ O (z + d • x₀) 2) →
      ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ F, CapFn x₀ d r η F →
      κ * h ^ 4 * capHalfNorm lam O x₀ d c h F ≤
        ∫ p, ∫ v, capU x₀ d c h F p * capU x₀ d c h F (p + v) *
          wK ψ (‖v‖ / √h) (depthDiff h p v) := by
  set T := (1 + d) * r + 1 with hT
  obtain ⟨C, hC, hpull⟩ := exists_chart_pull (T := T) (by positivity) hρ₁
  obtain ⟨κ, hκ, hhalf⟩ := exists_half_le_slices hl
  refine ⟨κ * c₀ / (C * π), by positivity, fun x₀ O hx η c hlens h hh h1 F hF => ?_⟩
  obtain ⟨hUm, ⟨m, hm⟩, hU0⟩ := capU_bound hF hh hx hd c
  obtain ⟨hi, hJ⟩ := form_eq_integral_freq H he hψ hψ0 hh hUm hm hU0
  set U := capU x₀ d c h F
  set J := ∫ p, ∫ v, U p * U (p + v) * wK ψ (‖v‖ / √h) (depthDiff h p v)
  set q := fun τ => (lineForm volume (capW ψ h τ) (fun v => v) (phased h τ U) (phased h τ U)).re
    with hq
  have hs0 : 0 < √h := Real.sqrt_pos.2 hh
  have hs2 : √h ^ 2 = h := Real.sq_sqrt hh.le
  have hq0 : ∀ τ, 0 ≤ q τ := fun τ =>
    (lineForm_coercive (integrable_capW H hh τ) (A := 1 + τ ^ 2)
      (by nlinarith [sq_nonneg τ]) (by positivity) (capW_symbol_lower hc₀.le hsym hh h1 τ)
      (memLp_phased h τ hUm hm hU0)).1
  obtain ⟨hu1, hu2⟩ := scaled_cap_mem hF hh hρ₁ hx hd hlens c
  obtain ⟨B, hB⟩ := scaled_cap_support hF hh hρ₁ hx hd hlens c
  set A := C * h ^ 2 / (√h ^ 3 * c₀ * h ^ 4) with hA
  have hslice : ∀ τ, ∫ ξ, ‖𝓕 (fun ζ : E3 => Complex.exp ((τ * ζ 2 : ℝ) * Complex.I) *
      (scaled h c (framed O x₀ d F) ζ : ℂ)) ξ‖ ^ 2 / chartW (1 + τ ^ 2) h ξ ≤ A * q τ := by
    intro τ
    have hec : Continuous fun ζ : E3 => Complex.exp ((τ * ζ 2 : ℝ) * Complex.I) := by fun_prop
    have hv1 : Integrable fun ζ : E3 => Complex.exp ((τ * ζ 2 : ℝ) * Complex.I) *
        (scaled h c (framed O x₀ d F) ζ : ℂ) :=
      hu1.bdd_mul (c := 1) hec.aestronglyMeasurable
        (.of_forall fun ζ => (Complex.norm_exp_ofReal_mul_I _).le)
    have hv2 : MemLp (fun ζ : E3 => Complex.exp ((τ * ζ 2 : ℝ) * Complex.I) *
        (scaled h c (framed O x₀ d F) ζ : ℂ)) 2 :=
      hu2.mono hv1.aestronglyMeasurable (.of_forall fun ζ => by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
    refine integral_div_le_of_pairing hv1 hv2
      (contDiff_fourier_of_support hv1 fun x hx' => by rw [hB x hx']; simp) ?_ (fun ξ => ?_)
      (mul_nonneg (by positivity) (hq0 τ)) fun G => ?_
    · unfold chartW
      exact (contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).add (by fun_prop)
    · have : 0 ≤ τ ^ 2 + 4 * π ^ 2 * ‖ξ‖ ^ 2 + 4 * π ^ 2 * ξ 2 ^ 2 / h := by positivity
      unfold chartW; linarith
    obtain ⟨Φ, hΦ, hΦE⟩ := hpull h c hh h1 O G
    have k1 := slice_pairing (integrable_capW H hh τ) (a := 1 + τ ^ 2)
      (by nlinarith [sq_nonneg τ]) hh.le (by positivity) (capW_symbol_lower_scale hsym hh τ)
      (memLp_phased h τ hUm hm hU0) Φ
    have k2 := mul_le_mul_of_nonneg_right (hΦE (1 + τ ^ 2) (by nlinarith [sq_nonneg τ])) (hq0 τ)
    rw [pairing_chart hh hρ₁ hF.2.2 hx hd hlens (by linarith : (1 + d) * r ≤ T) τ hΦ, norm_mul,
      norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ← chartEnergy_eq, mul_pow]
    set X := ‖∫ p, conj (Φ p) * phased h τ U p‖ ^ 2
    have k3 : √h ^ 3 * c₀ * X ≤ C * h ^ 2 * chartEnergy (1 + τ ^ 2) h G * q τ := k1.trans k2
    have k4 : X ≤ C * h ^ 2 * chartEnergy (1 + τ ^ 2) h G * q τ / (√h ^ 3 * c₀) := by
      rw [le_div_iff₀ (by positivity), mul_comm]; exact k3
    calc _ ≤ ((h ^ 2)⁻¹) ^ 2 * (C * h ^ 2 * chartEnergy (1 + τ ^ 2) h G * q τ / (√h ^ 3 * c₀)) := by
          gcongr
      _ = _ := by rw [hA]; field_simp
  have hfin := hhalf h hh h1 _ hu1 hu2 _ (hi.const_mul A) hslice
  rw [integral_const_mul, hJ] at hfin
  change κ * √h * capHalfNorm lam O x₀ d c h F ≤ A * (π * J) at hfin
  set N := capHalfNorm lam O x₀ d c h F
  have h5 : √h ^ 4 = h ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hs2]
  calc κ * c₀ / (C * π) * h ^ 4 * N
      = (√h ^ 3 * c₀ * h ^ 4 / (C * π * h ^ 2)) * (κ * √h * N) := by
        have : √h ^ 3 * √h = h ^ 2 := by rw [← h5]; ring
        have e : (√h ^ 3 * c₀ * h ^ 4 / (C * π * h ^ 2)) * (κ * √h * N) =
            (√h ^ 3 * √h) * (c₀ * h ^ 4 * κ * N) / (C * π * h ^ 2) := by ring
        rw [e, this]; field_simp
    _ ≤ (√h ^ 3 * c₀ * h ^ 4 / (C * π * h ^ 2)) * (A * (π * J)) := by gcongr
    _ = J := by rw [hA]; field_simp


end Main

/-! ## The form bound with `S`, `ψ`, `κ` chosen before the cap depth -/

section Cap

open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D

variable {R r d η₀ lam : ℝ} {x₀ : E3} {O : E3 ≃ₗᵢ[ℝ] E3}

/-- **The flat form bound, uniform in the cap depth (E3).** Fix the level `r`, the centre `x₀`,
the lens parameter `d > 0` and a largest depth `η₀`. One slope bound `S`, one smooth even cut-off
`ψ` and one constant `κ` serve every centre `x₀` on `S_r` with every frame `O`, every depth
`η ∈ [0, η₀]` and every inner chord radius
`0 ≤ r₀ < r - η`: for `h` below a threshold `h₀(η, r₀)`, `κ N_h(F) ≤ h⁻³ Q_h(F)` for every bounded
`F` on the cap. `κ` does not depend on `η` or `r₀`. -/
theorem exists_capForm_lower_unif (hR : 0 < R) (hrR : r ≤ R) (hr : 0 < r)
    (hd : 0 < d) (hc₀ : 0 ≤ (1 + d) * r - η₀)
    (hlens : (1 - d ^ 2) * r ^ 2 < ((1 + d) * r - η₀) ^ 2) (hl : 0 < lam) :
    ∃ (S κ : ℝ) (ψ : ℝ → ℝ), 0 < S ∧ 0 < κ ∧ ContDiff ℝ ∞ ψ ∧ (∀ l, ψ (-l) = ψ l) ∧
      (∀ l, 0 ≤ ψ l ∧ ψ l ≤ 1) ∧ (∀ l, S ≤ |l| → ψ l = 0) ∧
      ∀ (x₀ : E3) (O : E3 ≃ₗᵢ[ℝ] E3), ‖x₀‖ = r → O x₀ = r • EuclideanSpace.single 2 1 →
      ∀ η ∈ Icc 0 η₀, ∀ r₀ : ℝ, 0 ≤ r₀ → r₀ < r - η →
        ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧
          (∀ h ∈ Ioo 0 h₀, (r₀ + d * r) ^ 2 + S ^ 2 * h ≤ ((1 + d) * r - η) ^ 2) ∧
          ∀ h ∈ Ioo 0 h₀, ∀ F, CapFn x₀ d r η F →
            κ * capHalfNorm lam O x₀ d ((1 + d) * r - η) h F ≤
              (h ^ 3)⁻¹ *
                capForm euclidG euclidDg r₀ R x₀ d r η (fun h => capWeight ψ x₀ d h) h F := by
  obtain ⟨S, c₀, ε, ψ, g₁, g₂, g₃, hS1, hc₀', hψs, hψ, he, hψb, hψ0, H, hsym⟩ :=
    exists_cutoff_symbol_smooth
  set ρ₁ := (((1 + d) * r - η₀) ^ 2 - (1 - d ^ 2) * r ^ 2) / (2 * d * r) with hρ₁def
  have hρ₁ : 0 < ρ₁ := div_pos (sub_pos.2 hlens) (by positivity)
  obtain ⟨κ, hκ, hker⟩ := exists_kernel_lower_unif (lam := lam) H he hψ
    (fun l => (hψb l).1) hc₀' hsym hl hr hρ₁ hd.le
  refine ⟨2 * S, κ, ψ, by positivity, hκ, hψs, he, hψb, hψ0,
    fun x₀ O hx hO η hη r₀ hr₀ hηr => ?_⟩
  have hρ : 0 ≤ (1 + d) * r - η := by linarith [hη.2]
  have hmono : ρ₁ ≤ (((1 + d) * r - η) ^ 2 - (1 - d ^ 2) * r ^ 2) / (2 * d * r) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : ((1 + d) * r - η₀) ^ 2 ≤ ((1 + d) * r - η) ^ 2 :=
      pow_le_pow_left₀ hc₀ (by linarith [hη.2]) 2
    linarith
  have hlensη : ∀ z ∈ lensCap x₀ d r η, ρ₁ ≤ O (z + d • x₀) 2 := fun z hz =>
    hmono.trans (lens_third_coord hr hx hd hρ hO hz)
  have hdr : 0 ≤ d * r := by positivity
  set gap := ((1 + d) * r - η) ^ 2 - (r₀ + d * r) ^ 2 with hgap
  have hgap0 : 0 < gap :=
    sub_pos.2 (pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero)
  have hcl : ∀ h ∈ Ioo 0 (min 1 (gap / (2 * S) ^ 2)),
      (r₀ + d * r) ^ 2 + (2 * S) ^ 2 * h ≤ ((1 + d) * r - η) ^ 2 := fun h hh => by
    have h2 := hh.2.le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h2
    linarith
  refine ⟨min 1 (gap / (2 * S) ^ 2), lt_min one_pos (div_pos hgap0 (by positivity)),
    min_le_left _ _, hcl, fun h hh F hF => ?_⟩
  have hh0 : 0 < h := hh.1
  have key := hker x₀ O hx η ((1 + d) * r - η) hlensη h hh0 (hh.2.le.trans (min_le_left _ _)) F hF
  obtain ⟨hFm, ⟨m, hm⟩, hF0⟩ := hF
  rw [capForm_eq_kernel hR hrR hx hd.le hr₀ hρ (hcl h hh) hh0 hψ (fun l => (hψb l).1)
    (fun l => (hψb l).2) hψ0 hF0 hFm hm]
  set J := ∫ p, ∫ v, capU x₀ d ((1 + d) * r - η) h F p *
    capU x₀ d ((1 + d) * r - η) h F (p + v) * wK ψ (‖v‖ / √h) (depthDiff h p v)
  calc _ = (h ^ 4)⁻¹ * (κ * h ^ 4 * capHalfNorm lam O x₀ d ((1 + d) * r - η) h F) := by
          field_simp
    _ ≤ (h ^ 4)⁻¹ * J := by gcongr
    _ = _ := by field_simp

end Cap

/-! ## The vector dual form (E2) -/

section Vec

variable {r d η ρ₁ lam : ℝ} {x₀ : E3} {O : E3 ≃ₗᵢ[ℝ] E3}

/-- **The vector duality (E2).** #1607's `exists_cap_duality`, summed over the three components:
`(∫ e^{D/h} ⟪F, φ⟫)² ≤ 3 K h² ‖φ‖²_{H¹} Σᵢ N_h(Fᵢ)` for a bounded vector field `F` on the cap and
a smooth compactly supported test field `φ`. -/
theorem exists_vec_cap_duality (hl : 0 < lam) (hr : 0 < r) (hρ₁ : 0 < ρ₁) (hx : ‖x₀‖ = r)
    (hd : 0 ≤ d) (hlens : ∀ z ∈ lensCap x₀ d r η, ρ₁ ≤ O (z + d • x₀) 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ F : E3 → E3, Measurable F →
      (∃ m, ∀ z, ‖F z‖ ≤ m) → (∀ z ∉ lensCap x₀ d r η, F z = 0) →
      ∀ φ : E3 → E3, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ z, Real.exp (capDepth x₀ d r η z / h) * inner ℝ (F z) (φ z)) ^ 2 ≤
          3 * K * h ^ 2 * ((∫ z, ‖φ z‖ ^ 2) + ∫ z, ‖fderiv ℝ φ z‖ ^ 2) *
            ∑ i, capHalfNorm lam O x₀ d ((1 + d) * r - η) h (fun z => F z i) := by
  obtain ⟨K, hK, hdu⟩ := exists_cap_duality (O := O) hl hr hρ₁ hx hd hlens
  refine ⟨K, hK, fun h hh h1 F hFm hFb hF0 φ hφ hφc => ?_⟩
  obtain ⟨m, hm⟩ := hFb
  set e := fun z => Real.exp (capDepth x₀ d r η z / h) with he
  have hec : Continuous e := by rw [he]; unfold capDepth; fun_prop
  have hb : ∀ i z, |F z i| ≤ m := fun i z => by
    rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (F z) i).trans (hm z)
  have hFi : ∀ i, CapFn x₀ d r η (fun z => F z i) := fun i =>
    ⟨(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous.measurable.comp hFm, ⟨m, hb i⟩,
      fun z hz => by beta_reduce; rw [hF0 z hz]; rfl⟩
  have hφi : ∀ i, ContDiff ℝ ∞ (fun z => φ z i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).contDiff.comp hφ
  have hφic : ∀ i, HasCompactSupport (fun z => φ z i) := fun i =>
    hφc.comp_left (g := fun v : E3 => v i) rfl
  have hint : ∀ i, Integrable fun z => e z * F z i * φ z i := by
    intro i
    have hc : Continuous fun z => e z * φ z i := hec.mul (hφi i).continuous
    have hcc : HasCompactSupport fun z => e z * φ z i := (hφic i).mul_left
    refine ((hc.integrable_of_hasCompactSupport hcc).bdd_mul (c := m)
      (hFi i).1.aestronglyMeasurable (.of_forall fun z => by
        rw [Real.norm_eq_abs]; exact hb i z)).congr (.of_forall fun z => by ring)
  have hsplit : ∫ z, e z * inner ℝ (F z) (φ z) = ∑ i, ∫ z, e z * F z i * φ z i := by
    rw [← integral_finsetSum _ fun i _ => hint i]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [PiLp.inner_apply, Finset.mul_sum, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ => by ring
  set P := (∫ z, ‖φ z‖ ^ 2) + ∫ z, ‖fderiv ℝ φ z‖ ^ 2 with hPdef
  have hfd : ∀ i z, ‖fderiv ℝ (fun z => φ z i) z‖ ≤ ‖fderiv ℝ φ z‖ := by
    intro i z
    have hD : HasFDerivAt (fun z => φ z i)
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).comp (fderiv ℝ φ z)) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).hasFDerivAt.comp z
        ((hφ.differentiable (by simp)) z).hasFDerivAt
    rw [hD.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hp : ‖EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        rw [one_mul]; exact PiLp.norm_apply_le v i
    exact (mul_le_of_le_one_left (norm_nonneg _) hp)
  have hsq : ∀ u : E3 → ℝ, Continuous u → HasCompactSupport u → Integrable fun z => u z ^ 2 :=
    fun u hu hc => (hu.pow 2).integrable_of_hasCompactSupport (by
      have := hc.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
      exact this)
  have hφint : Integrable fun z => ‖φ z‖ ^ 2 := hsq _ hφ.continuous.norm hφc.norm
  have hdint : Integrable fun z => ‖fderiv ℝ φ z‖ ^ 2 :=
    hsq _ (hφ.continuous_fderiv (by simp)).norm (hφc.fderiv (𝕜 := ℝ)).norm
  have hP : ∀ i, (∫ z, φ z i ^ 2) + ∫ z, ‖fderiv ℝ (fun z => φ z i) z‖ ^ 2 ≤ P := by
    intro i
    refine add_le_add (integral_mono (hsq _ (hφi i).continuous (hφic i)) hφint fun z => ?_)
      (integral_mono (hsq _ ((hφi i).continuous_fderiv (by simp)).norm
        ((hφic i).fderiv (𝕜 := ℝ)).norm) hdint fun z => ?_)
    · have := PiLp.norm_apply_le (φ z) i
      rw [Real.norm_eq_abs] at this
      nlinarith [abs_nonneg (φ z i), sq_abs (φ z i)]
    · exact pow_le_pow_left₀ (norm_nonneg _) (hfd i z) 2
  have hP0 : 0 ≤ P := add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)
  have hcomp : ∀ i, (∫ z, e z * F z i * φ z i) ^ 2 ≤
      K * h ^ 2 * P * capHalfNorm lam O x₀ d ((1 + d) * r - η) h (fun z => F z i) := by
    intro i
    refine (hdu h hh h1 _ (hFi i) _ (hφi i) (hφic i)).trans ?_
    gcongr
    · exact capHalfNorm_nonneg _ _ _ _ _ _ _
    · exact hP i
  rw [hsplit]
  calc (∑ i, ∫ z, e z * F z i * φ z i) ^ 2
      ≤ (Finset.univ : Finset (Fin 3)).card * ∑ i, (∫ z, e z * F z i * φ z i) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ 3 * ∑ i, K * h ^ 2 * P *
          capHalfNorm lam O x₀ d ((1 + d) * r - η) h (fun z => F z i) := by
        rw [Finset.card_univ, Fintype.card_fin]
        push_cast
        gcongr with i
        exact hcomp i
    _ = _ := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring

/-- **From the primal bound to the dual form (E2).** If `κ Σᵢ N_h(Fᵢ) ≤ h⁻³ Q` and the vector
duality holds with constant `K`, then `κ/(3K) · h · I² ≤ ‖φ‖²_{H¹} Q`: #1600's
`VecLensCapCoercivity` inequality with `k = 1` and `c = κ / (3K)`. -/
theorem vec_dual_of_primal {κ K h P Q I : ℝ} {N : Fin 3 → ℝ} (hκ : 0 < κ) (hK : 0 < K)
    (hh : 0 < h) (hP : 0 ≤ P) (hdual : I ^ 2 ≤ 3 * K * h ^ 2 * P * ∑ i, N i)
    (hprimal : κ * ∑ i, N i ≤ (h ^ 3)⁻¹ * Q) :
    κ / (3 * K) * h * I ^ 2 ≤ P * Q := by
  have h1 : ∑ i, N i ≤ (h ^ 3)⁻¹ * Q / κ := by rw [le_div_iff₀ hκ]; linarith
  calc κ / (3 * K) * h * I ^ 2 ≤ κ / (3 * K) * h * (3 * K * h ^ 2 * P * ((h ^ 3)⁻¹ * Q / κ)) := by
        gcongr
        exact hdual.trans (by gcongr)
    _ = P * Q := by field_simp

end Vec

end

end MathlibExt.Analysis.Scattering.FlatCapFormBoundUniform3D
