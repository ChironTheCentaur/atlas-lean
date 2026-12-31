/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D

/-!
# Frozen normal-gauge symbol bound (`W6d′` of the nonlinear boundary rigidity line)

Frozen `x = 0` form of the normal-gauge estimate `‖u‖_𝒳 ≤ C ‖N_F u‖_𝒴` of
Stefanov–Uhlmann–Vasy (Ann. of Math. 194 (2021), arXiv 1702.03638,
`thm:normal-gauge-2-tensor-Fredholm-est`), for the tensor line's frozen normal symbol
`a_N(ζ) = scatNormalOpSym` (all six output rows) acting on tangential-tangential
(normal-gauged) tensors.

In the frame of `η = e (cos φ, sin φ)` the tangential tensor has orthonormal coordinates
`(u₀, u₁, u₂)` along `e⊥⊗e⊥`, `(e⊥⊗e_η + e_η⊗e⊥)/√2`, `e_η⊗e_η`; these are the components
`2, 5, 1` of `rotU φ u`. With `ρ = (F² + ξ²) / (F² + ξ² + e²)`:

`c² (‖u₀‖² + ρ ‖u₁‖² + ρ² ‖u₂‖²) ≤ (F² + ξ² + e²) ‖a_N(ζ) u‖²`

uniformly in `(ξ, η) ∈ ℝ³` and in all anisotropic bends `κ_min ≤ κ(ω) ≤ κ_max`.

## Main results

* `scatNormalOpSym_apply_eq_integral`: `(a_N u)_i = ∫ g(θ) conj(rayVec_i) (rayVec · u)`.
* `normalGaugeTestVec`, `rayEval_normalGaugeTestVec`: an explicit `y` with
  `rayVec(θ) · y = rayVec(θ) · u` for every `θ`, built from the exact identities
  `√2 ω₁ω₂ = (-i z/e) V₄` and `ω₁² = -(z²/e²) V₀ + (2z/e²)(a₁V₁ + a₂V₂ + √2 b V₅)`.
* `normalGauge_frozen_symbol_lower_bound`: the bound above for any weight `w ≥ w_min > 0`.
* `normalGauge_frozen_symbol_lower_bound_chi`: the same with the frozen own-bend weight
  `scatChiWeight F S χ` of `N = I_F^* χ² I_F`.
* `old_two_by_two_bound_false`: the `2 × 2` form (rows `⊥⊥` and `n⊥` only) is false on the
  `ξ` axis `η = 0`.

## Proof

Test-vector argument: `Q_w(u) = ⟨y, a_N u⟩ ≤ ‖y‖ ‖a_N u‖`, the lower bound
`Q ≥ (c/⟨ζ⟩)(‖u₀‖² + ρ‖u₁‖² + ρ²‖u₂‖²)` of
`normalGauge_tangential_symbol_anisotropic_coercive`, and `‖y‖² ≤ C_y (…)`.
No compactness: every constant is explicit in `F`, `κ_min`, `κ_max`, `w_min`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Scattering.NormalGaugeFrozenSymbol3D

open Real MeasureTheory Set
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D

/-! ## Section 1: the symbol as one integral against `rayEval` -/

/-- Real frozen weight `g(θ) = w(κ(θ)) |z|⁻¹ exp(-F q² / (2 κ |z|²))` of `scatNormalMatSym`. -/
noncomputable def frozenWeight (F a₁ a₂ b ξ e₁ e₂ : ℝ) (w : ℝ → ℝ) (θ : ℝ) : ℝ :=
  w (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) * (1 / ‖zParam F ξ‖) *
    Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
      (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2))

lemma continuous_frozenWeight {F κ_min a₁ a₂ b ξ e₁ e₂ : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))
    {w : ℝ → ℝ}
    (hw_cont : Continuous (fun θ : ℝ => w (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)))) :
    Continuous (frozenWeight F a₁ a₂ b ξ e₁ e₂ w) := by
  have hzp : 0 < ‖zParam F ξ‖ := norm_zParam_pos hF ξ
  have hbc : Continuous (fun θ : ℝ => bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) := by
    unfold bendForm; fun_prop
  have hbne : ∀ θ : ℝ, 2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2 ≠ 0 :=
    fun θ => (mul_pos (mul_pos two_pos (lt_of_lt_of_le hκmin (hbend θ))) (sq_pos_of_pos hzp)).ne'
  unfold frozenWeight
  exact (hw_cont.mul continuous_const).mul (Real.continuous_exp.comp
    ((continuous_const.mul ((continuous_const.mul Real.continuous_cos
      |>.add (continuous_const.mul Real.continuous_sin)).pow 2)).neg.div
      ((continuous_const.mul hbc).mul continuous_const) hbne))

lemma continuous_rayVec_apply (F a₁ a₂ b ξ e₁ e₂ : ℝ) (k : Fin 6) :
    Continuous (fun θ : ℝ => rayVec F a₁ a₂ b ξ e₁ e₂ θ k) := by
  fin_cases k <;> (unfold rayVec bendForm; dsimp only; fun_prop)

lemma rayEval_eq_sum (F a₁ a₂ b ξ e₁ e₂ θ : ℝ) (u : Fin 6 → ℂ) :
    rayEval F a₁ a₂ b ξ e₁ e₂ θ u = ∑ j : Fin 6, rayVec F a₁ a₂ b ξ e₁ e₂ θ j * u j := by
  unfold rayEval; simp only [Fin.sum_univ_six]

/-- `(a_N u)_i = ∫₀^{2π} g(θ) conj(rayVec(θ)_i) (rayVec(θ) · u) dθ`. -/
theorem scatNormalOpSym_apply_eq_integral {F κ_min a₁ a₂ b ξ e₁ e₂ : ℝ}
    (hF : 0 < F) (hκmin : 0 < κ_min)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))
    {w : ℝ → ℝ}
    (hw_cont : Continuous (fun θ : ℝ => w (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))))
    (u : Fin 6 → ℂ) (i : Fin 6) :
    scatNormalOpSym F a₁ a₂ b ξ e₁ e₂ w u i =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((frozenWeight F a₁ a₂ b ξ e₁ e₂ w θ : ℝ) : ℂ) *
          starRingEnd ℂ (rayVec F a₁ a₂ b ξ e₁ e₂ θ i) * rayEval F a₁ a₂ b ξ e₁ e₂ θ u := by
  have hg := continuous_frozenWeight (ξ := ξ) (e₁ := e₁) (e₂ := e₂) hF hκmin hbend hw_cont
  have hint : ∀ j : Fin 6, IntervalIntegrable (fun θ : ℝ =>
      ((frozenWeight F a₁ a₂ b ξ e₁ e₂ w θ : ℝ) : ℂ) *
        starRingEnd ℂ (rayVec F a₁ a₂ b ξ e₁ e₂ θ i) * rayVec F a₁ a₂ b ξ e₁ e₂ θ j * u j)
      volume 0 (2 * Real.pi) := fun j =>
    ((((Complex.continuous_ofReal.comp hg).mul
      (Complex.continuous_conj.comp (continuous_rayVec_apply F a₁ a₂ b ξ e₁ e₂ i))).mul
      (continuous_rayVec_apply F a₁ a₂ b ξ e₁ e₂ j)).mul continuous_const).intervalIntegrable _ _
  unfold scatNormalOpSym scatNormalMatSym
  simp_rw [← intervalIntegral.integral_mul_const]
  rw [← intervalIntegral.integral_finsetSum fun j _ => by
    simpa [frozenWeight] using hint j]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [rayEval_eq_sum, Finset.mul_sum, frozenWeight]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- If `rayVec(θ) · y = rayVec(θ) · u` for every `θ`, then `a_N y = a_N u`. -/
theorem scatNormalOpSym_congr_rayEval {F κ_min a₁ a₂ b ξ e₁ e₂ : ℝ}
    (hF : 0 < F) (hκmin : 0 < κ_min)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))
    {w : ℝ → ℝ}
    (hw_cont : Continuous (fun θ : ℝ => w (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))))
    {y u : Fin 6 → ℂ}
    (hyu : ∀ θ : ℝ, rayEval F a₁ a₂ b ξ e₁ e₂ θ y = rayEval F a₁ a₂ b ξ e₁ e₂ θ u) :
    scatNormalOpSym F a₁ a₂ b ξ e₁ e₂ w y = scatNormalOpSym F a₁ a₂ b ξ e₁ e₂ w u := by
  funext i
  rw [scatNormalOpSym_apply_eq_integral hF hκmin hbend hw_cont,
    scatNormalOpSym_apply_eq_integral hF hκmin hbend hw_cont]
  exact intervalIntegral.integral_congr fun θ _ => by rw [hyu θ]

/-- **Test-vector inequality**: if `rayVec · y = rayVec · u` pointwise in `θ`, then
`Q_w(u) ≤ ‖y‖ ‖a_N u‖`. -/
theorem scatNormalQuadWeighted_le_of_rayEval_eq {F κ_min a₁ a₂ b ξ e₁ e₂ : ℝ}
    (hF : 0 < F) (hκmin : 0 < κ_min)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))
    {w : ℝ → ℝ}
    (hw_cont : Continuous (fun θ : ℝ => w (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))))
    {y u : Fin 6 → ℂ}
    (hyu : ∀ θ : ℝ, rayEval F a₁ a₂ b ξ e₁ e₂ θ y = rayEval F a₁ a₂ b ξ e₁ e₂ θ u) :
    scatNormalQuadWeighted F a₁ a₂ b ξ e₁ e₂ w u ≤
      Real.sqrt (normSq6 y) * Real.sqrt (normSq6 (scatNormalOpSym F a₁ a₂ b ξ e₁ e₂ w u)) := by
  have hQ : scatNormalQuadWeighted F a₁ a₂ b ξ e₁ e₂ w y =
      scatNormalQuadWeighted F a₁ a₂ b ξ e₁ e₂ w u := by
    unfold scatNormalQuadWeighted
    exact intervalIntegral.integral_congr fun θ _ => by simp only [hyu θ]
  have hinner := inner6_scatNormalOpSym_self (ξ := ξ) (e₁ := e₁) (e₂ := e₂)
    hF hκmin hbend hw_cont y
  rw [scatNormalOpSym_congr_rayEval hF hκmin hbend hw_cont hyu, hQ] at hinner
  have hle := norm_inner6_le y (scatNormalOpSym F a₁ a₂ b ξ e₁ e₂ w u)
  rw [hinner, Complex.norm_real, Real.norm_eq_abs] at hle
  exact (le_abs_self _).trans hle

/-! ## Section 2: the explicit test vector -/

/-- Test vector `y` in the frame `η = (e, 0)` for the tangential tensor
`normalGaugeVec u₁₁ u₂₂ u₅` (`u₁₁ = ηη`, `u₂₂ = ⊥⊥`, `u₅ = √2 η⊥` coordinate). -/
noncomputable def normalGaugeTestVec (F a₁ a₂ b ξ e : ℝ) (u₁₁ u₂₂ u₅ : ℂ) : Fin 6 → ℂ :=
  let z : ℂ := zParam F ξ
  let E : ℂ := (e : ℂ)
  fun i => match i with
    | 0 => -(z ^ 2 / E ^ 2) * u₁₁
    | 1 => 2 * (a₁ : ℂ) * z / E ^ 2 * u₁₁
    | 2 => u₂₂ + 2 * (a₂ : ℂ) * z / E ^ 2 * u₁₁
    | 3 => 0
    | 4 => -(Complex.I * z / E) * u₅
    | 5 => 2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) * z / E ^ 2 * u₁₁

/-- `rayVec(θ) · y = rayVec(θ) · u` for every `θ` (exact; uses `e ≠ 0`, `z ≠ 0`). -/
theorem rayEval_normalGaugeTestVec {F : ℝ} (hF : 0 < F) {e : ℝ} (he : e ≠ 0)
    (a₁ a₂ b ξ θ : ℝ) (u₁₁ u₂₂ u₅ : ℂ) :
    rayEval F a₁ a₂ b ξ e 0 θ (normalGaugeTestVec F a₁ a₂ b ξ e u₁₁ u₂₂ u₅) =
      rayEval F a₁ a₂ b ξ e 0 θ (normalGaugeVec u₁₁ u₂₂ u₅) := by
  have hz : zParam F ξ ≠ 0 := zParam_ne_zero hF ξ
  have hE : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 he
  have hs2 : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  unfold rayEval rayVec normalGaugeTestVec normalGaugeVec bendForm
  dsimp only
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq, hs2]
  ring

/-! ## Section 3: size of the test vector -/

private lemma bend_coeff_bounds' {a₁ a₂ b κ_max : ℝ}
    (hbend : ∀ θ : ℝ, 0 ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) :
    |a₁| ≤ κ_max ∧ |a₂| ≤ κ_max ∧ |b| ≤ κ_max := by
  have h0 := hbend 0
  have h90 := hbend (Real.pi / 2)
  have h45 := hbend (Real.pi / 4)
  have hm45 := hbend (-(Real.pi / 4))
  simp only [bendForm, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_neg, Real.sin_neg] at h0 h90 h45 hm45
  have hsq2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hmul2 : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
    rw [← sq, hsq2]
  have h45_v : (a₁ + a₂) / 2 + b = a₁ * (Real.sqrt 2 / 2) ^ 2 +
      2 * b * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) + a₂ * (Real.sqrt 2 / 2) ^ 2 := by
    rw [hsq2, mul_assoc (2 * b), hmul2]; ring
  have hm45_v : (a₁ + a₂) / 2 - b = a₁ * (Real.sqrt 2 / 2) ^ 2 +
      2 * b * (Real.sqrt 2 / 2) * -(Real.sqrt 2 / 2) + a₂ * (-(Real.sqrt 2 / 2)) ^ 2 := by
    rw [neg_sq, hsq2, mul_neg, mul_assoc (2 * b), hmul2]; ring
  have hb_hi : b ≤ κ_max := by nlinarith [h45.2, h45_v]
  have hb_lo : -κ_max ≤ b := by nlinarith [hm45.2, hm45_v]
  refine ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, abs_le.2 ⟨by nlinarith, by nlinarith⟩,
    abs_le.2 ⟨hb_lo, hb_hi⟩⟩

/-- The `𝒳` weight `‖u₀‖² + ρ ‖u₁‖² + ρ² ‖u₂‖²` in the frame `η = (e, 0)`, with
`ρ = |z|² / (|z|² + e²)` and `(u₀, u₁, u₂) = (u₂₂, u₅, u₁₁)`. -/
noncomputable def xWeightSq (F ξ e : ℝ) (u₁₁ u₂₂ u₅ : ℂ) : ℝ :=
  let ρ := ‖zParam F ξ‖ ^ 2 / (‖zParam F ξ‖ ^ 2 + e ^ 2)
  ‖u₂₂‖ ^ 2 + ρ * ‖u₅‖ ^ 2 + ρ ^ 2 * ‖u₁₁‖ ^ 2

/-- Size of the test vector in the far regime `|z| ≤ e`: `‖y‖² ≤ (4 + 80 K²) X`, `K = κ_max/F`. -/
theorem normSq6_normalGaugeTestVec_le {F κ_max a₁ a₂ b ξ e : ℝ} (hF : 0 < F)
    (ha₁ : |a₁| ≤ κ_max) (ha₂ : |a₂| ≤ κ_max) (hb : |b| ≤ κ_max)
    (hze : ‖zParam F ξ‖ ≤ e) (u₁₁ u₂₂ u₅ : ℂ) :
    normSq6 (normalGaugeTestVec F a₁ a₂ b ξ e u₁₁ u₂₂ u₅) ≤
      (4 + 80 * (κ_max / F) ^ 2) * xWeightSq F ξ e u₁₁ u₂₂ u₅ := by
  set n : ℝ := ‖zParam F ξ‖ with hn
  have hnF : F ≤ n := le_norm_zParam hF ξ
  have hnp : 0 < n := lt_of_lt_of_le hF hnF
  have hep : 0 < e := lt_of_lt_of_le hnp hze
  set ρ : ℝ := n ^ 2 / (n ^ 2 + e ^ 2) with hρ
  have hR : 0 < n ^ 2 + e ^ 2 := by positivity
  have he2 : 0 < e ^ 2 := by positivity
  have hne : n ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ hnp.le hze 2
  set s : ℝ := n ^ 2 / e ^ 2 with hs
  set t : ℝ := n / e ^ 2 with ht
  have hs0 : 0 ≤ s := by positivity
  have ht0 : 0 ≤ t := by positivity
  have r1 : s ≤ 2 * ρ := by
    rw [hs, hρ, div_le_iff₀ he2, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hR]
    nlinarith
  have r2 : t ≤ 2 * ρ / F := by
    have hts : t * n = s := by rw [ht, hs]; field_simp
    rw [le_div_iff₀ hF]
    have : t * F ≤ t * n := mul_le_mul_of_nonneg_left hnF ht0
    linarith
  have hκ0 : 0 ≤ κ_max := (abs_nonneg a₁).trans ha₁
  set K : ℝ := κ_max / F with hK
  have hK0 : 0 ≤ K := div_nonneg hκ0 hF.le
  have hρ0 : 0 ≤ ρ := by positivity
  have hzn : ‖zParam F ξ‖ = n := rfl
  have hEn : ‖((e : ℝ) : ℂ)‖ = e := by rw [Complex.norm_real, Real.norm_of_nonneg hep.le]
  -- coefficient norms
  have k0 : ‖zParam F ξ ^ 2 / (e : ℂ) ^ 2‖ = s := by
    rw [norm_div, norm_pow, norm_pow, hzn, hEn]
  have k4 : ‖Complex.I * zParam F ξ / (e : ℂ)‖ ^ 2 = s := by
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, hzn, hEn, div_pow]
  have kgen : ∀ m : ℝ, ‖(m : ℂ) * zParam F ξ / (e : ℂ) ^ 2‖ = |m| * t := by
    intro m
    rw [norm_div, norm_mul, norm_pow, hzn, hEn, Complex.norm_real, Real.norm_eq_abs, ht,
      mul_div_assoc]
  have hmt : ∀ m : ℝ, |m| ≤ 2 * Real.sqrt 2 * κ_max →
      (|m| * t) ^ 2 ≤ 32 * K ^ 2 * ρ ^ 2 := by
    intro m hm
    have h1 : |m| * t ≤ 2 * Real.sqrt 2 * κ_max * (2 * ρ / F) :=
      mul_le_mul hm r2 ht0 (by positivity)
    have h2 : (|m| * t) ^ 2 ≤ (2 * Real.sqrt 2 * κ_max * (2 * ρ / F)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (2 * Real.sqrt 2 * κ_max * (2 * ρ / F)) ^ 2 = 32 * K ^ 2 * ρ ^ 2 := by
      rw [hK]; field_simp
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    linarith
  have hmt2 : ∀ m : ℝ, |m| ≤ 2 * κ_max → (|m| * t) ^ 2 ≤ 16 * K ^ 2 * ρ ^ 2 := by
    intro m hm
    have h1 : |m| * t ≤ 2 * κ_max * (2 * ρ / F) := mul_le_mul hm r2 ht0 (by positivity)
    have h2 : (|m| * t) ^ 2 ≤ (2 * κ_max * (2 * ρ / F)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (2 * κ_max * (2 * ρ / F)) ^ 2 = 16 * K ^ 2 * ρ ^ 2 := by
      rw [hK]; field_simp; ring
    linarith
  have hs2 : 1 ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have ha₁' : |2 * a₁| ≤ 2 * κ_max := by rw [abs_mul]; norm_num; linarith
  have ha₂' : |2 * a₂| ≤ 2 * κ_max := by rw [abs_mul]; norm_num; linarith
  have hb' : |2 * Real.sqrt 2 * b| ≤ 2 * Real.sqrt 2 * κ_max := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.sqrt 2)]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  -- components
  have e0 : normalGaugeTestVec F a₁ a₂ b ξ e u₁₁ u₂₂ u₅ 0 =
      -(zParam F ξ ^ 2 / (e : ℂ) ^ 2) * u₁₁ := rfl
  have e1 : normalGaugeTestVec F a₁ a₂ b ξ e u₁₁ u₂₂ u₅ 1 =
      (((2 * a₁ : ℝ)) : ℂ) * zParam F ξ / (e : ℂ) ^ 2 * u₁₁ := by
    change 2 * (a₁ : ℂ) * zParam F ξ / (e : ℂ) ^ 2 * u₁₁ = _; push_cast; ring
  have e2 : normalGaugeTestVec F a₁ a₂ b ξ e u₁₁ u₂₂ u₅ 2 =
      u₂₂ + (((2 * a₂ : ℝ)) : ℂ) * zParam F ξ / (e : ℂ) ^ 2 * u₁₁ := by
    change u₂₂ + 2 * (a₂ : ℂ) * zParam F ξ / (e : ℂ) ^ 2 * u₁₁ = _; push_cast; ring
  have e3 : normalGaugeTestVec F a₁ a₂ b ξ e u₁₁ u₂₂ u₅ 3 = 0 := rfl
  have e4 : normalGaugeTestVec F a₁ a₂ b ξ e u₁₁ u₂₂ u₅ 4 =
      -(Complex.I * zParam F ξ / (e : ℂ)) * u₅ := rfl
  have e5 : normalGaugeTestVec F a₁ a₂ b ξ e u₁₁ u₂₂ u₅ 5 =
      (((2 * Real.sqrt 2 * b : ℝ)) : ℂ) * zParam F ξ / (e : ℂ) ^ 2 * u₁₁ := by
    change 2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) * zParam F ξ / (e : ℂ) ^ 2 * u₁₁ = _
    push_cast; ring
  have n0 : ‖normalGaugeTestVec F a₁ a₂ b ξ e u₁₁ u₂₂ u₅ 0‖ ^ 2 ≤ 4 * (ρ ^ 2 * ‖u₁₁‖ ^ 2) := by
    rw [e0, norm_mul, norm_neg, k0, mul_pow]
    have : s ^ 2 ≤ (2 * ρ) ^ 2 := pow_le_pow_left₀ hs0 r1 2
    nlinarith only [this, sq_nonneg ‖u₁₁‖]
  have n1 : ‖normalGaugeTestVec F a₁ a₂ b ξ e u₁₁ u₂₂ u₅ 1‖ ^ 2 ≤
      16 * K ^ 2 * (ρ ^ 2 * ‖u₁₁‖ ^ 2) := by
    rw [e1, norm_mul, kgen, mul_pow]
    nlinarith only [hmt2 _ ha₁', sq_nonneg ‖u₁₁‖]
  have n2a : ‖(((2 * a₂ : ℝ)) : ℂ) * zParam F ξ / (e : ℂ) ^ 2 * u₁₁‖ ^ 2 ≤
      16 * K ^ 2 * (ρ ^ 2 * ‖u₁₁‖ ^ 2) := by
    rw [norm_mul, kgen, mul_pow]
    nlinarith only [hmt2 _ ha₂', sq_nonneg ‖u₁₁‖]
  have n2 : ‖normalGaugeTestVec F a₁ a₂ b ξ e u₁₁ u₂₂ u₅ 2‖ ^ 2 ≤
      2 * ‖u₂₂‖ ^ 2 + 32 * K ^ 2 * (ρ ^ 2 * ‖u₁₁‖ ^ 2) := by
    rw [e2]
    set v := (((2 * a₂ : ℝ)) : ℂ) * zParam F ξ / (e : ℂ) ^ 2 * u₁₁
    have h := norm_add_le u₂₂ v
    have h' : ‖u₂₂ + v‖ ^ 2 ≤ (‖u₂₂‖ + ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith only [h', sq_nonneg (‖u₂₂‖ - ‖v‖), n2a]
  have n4 : ‖normalGaugeTestVec F a₁ a₂ b ξ e u₁₁ u₂₂ u₅ 4‖ ^ 2 ≤ 2 * (ρ * ‖u₅‖ ^ 2) := by
    rw [e4, norm_mul, norm_neg, mul_pow, k4]
    nlinarith [sq_nonneg ‖u₅‖]
  have n5 : ‖normalGaugeTestVec F a₁ a₂ b ξ e u₁₁ u₂₂ u₅ 5‖ ^ 2 ≤
      32 * K ^ 2 * (ρ ^ 2 * ‖u₁₁‖ ^ 2) := by
    rw [e5, norm_mul, kgen, mul_pow]
    nlinarith only [hmt _ hb', sq_nonneg ‖u₁₁‖]
  have hX : xWeightSq F ξ e u₁₁ u₂₂ u₅ = ‖u₂₂‖ ^ 2 + ρ * ‖u₅‖ ^ 2 + ρ ^ 2 * ‖u₁₁‖ ^ 2 := rfl
  rw [hX]
  unfold normSq6
  rw [e3, norm_zero]
  have hA : 0 ≤ ρ ^ 2 * ‖u₁₁‖ ^ 2 := by positivity
  have hB : 0 ≤ ρ * ‖u₅‖ ^ 2 := by positivity
  have hC := sq_nonneg ‖u₂₂‖
  have hKA : 0 ≤ K ^ 2 * (ρ ^ 2 * ‖u₁₁‖ ^ 2) := by positivity
  have hKB : 0 ≤ K ^ 2 * (ρ * ‖u₅‖ ^ 2) := by positivity
  have hKC : 0 ≤ K ^ 2 * ‖u₂₂‖ ^ 2 := by positivity
  have hexp : (4 + 80 * K ^ 2) * (‖u₂₂‖ ^ 2 + ρ * ‖u₅‖ ^ 2 + ρ ^ 2 * ‖u₁₁‖ ^ 2) =
      4 * ‖u₂₂‖ ^ 2 + 4 * (ρ * ‖u₅‖ ^ 2) + 4 * (ρ ^ 2 * ‖u₁₁‖ ^ 2) +
        80 * (K ^ 2 * ‖u₂₂‖ ^ 2) + 80 * (K ^ 2 * (ρ * ‖u₅‖ ^ 2)) +
        80 * (K ^ 2 * (ρ ^ 2 * ‖u₁₁‖ ^ 2)) := by ring
  have hn1 : 16 * K ^ 2 * (ρ ^ 2 * ‖u₁₁‖ ^ 2) = 16 * (K ^ 2 * (ρ ^ 2 * ‖u₁₁‖ ^ 2)) := by ring
  have hn2 : 32 * K ^ 2 * (ρ ^ 2 * ‖u₁₁‖ ^ 2) = 32 * (K ^ 2 * (ρ ^ 2 * ‖u₁₁‖ ^ 2)) := by ring
  rw [hn1] at n1; rw [hn2] at n2 n5
  rw [hexp]
  linarith

/-- Near regime `e ≤ |z|`: `ρ ≥ 1/2`, so `‖u‖² ≤ 4 X`. -/
theorem normSq6_normalGaugeVec_le {F ξ e : ℝ} (hF : 0 < F) (hez : e ≤ ‖zParam F ξ‖)
    (he : 0 ≤ e) (u₁₁ u₂₂ u₅ : ℂ) :
    normSq6 (normalGaugeVec u₁₁ u₂₂ u₅) ≤ 4 * xWeightSq F ξ e u₁₁ u₂₂ u₅ := by
  set n : ℝ := ‖zParam F ξ‖ with hn
  have hnp : 0 < n := norm_zParam_pos hF ξ
  set ρ : ℝ := n ^ 2 / (n ^ 2 + e ^ 2) with hρ
  have hρh : 1 / 2 ≤ ρ := by
    rw [hρ, le_div_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ he hez 2]
  unfold normSq6 normalGaugeVec xWeightSq
  dsimp only
  rw [← hn, ← hρ]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have h1 : 1 / 4 ≤ ρ ^ 2 := by nlinarith
  nlinarith [sq_nonneg ‖u₁₁‖, sq_nonneg ‖u₂₂‖, sq_nonneg ‖u₅‖]

/-! ## Section 3b: the quadratic-form bound with an explicit constant -/

private lemma arcsin_half_eq : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
  rw [← Real.sin_pi_div_six,
    Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

private lemma norm_sq_add_le_two (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h := norm_add_le x y
  nlinarith only [h, sq_nonneg (‖x‖ - ‖y‖), norm_nonneg x, norm_nonneg y, norm_nonneg (x + y)]


private lemma scatNormalQuad_ge_sin_sub' {F κ_min a₁ a₂ b ξ e : ℝ}
    (hF : 0 < F) (hκmin : 0 < κ_min)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))
    (heΛ : 2 * ‖zParam F ξ‖ ≤ e) (u : Fin 6 → ℂ) :
    Real.exp (-(F / (2 * κ_min))) / e *
      (∫ s in (-1 : ℝ)..1,
        ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin ((‖zParam F ξ‖ / e) * s)) u‖ ^ 2) ≤
      scatNormalQuad F a₁ a₂ b ξ e 0 u := by
  set z := zParam F ξ
  have hzp : 0 < ‖z‖ := norm_zParam_pos hF ξ
  have hep : 0 < e := by linarith
  set ε : ℝ := ‖z‖ / e
  have hεp : 0 < ε := div_pos hzp hep
  have hεhalf : ε ≤ 1 / 2 := (div_le_iff₀ hep).2 (by linarith)
  set α : ℝ := Real.arcsin ε
  have hαp : 0 < α := Real.arcsin_pos.2 hεp
  have hα_le : α ≤ Real.pi / 6 := by
    rw [← arcsin_half_eq]; exact Real.arcsin_le_arcsin hεhalf
  unfold scatNormalQuad
  set fθ : ℝ → ℝ := fun θ =>
    (1 / ‖z‖) * Real.exp (-(F * (e * Real.cos θ + 0 * Real.sin θ) ^ 2) /
      (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖z‖ ^ 2)) *
      ‖rayEval F a₁ a₂ b ξ e 0 θ u‖ ^ 2
  have hrc : Continuous (fun θ : ℝ => rayEval F a₁ a₂ b ξ e 0 θ u) := by
    simp_rw [rayEval_rotated_eq_trig]; fun_prop
  have hfθ_cont : Continuous fθ := by
    have hbc : Continuous (fun θ : ℝ => bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) := by
      unfold bendForm; fun_prop
    have hbne : ∀ θ, 2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖z‖ ^ 2 ≠ 0 := fun θ =>
      (mul_pos (mul_pos two_pos (lt_of_lt_of_le hκmin (hbend θ))) (sq_pos_of_pos hzp)).ne'
    exact Continuous.mul (Continuous.mul continuous_const
      (Real.continuous_exp.comp ((continuous_const.mul ((continuous_const.mul Real.continuous_cos
        |>.add (continuous_const.mul Real.continuous_sin)).pow 2)).neg.div
        ((continuous_const.mul hbc).mul continuous_const) hbne)))
      (hrc.norm.pow 2)
  have hfθ_nn : ∀ θ, 0 ≤ fθ θ := fun θ => by dsimp only [fθ]; positivity
  have hrest : ∫ θ in (Real.pi / 2 - α)..(Real.pi / 2 + α), fθ θ ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), fθ θ := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hfθ_cont.intervalIntegrable (μ := volume) 0 (Real.pi / 2 - α))
      (hfθ_cont.intervalIntegrable (μ := volume) (Real.pi / 2 - α) (Real.pi / 2 + α))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hfθ_cont.intervalIntegrable (μ := volume) 0 (Real.pi / 2 + α))
      (hfθ_cont.intervalIntegrable (μ := volume) (Real.pi / 2 + α) (2 * Real.pi))
    have hn1 : 0 ≤ ∫ θ in (0 : ℝ)..(Real.pi / 2 - α), fθ θ :=
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) (fun θ _ => hfθ_nn θ)
    have hn2 : 0 ≤ ∫ θ in (Real.pi / 2 + α)..(2 * Real.pi), fθ θ :=
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) (fun θ _ => hfθ_nn θ)
    linarith only [h1, h2, hn1, hn2]
  have hshift : ∫ θ in (Real.pi / 2 - α)..(Real.pi / 2 + α), fθ θ =
      ∫ t in (-α)..α, fθ (Real.pi / 2 - t) := by
    rw [intervalIntegral.integral_comp_sub_left fθ (Real.pi / 2) (a := -α) (b := α)]
    simp [sub_neg_eq_add]
  set g_u : ℝ → ℝ := fun y =>
    ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin y) u‖ ^ 2
  have hg_cont : Continuous g_u :=
    (hrc.comp (continuous_const.sub Real.continuous_arcsin)).norm.pow 2
  have hpt : ∀ t ∈ Set.Icc (-α) α,
      (Real.exp (-(F / (2 * κ_min))) / ‖z‖) * (g_u (Real.sin t) * Real.cos t) ≤
        fθ (Real.pi / 2 - t) := by
    intro t ht
    have ht_half : -(Real.pi / 2) ≤ t ∧ t ≤ Real.pi / 2 :=
      ⟨by linarith [ht.1, hα_le, Real.pi_pos], by linarith [ht.2, hα_le, Real.pi_pos]⟩
    have hsin_le : |Real.sin t| ≤ ε := by
      have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [hα_le, Real.pi_pos]) ht_half.2 ht.1
      have h2 := Real.sin_le_sin_of_le_of_le_pi_div_two
        ht_half.1 (by linarith [hα_le, Real.pi_pos]) ht.2
      rw [Real.sin_neg, Real.sin_arcsin (by linarith) (by linarith)] at h1
      rw [Real.sin_arcsin (by linarith) (by linarith)] at h2
      exact abs_le.2 ⟨h1, h2⟩
    have hEq : g_u (Real.sin t) = ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - t) u‖ ^ 2 := by
      dsimp only [g_u]; rw [Real.arcsin_sin ht_half.1 ht_half.2]
    have hExp : Real.exp (-(F / (2 * κ_min))) ≤
        Real.exp (-(F * (e * Real.cos (Real.pi / 2 - t) +
          0 * Real.sin (Real.pi / 2 - t)) ^ 2) /
          (2 * bendForm a₁ a₂ b (Real.cos (Real.pi / 2 - t))
            (Real.sin (Real.pi / 2 - t)) * ‖z‖ ^ 2)) := by
      apply Real.exp_le_exp.2
      rw [Real.cos_pi_div_two_sub, zero_mul, add_zero, neg_div, neg_le_neg_iff]
      have hκt : κ_min ≤ bendForm a₁ a₂ b (Real.sin t) (Real.sin (Real.pi / 2 - t)) := by
        simpa [Real.cos_pi_div_two_sub] using hbend (Real.pi / 2 - t)
      have hnum : (e * Real.sin t) ^ 2 ≤ ‖z‖ ^ 2 := by
        have h1 : |e * Real.sin t| ≤ ‖z‖ := by
          rw [abs_mul, abs_of_pos hep]
          exact (mul_le_mul_of_nonneg_left hsin_le hep.le).trans_eq (mul_div_cancel₀ _ hep.ne')
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rwa [sq_abs] at h2
      calc F * (e * Real.sin t) ^ 2 /
            (2 * bendForm a₁ a₂ b (Real.sin t) (Real.sin (Real.pi / 2 - t)) * ‖z‖ ^ 2)
          ≤ F * ‖z‖ ^ 2 / (2 * κ_min * ‖z‖ ^ 2) := by gcongr
        _ = F / (2 * κ_min) := by field_simp [hzp.ne']
    rw [hEq]; dsimp only [fθ]
    calc (Real.exp (-(F / (2 * κ_min))) / ‖z‖) *
          (‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - t) u‖ ^ 2 * Real.cos t)
        ≤ (Real.exp (-(F / (2 * κ_min))) / ‖z‖) *
            ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - t) u‖ ^ 2 := by
          gcongr; exact mul_le_of_le_one_right (sq_nonneg _) (Real.cos_le_one t)
      _ = (1 / ‖z‖) * Real.exp (-(F / (2 * κ_min))) *
            ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - t) u‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hsub1 : ∫ t in (-α)..α, g_u (Real.sin t) * Real.cos t = ∫ y in (-ε)..ε, g_u y := by
    have h := intervalIntegral.integral_comp_mul_deriv
      (f := Real.sin) (f' := Real.cos) (g := g_u) (a := -α) (b := α)
      (fun t _ => Real.hasDerivAt_sin t) Real.continuous_cos.continuousOn hg_cont
    rw [Real.sin_neg, Real.sin_arcsin (by linarith) (by linarith)] at h
    exact h
  have hsub2 : ∫ y in (-ε)..ε, g_u y = ε * ∫ s in (-1 : ℝ)..1, g_u (ε * s) := by
    have h := intervalIntegral.integral_comp_mul_left (f := g_u) hεp.ne' (a := -1) (b := 1)
    rw [h, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hεp.ne', one_mul, mul_neg, mul_one]
  have hmono_int : (Real.exp (-(F / (2 * κ_min))) / ‖z‖) *
      ∫ t in (-α)..α, g_u (Real.sin t) * Real.cos t ≤
      ∫ t in (-α)..α, fθ (Real.pi / 2 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith)
      ((continuous_const.mul ((hg_cont.comp Real.continuous_sin).mul
        Real.continuous_cos)).intervalIntegrable _ _)
      ((hfθ_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _) hpt
  have hcoef : (Real.exp (-(F / (2 * κ_min))) / ‖z‖) * ε =
      Real.exp (-(F / (2 * κ_min))) / e := by
    dsimp only [ε]; field_simp [hzp.ne', hep.ne']
  calc Real.exp (-(F / (2 * κ_min))) / e * ∫ s in (-1 : ℝ)..1, g_u (ε * s)
      = (Real.exp (-(F / (2 * κ_min))) / ‖z‖) * (ε * ∫ s in (-1 : ℝ)..1, g_u (ε * s)) := by
        rw [← mul_assoc, hcoef]
    _ = (Real.exp (-(F / (2 * κ_min))) / ‖z‖) *
          ∫ t in (-α)..α, g_u (Real.sin t) * Real.cos t := by rw [← hsub2, ← hsub1]
    _ ≤ ∫ t in (-α)..α, fθ (Real.pi / 2 - t) := hmono_int
    _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), fθ θ := by rw [← hshift]; exact hrest

/-! ## Section 5: Regime A (`e ≤ Λ₀ ‖z‖`) and Regime B (`e ≥ Λ₀ ‖z‖`) Coercivity -/


private lemma rayEval_normalGauge' (F a₁ a₂ b ξ e θ : ℝ) (u₁₁ u₂₂ u₅ : ℂ) :
    rayEval F a₁ a₂ b ξ e 0 θ (normalGaugeVec u₁₁ u₂₂ u₅) =
      u₁₁ * ((Real.cos θ ^ 2 : ℝ) : ℂ) +
      ((Real.sqrt 2 : ℝ) : ℂ) * u₅ * ((Real.cos θ * Real.sin θ : ℝ) : ℂ) +
      u₂₂ * ((Real.sin θ ^ 2 : ℝ) : ℂ) := by
  unfold rayEval rayVec normalGaugeVec
  dsimp only; push_cast; ring

/-- Helper: even/odd parity decomposition on `[-1, 1]` for the `3 × 3` normal-gauge symbol. -/
private lemma normalGauge_even_odd_bound' {F a₁ a₂ b ξ e : ℝ}
    (hF : 0 < F) (heΛ : 2 * ‖zParam F ξ‖ ≤ e) (u₁₁ u₂₂ u₅ : ℂ) :
    let ε := ‖zParam F ξ‖ / e
    (1 / 14 : ℝ) * (ε ^ 4 * ‖u₁₁‖ ^ 2 + ‖u₂₂‖ ^ 2 + ε ^ 2 * ‖u₅‖ ^ 2) ≤
      ∫ s in (-1 : ℝ)..1,
        ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin (ε * s))
          (normalGaugeVec u₁₁ u₂₂ u₅)‖ ^ 2 := by
  intro ε
  have hzp : 0 < ‖zParam F ξ‖ := norm_zParam_pos hF ξ
  have hep : 0 < e := by linarith
  have hεp : 0 < ε := div_pos hzp hep
  have hεhalf : ε ≤ 1 / 2 := (div_le_iff₀ hep).2 (by linarith)
  set u := normalGaugeVec u₁₁ u₂₂ u₅
  set ev : ℝ → ℂ := fun s => u₂₂ + (((ε ^ 2 : ℝ) : ℂ) * (u₁₁ - u₂₂)) * ((s ^ 2 : ℝ) : ℂ)
  set od : ℝ → ℂ := fun s =>
    ((Real.sqrt 2 : ℝ) : ℂ) * (ε : ℂ) * u₅ * ((s * Real.sqrt (1 - (ε * s) ^ 2) : ℝ) : ℂ)
  have hsplit : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin (ε * s)) u = ev s + od s := by
    intro s hs
    have hs1 : -1 ≤ ε * s ∧ ε * s ≤ 1 := by
      have : |ε * s| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos hεp]
        exact (mul_le_mul_of_nonneg_left (abs_le.2 hs) hεp.le).trans (by linarith)
      exact abs_le.1 (this.trans (by norm_num))
    dsimp only [u]
    rw [rayEval_normalGauge', Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
      Real.sin_arcsin hs1.1 hs1.2, Real.cos_arcsin,
      Real.sq_sqrt (by nlinarith only [hs1.1, hs1.2])]
    dsimp only [ev, od]; push_cast; ring
  have hsymm : ∀ s : ℝ,
      (‖ev s + od s‖ ^ 2 + ‖ev (-s) + od (-s)‖ ^ 2) / 2 = ‖ev s‖ ^ 2 + ‖od s‖ ^ 2 := by
    intro s
    have hev : ev (-s) = ev s := by dsimp only [ev]; simp
    have hod : od (-s) = -od s := by dsimp only [od]; simp
    rw [hev, hod, ← sub_eq_add_neg]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im]
    ring
  have hcont_ev : Continuous (fun s : ℝ => ‖ev s‖ ^ 2) := by dsimp only [ev]; fun_prop
  have hcont_od : Continuous (fun s : ℝ => ‖od s‖ ^ 2) := by dsimp only [od]; fun_prop
  let hfn : ℝ → ℝ := fun s =>
    ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin (ε * s)) u‖ ^ 2
  have hcont_ray : Continuous hfn := by
    have hrc : Continuous (fun θ : ℝ => rayEval F a₁ a₂ b ξ e 0 θ u) := by
      dsimp only [u]; simp_rw [rayEval_normalGauge']; fun_prop
    exact (hrc.comp (continuous_const.sub
      (Real.continuous_arcsin.comp (continuous_const.mul continuous_id)))).norm.pow 2
  have hI_eq : ∫ s in (-1 : ℝ)..1, hfn s =
      (∫ s in (-1 : ℝ)..1, ‖ev s‖ ^ 2) + ∫ s in (-1 : ℝ)..1, ‖od s‖ ^ 2 := by
    have hneg : ∫ s in (-1 : ℝ)..1, hfn (-s) = ∫ s in (-1 : ℝ)..1, hfn s := by
      simp [intervalIntegral.integral_comp_neg]
    have havg : ∫ s in (-1 : ℝ)..1, hfn s =
        ∫ s in (-1 : ℝ)..1, (hfn s + hfn (-s)) / 2 := by
      have hi1 : IntervalIntegrable hfn volume (-1) 1 := hcont_ray.intervalIntegrable (-1) 1
      have hi2 : IntervalIntegrable (fun s => hfn (-s)) volume (-1) 1 :=
        (hcont_ray.comp continuous_neg).intervalIntegrable (-1) 1
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add hi1 hi2, hneg]
      ring
    rw [havg, ← intervalIntegral.integral_add (hcont_ev.intervalIntegrable (-1) 1)
      (hcont_od.intervalIntegrable (-1) 1)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
    have hms : -s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    dsimp only [hfn]
    rw [hsplit s hs, hsplit (-s) hms, hsymm s]
  change (1 / 14 : ℝ) * (ε ^ 4 * ‖u₁₁‖ ^ 2 + ‖u₂₂‖ ^ 2 + ε ^ 2 * ‖u₅‖ ^ 2) ≤
    ∫ s in (-1 : ℝ)..1, hfn s
  rw [hI_eq]
  have hev_low : (1 / 14 : ℝ) * (ε ^ 4 * ‖u₁₁‖ ^ 2 + ‖u₂₂‖ ^ 2) ≤
      ∫ s in (-1 : ℝ)..1, ‖ev s‖ ^ 2 := by
    have hp := integral_poly2_Icc_ge u₂₂ 0 (((ε ^ 2 : ℝ) : ℂ) * (u₁₁ - u₂₂))
    have hev_eq : ∀ s : ℝ, u₂₂ + 0 * (s : ℂ) +
        (((ε ^ 2 : ℝ) : ℂ) * (u₁₁ - u₂₂)) * ((s ^ 2 : ℝ) : ℂ) = ev s := fun s => by
      dsimp only [ev]; ring
    simp_rw [hev_eq] at hp
    have hu11 : ε ^ 4 * ‖u₁₁‖ ^ 2 ≤
        2 * ‖((ε ^ 2 : ℝ) : ℂ) * (u₁₁ - u₂₂)‖ ^ 2 + (1 / 8) * ‖u₂₂‖ ^ 2 := by
      have h1 : ((ε ^ 2 : ℝ) : ℂ) * u₁₁ =
          ((ε ^ 2 : ℝ) : ℂ) * (u₁₁ - u₂₂) + ((ε ^ 2 : ℝ) : ℂ) * u₂₂ := by ring
      have h2 := norm_sq_add_le_two (((ε ^ 2 : ℝ) : ℂ) * (u₁₁ - u₂₂))
        (((ε ^ 2 : ℝ) : ℂ) * u₂₂)
      rw [← h1] at h2
      have hn1 : ‖((ε ^ 2 : ℝ) : ℂ) * u₁₁‖ ^ 2 = ε ^ 4 * ‖u₁₁‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ε), mul_pow]; ring
      have hn2 : ‖((ε ^ 2 : ℝ) : ℂ) * u₂₂‖ ^ 2 = ε ^ 4 * ‖u₂₂‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ε), mul_pow]; ring
      rw [hn1, hn2] at h2
      have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith only [hεhalf, hεp]
      have hε4 : ε ^ 4 ≤ 1 / 16 := by nlinarith only [hε2, sq_nonneg ε]
      nlinarith only [h2, hε4, sq_nonneg ‖u₂₂‖]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero] at hp
    nlinarith only [hp, hu11, sq_nonneg ‖u₂₂‖, sq_nonneg ‖((ε ^ 2 : ℝ) : ℂ) * (u₁₁ - u₂₂)‖]
  have hod_low : ε ^ 2 * ‖u₅‖ ^ 2 ≤ ∫ s in (-1 : ℝ)..1, ‖od s‖ ^ 2 := by
    have hpt : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
        (3 / 2 : ℝ) * ε ^ 2 * ‖u₅‖ ^ 2 * s ^ 2 ≤ ‖od s‖ ^ 2 := by
      intro s hs
      have h1 : (3 / 4 : ℝ) ≤ 1 - (ε * s) ^ 2 := by
        have hs2 : s ^ 2 ≤ 1 := by nlinarith only [hs.1, hs.2]
        have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith only [hεhalf, hεp]
        rw [mul_pow]; nlinarith only [hs2, hε2, sq_nonneg s, sq_nonneg ε]
      have hsq : Real.sqrt (1 - ε ^ 2 * s ^ 2) ^ 2 = 1 - ε ^ 2 * s ^ 2 := by
        have h1' : 0 ≤ 1 - ε ^ 2 * s ^ 2 := by rw [← mul_pow]; linarith only [h1]
        exact Real.sq_sqrt h1'
      have hod_sq : ‖od s‖ ^ 2 = 2 * ε ^ 2 * ‖u₅‖ ^ 2 * s ^ 2 * (1 - (ε * s) ^ 2) := by
        dsimp only [od]
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
          Real.norm_of_nonneg hεp.le, Real.norm_eq_abs, mul_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs]
        rw [hsq]; ring
      rw [hod_sq]
      calc (3 / 2 : ℝ) * ε ^ 2 * ‖u₅‖ ^ 2 * s ^ 2
          = (2 * ε ^ 2 * ‖u₅‖ ^ 2 * s ^ 2) * (3 / 4) := by ring
        _ ≤ (2 * ε ^ 2 * ‖u₅‖ ^ 2 * s ^ 2) * (1 - (ε * s) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    have hm := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) (-1) 1)
      (hcont_od.intervalIntegrable (μ := volume) (-1) 1) hpt
    rw [intervalIntegral.integral_const_mul, integral_pow] at hm
    norm_num at hm; linarith only [hm]
  have h5_nn : 0 ≤ ε ^ 2 * ‖u₅‖ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith only [hev_low, hod_low, h5_nn]



/-- The explicit constant of the normal-gauge quadratic-form bound:
`c_Q(F, κ_min) = min (e^{-2F/κ_min} π/2) (e^{-F/(2κ_min)}/14)`. -/
noncomputable def ngQuadConst (F κ_min : ℝ) : ℝ :=
  min (Real.exp (-(F * 4) / (2 * κ_min)) * (Real.pi / 2)) (Real.exp (-(F / (2 * κ_min))) / 14)

lemma ngQuadConst_pos (F κ_min : ℝ) : 0 < ngQuadConst F κ_min :=
  lt_min (mul_pos (Real.exp_pos _) (half_pos Real.pi_pos)) (by positivity)

/-- `normalGauge_tangential_symbol_anisotropic_coercive` (#1669) with its constant made explicit.
Proof copied from that theorem (same file family, ATLAS), only the `∃ c` was opened. -/
theorem normalGauge_tangential_quad_ge_explicit
    {F κ_min κ_max : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (a₁ a₂ b ξ e : ℝ)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    (he0 : 0 ≤ e) (u₁₁ u₂₂ u₅ : ℂ) :
    ngQuadConst F κ_min / Real.sqrt (‖zParam F ξ‖ ^ 2 + e ^ 2) *
        ((‖zParam F ξ‖ ^ 2 / (‖zParam F ξ‖ ^ 2 + e ^ 2)) ^ 2 * ‖u₁₁‖ ^ 2 + ‖u₂₂‖ ^ 2 +
          (‖zParam F ξ‖ ^ 2 / (‖zParam F ξ‖ ^ 2 + e ^ 2)) * ‖u₅‖ ^ 2) ≤
      scatNormalQuad F a₁ a₂ b ξ e 0 (normalGaugeVec u₁₁ u₂₂ u₅) := by
  set wA : ℝ := Real.exp (-(F * 4) / (2 * κ_min)) * (Real.pi / 2)
  set wB : ℝ := Real.exp (-(F / (2 * κ_min))) / 14
  change min wA wB / _ * _ ≤ _
  set z := zParam F ξ
  set z2 := ‖z‖ ^ 2
  set R2 := z2 + e ^ 2
  set R := Real.sqrt R2
  have hzp : 0 < ‖z‖ := norm_zParam_pos hF ξ
  have hz2p : 0 < z2 := sq_pos_of_pos hzp
  have hR2p : 0 < R2 := by positivity
  have hRp : 0 < R := Real.sqrt_pos.2 hR2p
  set u := normalGaugeVec u₁₁ u₂₂ u₅
  by_cases hreg : e ≤ 2 * ‖z‖
  · have hExp : ∀ θ : ℝ, Real.exp (-(F * 4) / (2 * κ_min)) ≤
        Real.exp (-(F * (e * Real.cos θ + 0 * Real.sin θ) ^ 2) /
          (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * z2)) := by
      intro θ
      apply Real.exp_le_exp.2
      rw [neg_div, neg_div, neg_le_neg_iff]
      have hκθ := (hbend θ).1
      have hnum : (e * Real.cos θ + 0 * Real.sin θ) ^ 2 ≤ 4 * z2 := by
        rw [zero_mul, add_zero]
        have h1 : |e * Real.cos θ| ≤ 2 * ‖z‖ := by
          rw [abs_mul, abs_of_nonneg he0]
          exact (mul_le_of_le_one_right he0 (Real.abs_cos_le_one θ)).trans hreg
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs] at h2
        have h3 : (2 * ‖z‖) ^ 2 = 4 * z2 := by dsimp only [z2]; ring
        linarith only [h2, h3]
      calc F * (e * Real.cos θ + 0 * Real.sin θ) ^ 2 /
            (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * z2)
          ≤ F * (4 * z2) / (2 * κ_min * z2) := by gcongr
        _ = F * 4 / (2 * κ_min) := by field_simp [hz2p.ne']
    have hrc : Continuous (fun θ : ℝ => rayEval F a₁ a₂ b ξ e 0 θ u) := by
      dsimp only [u]; simp_rw [rayEval_normalGauge']; fun_prop
    have hint_rhs : IntervalIntegrable (fun θ : ℝ =>
        (1 / ‖z‖) * Real.exp (-(F * (e * Real.cos θ + 0 * Real.sin θ) ^ 2) /
          (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * z2)) *
          ‖rayEval F a₁ a₂ b ξ e 0 θ u‖ ^ 2) volume 0 (2 * Real.pi) := by
      refine Continuous.intervalIntegrable ?_ _ _
      have hbc : Continuous (fun θ : ℝ => bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) := by
        unfold bendForm; fun_prop
      have hbne : ∀ θ, 2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * z2 ≠ 0 := fun θ =>
        (mul_pos (mul_pos two_pos (lt_of_lt_of_le hκmin (hbend θ).1)) hz2p).ne'
      exact Continuous.mul (Continuous.mul continuous_const
        (Real.continuous_exp.comp ((continuous_const.mul ((continuous_const.mul Real.continuous_cos
          |>.add (continuous_const.mul Real.continuous_sin)).pow 2)).neg.div
          ((continuous_const.mul hbc).mul continuous_const) hbne)))
        (hrc.norm.pow 2)
    have hmono : (1 / ‖z‖) * Real.exp (-(F * 4) / (2 * κ_min)) *
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖rayEval F a₁ a₂ b ξ e 0 θ u‖ ^ 2) ≤
        scatNormalQuad F a₁ a₂ b ξ e 0 u := by
      unfold scatNormalQuad
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by positivity)
        ((continuous_const.mul (hrc.norm.pow 2)).intervalIntegrable _ _) hint_rhs fun θ _ => ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hExp θ) (by positivity)) (sq_nonneg _)
    have htrig : Real.pi / 2 * (‖u₁₁‖ ^ 2 + ‖u₅‖ ^ 2 + ‖u₂₂‖ ^ 2) ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖rayEval F a₁ a₂ b ξ e 0 θ u‖ ^ 2 := by
      dsimp only [u]; simp_rw [rayEval_normalGauge']; exact integral_quad_trig_ge u₁₁ u₅ u₂₂
    have hzR : ‖z‖ ≤ R := by rw [Real.le_sqrt hzp.le hR2p.le]; dsimp only [R2, z2]; nlinarith
    have h1R : 1 / R ≤ 1 / ‖z‖ := one_div_le_one_div_of_le hzp hzR
    have hrat : z2 / R2 ≤ 1 :=
      (div_le_one hR2p).2 (by dsimp only [R2]; nlinarith only [sq_nonneg e])
    have hrat2 : (z2 / R2) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ z2 / R2 := div_nonneg hz2p.le hR2p.le
      nlinarith only [hrat, h0]
    have hwt : (z2 / R2) ^ 2 * ‖u₁₁‖ ^ 2 + ‖u₂₂‖ ^ 2 + (z2 / R2) * ‖u₅‖ ^ 2 ≤
        ‖u₁₁‖ ^ 2 + ‖u₅‖ ^ 2 + ‖u₂₂‖ ^ 2 := by
      nlinarith only [hrat, hrat2, sq_nonneg ‖u₁₁‖, sq_nonneg ‖u₅‖]
    calc min wA wB / R * ((z2 / R2) ^ 2 * ‖u₁₁‖ ^ 2 + ‖u₂₂‖ ^ 2 + (z2 / R2) * ‖u₅‖ ^ 2)
        ≤ wA / R * (‖u₁₁‖ ^ 2 + ‖u₅‖ ^ 2 + ‖u₂₂‖ ^ 2) := by
          gcongr; exact min_le_left _ _
      _ = (1 / R) * Real.exp (-(F * 4) / (2 * κ_min)) *
            (Real.pi / 2 * (‖u₁₁‖ ^ 2 + ‖u₅‖ ^ 2 + ‖u₂₂‖ ^ 2)) := by dsimp only [wA]; ring
      _ ≤ (1 / ‖z‖) * Real.exp (-(F * 4) / (2 * κ_min)) *
            (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖rayEval F a₁ a₂ b ξ e 0 θ u‖ ^ 2) := by gcongr
      _ ≤ scatNormalQuad F a₁ a₂ b ξ e 0 u := hmono
  · have heΛ : 2 * ‖z‖ ≤ e := le_of_not_ge hreg
    have hep : 0 < e := by linarith
    set ε : ℝ := ‖z‖ / e
    have hsub_int := scatNormalQuad_ge_sin_sub' hF hκmin (fun θ => (hbend θ).1) heΛ u
    have heven_odd := normalGauge_even_odd_bound' (a₁ := a₁) (a₂ := a₂) (b := b) hF heΛ u₁₁ u₂₂ u₅
    have he_le_R : e ≤ R := by
      rw [Real.le_sqrt hep.le hR2p.le]; dsimp only [R2]; nlinarith only [hz2p]
    have hrat_le : z2 / R2 ≤ ε ^ 2 := by
      dsimp only [ε, z2, R2]; rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hep) (by nlinarith only [hz2p])
    have hrat2_le : (z2 / R2) ^ 2 ≤ ε ^ 4 := by
      have h := pow_le_pow_left₀ (div_nonneg hz2p.le hR2p.le) hrat_le 2
      rwa [← pow_mul] at h
    have hwt : (z2 / R2) ^ 2 * ‖u₁₁‖ ^ 2 + ‖u₂₂‖ ^ 2 + (z2 / R2) * ‖u₅‖ ^ 2 ≤
        ε ^ 4 * ‖u₁₁‖ ^ 2 + ‖u₂₂‖ ^ 2 + ε ^ 2 * ‖u₅‖ ^ 2 := by gcongr
    calc min wA wB / R * ((z2 / R2) ^ 2 * ‖u₁₁‖ ^ 2 + ‖u₂₂‖ ^ 2 + (z2 / R2) * ‖u₅‖ ^ 2)
        ≤ wB / R * (ε ^ 4 * ‖u₁₁‖ ^ 2 + ‖u₂₂‖ ^ 2 + ε ^ 2 * ‖u₅‖ ^ 2) := by
          gcongr; exact min_le_right _ _
      _ = (Real.exp (-(F / (2 * κ_min))) / R) *
            ((1 / 14 : ℝ) * (ε ^ 4 * ‖u₁₁‖ ^ 2 + ‖u₂₂‖ ^ 2 + ε ^ 2 * ‖u₅‖ ^ 2)) := by
          dsimp only [wB]; ring
      _ ≤ (Real.exp (-(F / (2 * κ_min))) / e) *
            (∫ s in (-1 : ℝ)..1,
              ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin (ε * s)) u‖ ^ 2) := by
          have h1 : Real.exp (-(F / (2 * κ_min))) / R ≤ Real.exp (-(F / (2 * κ_min))) / e := by
            gcongr
          exact mul_le_mul h1 heven_odd (by positivity) (by positivity)
      _ ≤ scatNormalQuad F a₁ a₂ b ξ e 0 u := hsub_int

/-! ## Section 10: Exact Frozen-Model `c_χ(κ) · π / κ` Weight Comparison -/


/-! ## Section 4: the frozen bound -/

/-- The explicit constant of the frozen bound (RULING 22: its `F`-dependence, stated alone):
`c(F) = w_min · c_Q(F, κ_min) / √(4 + 80 (κ_max/F)²)`, with
`c_Q = min (e^{-2F/κ_min} π/2) (e^{-F/(2κ_min)}/14)`. It degrades as `F → ∞` through `c_Q`
and as `F → 0` through `κ_max/F` (and through `w_min` when `w` is the `χ` weight). -/
noncomputable def ngFrozenConst (F κ_min κ_max w_min : ℝ) : ℝ :=
  w_min * ngQuadConst F κ_min / Real.sqrt (4 + 80 * (κ_max / F) ^ 2)

lemma ngFrozenConst_pos {F κ_min κ_max w_min : ℝ} (hw_min : 0 < w_min) :
    0 < ngFrozenConst F κ_min κ_max w_min := by
  unfold ngFrozenConst
  have := ngQuadConst_pos F κ_min
  have : 0 < Real.sqrt (4 + 80 * (κ_max / F) ^ 2) := Real.sqrt_pos.2 (by positivity)
  positivity

/-- The real-arithmetic step: `w_min (c₀/√R2) X ≤ √(Cy X) √N` gives `(w_min c₀/√Cy)² X ≤ R2 N`. -/
lemma sq_bound_of_chain {w_min c₀ R2 X Cy N : ℝ} (hR2 : 0 < R2) (hCy : 0 < Cy) (hX0 : 0 ≤ X)
    (hN0 : 0 ≤ N) (hw : 0 ≤ w_min) (hc₀ : 0 ≤ c₀)
    (hchain : w_min * (c₀ / Real.sqrt R2 * X) ≤ Real.sqrt (Cy * X) * Real.sqrt N) :
    (w_min * c₀ / Real.sqrt Cy) ^ 2 * X ≤ R2 * N := by
  have hL0 : 0 ≤ w_min * (c₀ / Real.sqrt R2 * X) := by positivity
  have hsq := pow_le_pow_left₀ hL0 hchain 2
  simp only [mul_pow] at hsq
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hN0] at hsq
  have hc2 : (c₀ / Real.sqrt R2) ^ 2 = c₀ ^ 2 / R2 := by
    rw [div_pow, Real.sq_sqrt hR2.le]
  rw [hc2] at hsq
  have hgoal : (w_min * c₀ / Real.sqrt Cy) ^ 2 = (w_min * c₀) ^ 2 / Cy := by
    rw [div_pow, Real.sq_sqrt hCy.le]
  rw [hgoal]
  rcases hX0.lt_or_eq with hXp | hX
  · have h1 : (w_min * c₀) ^ 2 * X * X ≤ (R2 * N * Cy) * X := by
      have h2 : w_min ^ 2 * (c₀ ^ 2 / R2 * X ^ 2) * R2 = (w_min * c₀) ^ 2 * X * X := by
        field_simp
      have h3 := mul_le_mul_of_nonneg_right hsq hR2.le
      rw [h2] at h3
      linarith
    have h4 := le_of_mul_le_mul_right h1 hXp
    rw [div_mul_eq_mul_div, div_le_iff₀ hCy]
    linarith
  · rw [← hX]; simp only [mul_zero]; positivity

/-- Weighted quadratic form dominates `w_min` times the unweighted one. -/
lemma scatNormalQuadWeighted_ge_min {F κ_min κ_max w_min a₁ a₂ b ξ e₁ e₂ : ℝ}
    (hF : 0 < F) (hκmin : 0 < κ_min)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {w : ℝ → ℝ}
    (hw_cont : Continuous (fun θ : ℝ => w (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))))
    (hw_bd : ∀ κ : ℝ, κ_min ≤ κ → κ ≤ κ_max → w_min ≤ w κ) (u : Fin 6 → ℂ) :
    w_min * scatNormalQuad F a₁ a₂ b ξ e₁ e₂ u ≤
      scatNormalQuadWeighted F a₁ a₂ b ξ e₁ e₂ w u := by
  have hnp : 0 < ‖zParam F ξ‖ := norm_zParam_pos hF ξ
  have hbase_c : Continuous (fun θ : ℝ =>
      (1 / ‖zParam F ξ‖) * Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
        (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2)) *
        ‖rayEval F a₁ a₂ b ξ e₁ e₂ θ u‖ ^ 2) := by
    have hbc : Continuous (fun θ : ℝ => bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) := by
      unfold bendForm; fun_prop
    have hbne : ∀ θ : ℝ,
        2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2 ≠ 0 :=
      fun θ => (mul_pos (mul_pos two_pos (lt_of_lt_of_le hκmin (hbend θ).1))
        (sq_pos_of_pos hnp)).ne'
    have hray : Continuous (fun θ : ℝ => rayEval F a₁ a₂ b ξ e₁ e₂ θ u) := by
      unfold rayEval; dsimp only
      have := continuous_rayVec_apply F a₁ a₂ b ξ e₁ e₂
      fun_prop
    exact (continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul ((continuous_const.mul Real.continuous_cos
        |>.add (continuous_const.mul Real.continuous_sin)).pow 2)).neg.div
        ((continuous_const.mul hbc).mul continuous_const) hbne))).mul (hray.norm.pow 2)
  unfold scatNormalQuadWeighted scatNormalQuad
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by positivity)
    ((hbase_c.intervalIntegrable _ _).const_mul w_min)
    ((hw_cont.mul hbase_c).intervalIntegrable _ _) fun θ _ => ?_
  exact mul_le_mul_of_nonneg_right (hw_bd _ (hbend θ).1 (hbend θ).2) (by positivity)

/-- Test vector in the frame `η = (e, 0)` with its size bound, both regimes. -/
theorem exists_testVec_axis {F κ_min κ_max a₁ a₂ b ξ e : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    (he : 0 ≤ e) (u₁₁ u₂₂ u₅ : ℂ) :
    ∃ y : Fin 6 → ℂ,
      (∀ θ : ℝ, rayEval F a₁ a₂ b ξ e 0 θ y =
        rayEval F a₁ a₂ b ξ e 0 θ (normalGaugeVec u₁₁ u₂₂ u₅)) ∧
      normSq6 y ≤ (4 + 80 * (κ_max / F) ^ 2) * xWeightSq F ξ e u₁₁ u₂₂ u₅ := by
  obtain ⟨ha₁, ha₂, hb⟩ := bend_coeff_bounds' (κ_max := κ_max)
    (fun θ => ⟨hκmin.le.trans (hbend θ).1, (hbend θ).2⟩)
  have hnp : 0 < ‖zParam F ξ‖ := norm_zParam_pos hF ξ
  have hX0 : 0 ≤ xWeightSq F ξ e u₁₁ u₂₂ u₅ := by unfold xWeightSq; dsimp only; positivity
  by_cases hze : ‖zParam F ξ‖ ≤ e
  · exact ⟨normalGaugeTestVec F a₁ a₂ b ξ e u₁₁ u₂₂ u₅,
      fun θ => rayEval_normalGaugeTestVec hF (lt_of_lt_of_le hnp hze).ne' a₁ a₂ b ξ θ _ _ _,
      normSq6_normalGaugeTestVec_le hF ha₁ ha₂ hb hze u₁₁ u₂₂ u₅⟩
  · refine ⟨normalGaugeVec u₁₁ u₂₂ u₅, fun _ => rfl, ?_⟩
    have h4 := normSq6_normalGaugeVec_le hF (le_of_not_ge hze) he u₁₁ u₂₂ u₅
    have hC4 : (4 : ℝ) ≤ 4 + 80 * (κ_max / F) ^ 2 := by
      have := sq_nonneg (κ_max / F); linarith
    exact h4.trans (mul_le_mul_of_nonneg_right hC4 hX0)

/-- **W6d′, frozen normal-gauge symbol bound, frame `η = (e, 0)`, explicit constant.**
For any weight `w ≥ w_min > 0` on `[κ_min, κ_max]`, with `c = ngFrozenConst F κ_min κ_max w_min`:
`c² (‖u⊥⊥‖² + ρ ‖u_η⊥‖² + ρ² ‖u_ηη‖²) ≤ (|z|² + e²) ‖a_N(ζ) u‖²`. -/
theorem normalGauge_frozen_symbol_lower_bound_axis
    {F κ_min κ_max w_min : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hw_min : 0 < w_min)
    (a₁ a₂ b ξ e : ℝ) (w : ℝ → ℝ)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    (hw_cont : Continuous (fun θ : ℝ => w (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))))
    (hw_bd : ∀ κ : ℝ, κ_min ≤ κ → κ ≤ κ_max → w_min ≤ w κ)
    (he : 0 ≤ e) (u₁₁ u₂₂ u₅ : ℂ) :
    ngFrozenConst F κ_min κ_max w_min ^ 2 * xWeightSq F ξ e u₁₁ u₂₂ u₅ ≤
      (‖zParam F ξ‖ ^ 2 + e ^ 2) *
        normSq6 (scatNormalOpSym F a₁ a₂ b ξ e 0 w (normalGaugeVec u₁₁ u₂₂ u₅)) := by
  have hnp : 0 < ‖zParam F ξ‖ := norm_zParam_pos hF ξ
  have hX0 : 0 ≤ xWeightSq F ξ e u₁₁ u₂₂ u₅ := by unfold xWeightSq; dsimp only; positivity
  have hQu := normalGauge_tangential_quad_ge_explicit hF hκmin a₁ a₂ b ξ e hbend he u₁₁ u₂₂ u₅
  have hXeq : (‖zParam F ξ‖ ^ 2 / (‖zParam F ξ‖ ^ 2 + e ^ 2)) ^ 2 * ‖u₁₁‖ ^ 2 + ‖u₂₂‖ ^ 2 +
      ‖zParam F ξ‖ ^ 2 / (‖zParam F ξ‖ ^ 2 + e ^ 2) * ‖u₅‖ ^ 2 =
      xWeightSq F ξ e u₁₁ u₂₂ u₅ := by unfold xWeightSq; dsimp only; ring
  rw [hXeq] at hQu
  have hQw := scatNormalQuadWeighted_ge_min hF hκmin hbend hw_cont hw_bd
    (ξ := ξ) (e₁ := e) (e₂ := 0) (normalGaugeVec u₁₁ u₂₂ u₅)
  obtain ⟨y, hy, hyX⟩ := exists_testVec_axis hF hκmin hbend he u₁₁ u₂₂ u₅
  have hTV := scatNormalQuadWeighted_le_of_rayEval_eq hF hκmin (fun θ => (hbend θ).1)
    hw_cont hy
  unfold ngFrozenConst
  refine sq_bound_of_chain (by positivity) (by positivity) hX0 (normSq6_nonneg _) hw_min.le
    (ngQuadConst_pos F κ_min).le ?_
  calc w_min * (ngQuadConst F κ_min / Real.sqrt (‖zParam F ξ‖ ^ 2 + e ^ 2) *
        xWeightSq F ξ e u₁₁ u₂₂ u₅)
      ≤ w_min * scatNormalQuad F a₁ a₂ b ξ e 0 (normalGaugeVec u₁₁ u₂₂ u₅) :=
        mul_le_mul_of_nonneg_left hQu hw_min.le
    _ ≤ _ := hQw
    _ ≤ _ := hTV
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hyX) (Real.sqrt_nonneg _)

/-! ## Section 5: general `η = e (cos φ, sin φ)` by rotation -/

lemma rotU_rotU_neg (φ : ℝ) (y : Fin 6 → ℂ) : rotU φ (rotU (-φ) y) = y := by
  have hcs : ((Real.cos φ : ℝ) : ℂ) ^ 2 + ((Real.sin φ : ℝ) : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Real.cos_sq_add_sin_sq]
    simp
  have hs2 : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  set c : ℂ := ((Real.cos φ : ℝ) : ℂ)
  set s : ℂ := ((Real.sin φ : ℝ) : ℂ)
  funext i
  fin_cases i <;> simp only [rotU, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, Fin.zero_eta,
    Fin.mk_one, Fin.reduceFinMk]
  · linear_combination (y 1 * (c ^ 2 + s ^ 2 + 1)) * hcs + (c ^ 2 * s ^ 2 * (y 1 - y 2)) * hs2
  · linear_combination (y 2 * (c ^ 2 + s ^ 2 + 1)) * hcs - (c ^ 2 * s ^ 2 * (y 1 - y 2)) * hs2
  · linear_combination (y 3) * hcs
  · linear_combination (y 4) * hcs
  · linear_combination (y 5 * (c ^ 2 + s ^ 2 + 1)) * hcs + (2 * c ^ 2 * s ^ 2 * y 5) * hs2

/-- A tangential tensor (`u 0 = u 3 = u 4 = 0`) stays tangential in the rotated frame. -/
lemma rotU_tangential_eq (φ : ℝ) {u : Fin 6 → ℂ} (hu0 : u 0 = 0) (hu3 : u 3 = 0)
    (hu4 : u 4 = 0) : rotU φ u = normalGaugeVec (rotU φ u 1) (rotU φ u 2) (rotU φ u 5) := by
  funext i
  fin_cases i <;> simp [rotU, normalGaugeVec, hu0, hu3, hu4]

/-- **W6d′, frozen normal-gauge symbol bound, any `η = e (cos φ, sin φ)`, explicit constant.**
Write `v = rotU φ u` for the components of the tangential tensor `u` in the frame
`(e_η, e_⊥)`: `v 1 = u_ηη`, `v 2 = u_⊥⊥`, `v 5 = u_η⊥` (unit symmetric tensor). Then
`c² (‖v 2‖² + ρ ‖v 5‖² + ρ² ‖v 1‖²) ≤ (|z|² + e²) ‖a_N(ζ) u‖²`,
`ρ = |z|² / (|z|² + e²)`, `c = ngFrozenConst F κ_min κ_max w_min`. -/
theorem normalGauge_frozen_symbol_lower_bound
    {F κ_min κ_max w_min : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hw_min : 0 < w_min)
    (a₁ a₂ b ξ e φ : ℝ) (w : ℝ → ℝ)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    (hw_cont : Continuous (fun θ : ℝ => w (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))))
    (hw_bd : ∀ κ : ℝ, κ_min ≤ κ → κ ≤ κ_max → w_min ≤ w κ)
    (he : 0 ≤ e) (u : Fin 6 → ℂ) (hu0 : u 0 = 0) (hu3 : u 3 = 0) (hu4 : u 4 = 0) :
    ngFrozenConst F κ_min κ_max w_min ^ 2 *
        xWeightSq F ξ e (rotU φ u 1) (rotU φ u 2) (rotU φ u 5) ≤
      (‖zParam F ξ‖ ^ 2 + e ^ 2) *
        normSq6 (scatNormalOpSym F a₁ a₂ b ξ (e * Real.cos φ) (e * Real.sin φ) w u) := by
  set v := rotU φ u with hv_def
  have hv : v = normalGaugeVec (v 1) (v 2) (v 5) := rotU_tangential_eq φ hu0 hu3 hu4
  have hbend' : ∀ θ : ℝ,
      κ_min ≤ bendForm (rotA1 φ a₁ a₂ b) (rotA2 φ a₁ a₂ b) (rotB φ a₁ a₂ b)
        (Real.cos θ) (Real.sin θ) ∧
      bendForm (rotA1 φ a₁ a₂ b) (rotA2 φ a₁ a₂ b) (rotB φ a₁ a₂ b)
        (Real.cos θ) (Real.sin θ) ≤ κ_max := by
    intro θ; rw [bendForm_rot]; exact hbend (θ + φ)
  have hnp : 0 < ‖zParam F ξ‖ := norm_zParam_pos hF ξ
  have hX0 : 0 ≤ xWeightSq F ξ e (v 1) (v 2) (v 5) := by
    unfold xWeightSq; dsimp only; positivity
  have hQu := normalGauge_tangential_quad_ge_explicit hF hκmin _ _ _ ξ e hbend' he
    (v 1) (v 2) (v 5)
  rw [← hv, hv_def, scatNormalQuad_rot] at hQu
  have hXeq : (‖zParam F ξ‖ ^ 2 / (‖zParam F ξ‖ ^ 2 + e ^ 2)) ^ 2 * ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 +
      ‖zParam F ξ‖ ^ 2 / (‖zParam F ξ‖ ^ 2 + e ^ 2) * ‖v 5‖ ^ 2 =
      xWeightSq F ξ e (v 1) (v 2) (v 5) := by unfold xWeightSq; dsimp only; ring
  rw [hXeq] at hQu
  have hQw := scatNormalQuadWeighted_ge_min hF hκmin hbend hw_cont hw_bd
    (ξ := ξ) (e₁ := e * Real.cos φ) (e₂ := e * Real.sin φ) u
  obtain ⟨y', hy', hyX'⟩ := exists_testVec_axis hF hκmin hbend' he (v 1) (v 2) (v 5)
  have hy : ∀ θ : ℝ,
      rayEval F a₁ a₂ b ξ (e * Real.cos φ) (e * Real.sin φ) θ (rotU (-φ) y') =
        rayEval F a₁ a₂ b ξ (e * Real.cos φ) (e * Real.sin φ) θ u := by
    intro θ
    have h1 := rayEval_rot F a₁ a₂ b ξ e φ (θ - φ) (rotU (-φ) y')
    have h2 := rayEval_rot F a₁ a₂ b ξ e φ (θ - φ) u
    rw [rotU_rotU_neg, sub_add_cancel] at h1
    rw [sub_add_cancel] at h2
    rw [← h1, ← h2, hy' (θ - φ), ← hv]
  have hyX : normSq6 (rotU (-φ) y') ≤
      (4 + 80 * (κ_max / F) ^ 2) * xWeightSq F ξ e (v 1) (v 2) (v 5) := by
    rw [normSq6_rotU]; exact hyX'
  have hTV := scatNormalQuadWeighted_le_of_rayEval_eq hF hκmin (fun θ => (hbend θ).1)
    hw_cont hy
  unfold ngFrozenConst
  refine sq_bound_of_chain (by positivity) (by positivity) hX0 (normSq6_nonneg _) hw_min.le
    (ngQuadConst_pos F κ_min).le ?_
  calc w_min * (ngQuadConst F κ_min / Real.sqrt (‖zParam F ξ‖ ^ 2 + e ^ 2) *
        xWeightSq F ξ e (v 1) (v 2) (v 5))
      ≤ w_min * scatNormalQuad F a₁ a₂ b ξ (e * Real.cos φ) (e * Real.sin φ) u :=
        mul_le_mul_of_nonneg_left hQu hw_min.le
    _ ≤ _ := hQw
    _ ≤ _ := hTV
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hyX) (Real.sqrt_nonneg _)

/-! ## Section 6: the own-bend `χ` weight -/

/-- Continuity of the `χ` weight along the bend (same proof as the private lemma
`continuous_scatChiWeight_bend` of `ScatteringTensorFrozenKernel3D`). -/
lemma continuous_scatChiWeight_bend' {F κ_min a₁ a₂ b S : ℝ}
    (hκmin : 0 < κ_min)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) :
    Continuous (fun θ : ℝ =>
      scatChiWeight F S χ (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))) := by
  have hbc : Continuous (fun θ : ℝ => bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) := by
    unfold bendForm; fun_prop
  have hbne : ∀ θ : ℝ, bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≠ 0 :=
    fun θ => (lt_of_lt_of_le hκmin (hbend θ)).ne'
  have h2bne : ∀ p : ℝ × ℝ, 2 * bendForm a₁ a₂ b (Real.cos p.1) (Real.sin p.1) ≠ 0 :=
    fun p => mul_ne_zero two_ne_zero (hbne p.1)
  have hjoint : Continuous (fun p : ℝ × ℝ =>
      χ p.2 ^ 2 * Real.exp
        (F * p.2 ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos p.1) (Real.sin p.1)))) :=
    ((hχ_cont.comp continuous_snd).pow 2).mul (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_snd.pow 2)).div
        (continuous_const.mul (hbc.comp continuous_fst)) h2bne))
  unfold scatChiWeight
  exact (continuous_const.div hbc hbne).mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint (-S) S)

/-- **W6d′ with the own-bend weight `w = scatChiWeight F S χ`** (the frozen limit of the
W2 weighted normal operator, Gaussian-W ruling B′). Here `w_min = (π / κ_max) ∫ χ²`. -/
theorem normalGauge_frozen_symbol_lower_bound_chi
    {F κ_min κ_max S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hS : 0 < S)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) (hχ : 0 < ∫ lam in (-S)..S, χ lam ^ 2)
    (a₁ a₂ b ξ e φ : ℝ)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    (he : 0 ≤ e) (u : Fin 6 → ℂ) (hu0 : u 0 = 0) (hu3 : u 3 = 0) (hu4 : u 4 = 0) :
    ngFrozenConst F κ_min κ_max ((Real.pi / κ_max) * ∫ lam in (-S)..S, χ lam ^ 2) ^ 2 *
        xWeightSq F ξ e (rotU φ u 1) (rotU φ u 2) (rotU φ u 5) ≤
      (‖zParam F ξ‖ ^ 2 + e ^ 2) *
        normSq6 (scatNormalOpSym F a₁ a₂ b ξ (e * Real.cos φ) (e * Real.sin φ)
          (scatChiWeight F S χ) u) := by
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκmin ((hbend 0).1.trans (hbend 0).2)
  exact normalGauge_frozen_symbol_lower_bound hF hκmin (by positivity) a₁ a₂ b ξ e φ _ hbend
    (continuous_scatChiWeight_bend' hκmin (fun θ => (hbend θ).1) hχ_cont)
    (fun κ hlo hhi => (scatChiWeight_bounds hF hκmin hS hlo hhi hχ_cont).1) he u hu0 hu3 hu4

/-! ## Section 7: control: the old 2×2 normalisation fails on the ξ axis -/

lemma integral_sin_cube_cos : ∫ θ in (0 : ℝ)..(2 * Real.pi),
    Real.sin θ ^ 2 * (Real.cos θ * Real.sin θ) = 0 := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun θ : ℝ => Real.sin θ ^ 4 / 4)
        (Real.sin x ^ 2 * (Real.cos x * Real.sin x)) x := by
    intro x _
    have := ((Real.hasDerivAt_sin x).pow 4).div_const 4
    convert this using 1; push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun θ : ℝ => Real.sin θ ^ 2 * (Real.cos θ * Real.sin θ))
      |>.intervalIntegrable _ _)]
  simp

theorem old_two_by_two_rows_vanish {F κ₀ : ℝ} (hF : 0 < F) (hκ₀ : 0 < κ₀) (ξ : ℝ)
    (w : ℝ → ℝ) :
    scatNormalOpSym F κ₀ κ₀ 0 ξ 0 0 w (normalGaugeVec 0 0 1) 2 = 0 ∧
      scatNormalOpSym F κ₀ κ₀ 0 ξ 0 0 w (normalGaugeVec 0 0 1) 4 = 0 := by
  have hb : ∀ θ : ℝ, bendForm κ₀ κ₀ 0 (Real.cos θ) (Real.sin θ) = κ₀ := fun θ => by
    unfold bendForm; have := Real.cos_sq_add_sin_sq θ; linear_combination κ₀ * this
  have hbend : ∀ θ : ℝ, κ₀ ≤ bendForm κ₀ κ₀ 0 (Real.cos θ) (Real.sin θ) := fun θ => (hb θ).ge
  have hw_cont : Continuous (fun θ : ℝ => w (bendForm κ₀ κ₀ 0 (Real.cos θ) (Real.sin θ))) := by
    simp only [hb]; exact continuous_const
  have hg : ∀ θ : ℝ, frozenWeight F κ₀ κ₀ 0 ξ 0 0 w θ = w κ₀ * (1 / ‖zParam F ξ‖) := by
    intro θ; unfold frozenWeight; simp [hb]
  constructor
  · rw [scatNormalOpSym_apply_eq_integral hF hκ₀ hbend hw_cont]
    have : ∀ θ : ℝ, ((frozenWeight F κ₀ κ₀ 0 ξ 0 0 w θ : ℝ) : ℂ) *
        starRingEnd ℂ (rayVec F κ₀ κ₀ 0 ξ 0 0 θ 2) *
          rayEval F κ₀ κ₀ 0 ξ 0 0 θ (normalGaugeVec 0 0 1) =
        (((w κ₀ * (1 / ‖zParam F ξ‖) * Real.sqrt 2 : ℝ) : ℂ)) *
          (((Real.sin θ ^ 2 * (Real.cos θ * Real.sin θ) : ℝ)) : ℂ) := by
      intro θ
      rw [hg]
      simp only [rayEval, rayVec, normalGaugeVec, Complex.conj_ofReal, mul_zero, add_zero,
        mul_one]
      push_cast; ring
    simp_rw [this]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_sin_cube_cos]
    simp
  · rw [scatNormalOpSym_apply_eq_integral hF hκ₀ hbend hw_cont]
    simp [rayVec]

/-- **The old 2×2 normalisation is false at `η = 0` (planted RED for the gate).**
For the `(u⊥⊥, u_η⊥)` columns and rows `⊥⊥`, `n⊥` (`W6D_GO_NOGO §3a`), no positive constant
and no normalisation `W(ξ, e)` whatever gives a lower bound: at `e = 0`, isotropic bend,
the column `u_η⊥` is killed by both rows. -/
theorem old_two_by_two_bound_false {F κ₀ : ℝ} (hF : 0 < F) (hκ₀ : 0 < κ₀) (w : ℝ → ℝ)
    (W : ℝ → ℝ → ℝ) :
    ¬ ∃ c > 0, ∀ ξ e : ℝ, ∀ u₂₂ u₅ : ℂ,
      c * (‖u₂₂‖ ^ 2 + ‖u₅‖ ^ 2) ≤ W ξ e *
        (‖scatNormalOpSym F κ₀ κ₀ 0 ξ e 0 w (normalGaugeVec 0 u₂₂ u₅) 2‖ ^ 2 +
          ‖scatNormalOpSym F κ₀ κ₀ 0 ξ e 0 w (normalGaugeVec 0 u₂₂ u₅) 4‖ ^ 2) := by
  rintro ⟨c, hc, h⟩
  have h0 := h 0 0 0 1
  obtain ⟨h2, h4⟩ := old_two_by_two_rows_vanish hF hκ₀ 0 w
  rw [h2, h4] at h0
  simp at h0
  linarith

end MathlibExt.Analysis.Scattering.NormalGaugeFrozenSymbol3D
