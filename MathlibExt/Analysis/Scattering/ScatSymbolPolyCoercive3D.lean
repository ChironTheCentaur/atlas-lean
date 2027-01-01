/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D

/-!
# Polynomial-in-`1/F` Order `-1` Coercivity of the Frozen Curved Scattering Symbol

`ScatteringTensorSymbol3D.scattering_tensor_symbol_order_minus_one_coercive` (#1669) proves
Order `-1` coercivity with an exponentially small in `F` constant `wA = exp(-F Λ₀² / (2 κ_min))`
because it integrates over the full circle `[0, 2π]` in Regime A and over `s ∈ [-1, 1]` in
Regime B.

To absorb the exponentially small truncation remainder `N_froz - N_cut` (where `1 - ψ_K(μ)²` is
supported on `|μ| ≥ ε_K / 4`, giving `O(F exp(-F ε_K² / (128 κ_max))) / ⟨ζ⟩`) for arbitrary fixed
`ε_K > 0` by taking `F ≥ F₀(K)`, we need a coercivity constant that decays at most POLYNOMIALLY
in `1 / F`.

This additive leaf module leaves #1669 untouched and restricts the angle integration to the
Gaussian-order-1 strips:
* Regime B (`e ≥ Λ₀(F) ‖z‖`, `Λ₀(F) = L_B F`): `s ∈ [-1/√F, 1/√F]` so
  `F (e cos θ)² / (2 κ ‖z‖²) ≤ 1 / (2 κ_min)` (`exp(-1/(2 κ_min))`, `F`-independent), while
  rescaling `ScatteringTensorSymbol3D.integral_poly2_Icc_ge` costs `F^{-5/2}`.
* Regime A (`0 ≤ e ≤ Λ₀(F) ‖z‖`): `θ ∈ [π/2 - arctan δ_A, π/2 + arctan δ_A]` with
  `δ_A = 1 / (Λ₀(F) √F) ≤ 1/2`, so `|cos θ| ≤ δ_A` and the Gaussian is again `≥ exp(-1/(2 κ_min))`,
  while substituting `t = tan(θ - π/2)` reduces the trig quadratic to `integral_poly2_Icc_ge`
  with cost `δ_A⁵ ≥ c / F⁸` and the arrow-Schur inversion constant `regA_Ctot` grows as `O(F¹⁰)`.

Combining both regimes yields an explicit `c₀(κ_min, κ_max) > 0` (independent of `F`) such that
for EVERY `F ≥ 1`, every admissible bend `κ_min ≤ κ(ω) ≤ κ_max`, every `(ξ, e₁, e₂) ∈ ℝ³`, and
every `u ∈ ℂ⁶`:
  `(c₀ / F ^ 18) / √(F² + ξ² + e₁² + e₂²) * normSq6 u ≤ scatNormalQuad + gaugePenalty`.

No mathematical novelty is claimed beyond Stefanov–Uhlmann–Vasy (2018).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ScatSymbolPolyCoercive3D

open Real MeasureTheory Set
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D

/-! ## Section 1: Elementary norm-squared and trig/polynomial helpers -/

private lemma norm_sq_add_le_two (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h1 : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
  have h2 : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith only [h2, sq_nonneg (‖x‖ - ‖y‖)]

private lemma norm_sq_sub_le_two (x y : ℂ) : ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  simpa [sub_eq_add_neg, norm_neg] using norm_sq_add_le_two x (-y)

private lemma norm_sq_sum3_le (x y z : ℂ) :
    ‖x + y + z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have h1 : ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := (norm_add_le _ _).trans (by linarith [norm_add_le x y])
  have h2 : ‖x + y + z‖ ^ 2 ≤ (‖x‖ + ‖y‖ + ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith only [h2, sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖y‖ - ‖z‖), sq_nonneg (‖z‖ - ‖x‖)]

private lemma norm_sq_sum4_le (w x y z : ℂ) :
    ‖w + x + y + z‖ ^ 2 ≤ 4 * (‖w‖ ^ 2 + ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have h1 := norm_sq_add_le_two (w + x) (y + z)
  have h2 := norm_sq_add_le_two w x
  have h3 := norm_sq_add_le_two y z
  have heq : w + x + y + z = (w + x) + (y + z) := by ring
  rw [heq]; linarith only [h1, h2, h3]

private lemma norm_sq_sum6_le (x₀ x₁ x₂ x₃ x₄ x₅ : ℂ) :
    ‖x₀ + x₁ + x₂ + x₃ + x₄ + x₅‖ ^ 2 ≤
      6 * (‖x₀‖ ^ 2 + ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 + ‖x₃‖ ^ 2 + ‖x₄‖ ^ 2 + ‖x₅‖ ^ 2) := by
  have h1 := norm_sq_add_le_two (x₀ + x₁ + x₂) (x₃ + x₄ + x₅)
  have h2 := norm_sq_sum3_le x₀ x₁ x₂
  have h3 := norm_sq_sum3_le x₃ x₄ x₅
  have heq : x₀ + x₁ + x₂ + x₃ + x₄ + x₅ = (x₀ + x₁ + x₂) + (x₃ + x₄ + x₅) := by ring
  rw [heq]; linarith only [h1, h2, h3]

private lemma sqrt2_sq_complex : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

private lemma sqrt2_ne_zero_complex : (((Real.sqrt 2 : ℝ) : ℂ)) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'

private lemma bend_coeff_bounds {a₁ a₂ b κ_max : ℝ}
    (hbd : ∀ θ : ℝ, 0 < bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) :
    |a₁| ≤ κ_max ∧ |a₂| ≤ κ_max ∧ |b| ≤ κ_max := by
  have ha1 : 0 < a₁ ∧ a₁ ≤ κ_max := by simpa [bendForm] using hbd 0
  have ha2 : 0 < a₂ ∧ a₂ ≤ κ_max := by simpa [bendForm] using hbd (Real.pi / 2)
  have hpos := hbd (Real.pi / 4)
  have hneg := hbd (-(Real.pi / 4))
  have hc4 : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs4 : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hcs4 : Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) = 1 / 2 := by
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  have hbp : 0 < (a₁ + a₂) / 2 + b := by
    have := hpos.1; unfold bendForm at this
    rw [hc4, hs4, mul_assoc (2 * b), hcs4] at this; linarith
  have hbm : 0 < (a₁ + a₂) / 2 - b := by
    have := hneg.1; unfold bendForm at this
    rw [Real.cos_neg, Real.sin_neg, neg_sq, hc4, hs4, mul_neg, mul_assoc (2 * b), hcs4] at this
    linarith
  refine ⟨abs_le.2 ⟨by linarith, ha1.2⟩, abs_le.2 ⟨by linarith, ha2.2⟩,
    abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- Scaled Legendre polynomial coercivity on `[-δ, δ]` for `0 < δ ≤ 1`:
`(δ⁵ / 7) (‖c₀‖² + ‖c₁‖² + ‖c₂‖²) ≤ ∫_{-δ}^δ ‖c₀ + c₁ s + c₂ s²‖² ds`. -/
theorem integral_poly2_Icc_scaled_ge {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (c₀ c₁ c₂ : ℂ) :
    δ ^ 5 / 7 * (‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2) ≤
      ∫ s in (-δ)..δ, ‖c₀ + c₁ * (s : ℂ) + c₂ * ((s ^ 2 : ℝ) : ℂ)‖ ^ 2 := by
  set f : ℝ → ℝ := fun s => ‖c₀ + c₁ * (s : ℂ) + c₂ * ((s ^ 2 : ℝ) : ℂ)‖ ^ 2
  have hsub : ∫ s in (-δ)..δ, f s = δ * ∫ u in (-1 : ℝ)..1, f (δ * u) := by
    have h := intervalIntegral.integral_comp_mul_left (f := f) hδ0.ne' (a := -1) (b := 1)
    rw [h, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hδ0.ne', one_mul, mul_neg, mul_one]
  have hrew : ∀ u : ℝ, f (δ * u) =
      ‖c₀ + (c₁ * (δ : ℂ)) * (u : ℂ) + (c₂ * ((δ ^ 2 : ℝ) : ℂ)) * ((u ^ 2 : ℝ) : ℂ)‖ ^ 2 := by
    intro u; dsimp only [f]; congr 2; push_cast; ring
  have hleg := integral_poly2_Icc_ge c₀ (c₁ * (δ : ℂ)) (c₂ * ((δ ^ 2 : ℝ) : ℂ))
  have hnorm1 : ‖c₁ * (δ : ℂ)‖ ^ 2 = δ ^ 2 * ‖c₁‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ0.le, mul_pow]; ring
  have hnorm2 : ‖c₂ * ((δ ^ 2 : ℝ) : ℂ)‖ ^ 2 = δ ^ 4 * ‖c₂‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg δ), mul_pow]; ring
  have hδ4_le1 : δ ^ 4 ≤ 1 := by
    have h2 : δ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hδ4_le2 : δ ^ 4 ≤ δ ^ 2 := by nlinarith [sq_nonneg δ]
  have hsum_le : δ ^ 4 * (‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2) ≤
      ‖c₀‖ ^ 2 + δ ^ 2 * ‖c₁‖ ^ 2 + δ ^ 4 * ‖c₂‖ ^ 2 := by
    nlinarith [sq_nonneg ‖c₀‖, sq_nonneg ‖c₁‖, sq_nonneg ‖c₂‖]
  rw [hsub]
  simp_rw [hrew]
  calc δ ^ 5 / 7 * (‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2)
      = δ * ((1 / 7 : ℝ) * (δ ^ 4 * (‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2))) := by ring
    _ ≤ δ * ((1 / 7 : ℝ) * (‖c₀‖ ^ 2 + ‖c₁ * (δ : ℂ)‖ ^ 2 +
          ‖c₂ * ((δ ^ 2 : ℝ) : ℂ)‖ ^ 2)) := by
        rw [hnorm1, hnorm2]; gcongr
    _ ≤ δ * ∫ u in (-1 : ℝ)..1,
          ‖c₀ + (c₁ * (δ : ℂ)) * (u : ℂ) +
            (c₂ * ((δ ^ 2 : ℝ) : ℂ)) * ((u ^ 2 : ℝ) : ℂ)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hleg hδ0.le

/-- Narrow-arc trig coercivity near `θ = π / 2` via `t = tan(θ - π / 2)`:
for `0 < δ ≤ 1 / 2`, letting `α = arctan δ`,
`(δ⁵ / 14) (‖A‖² + ‖B‖² + ‖C‖²) ≤ ∫_{π/2 - α}^{π/2 + α} ‖A cos²θ + √2 B cos θ sin θ + C sin²θ‖²`.
-/
theorem integral_quad_trig_narrow_ge {δ : ℝ} (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2) (A B C : ℂ) :
    δ ^ 5 / 14 * (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2) ≤
      ∫ θ in (Real.pi / 2 - Real.arctan δ)..(Real.pi / 2 + Real.arctan δ),
        ‖A * ((Real.cos θ ^ 2 : ℝ) : ℂ) +
          ((Real.sqrt 2 : ℝ) : ℂ) * B * ((Real.cos θ * Real.sin θ : ℝ) : ℂ) +
          C * ((Real.sin θ ^ 2 : ℝ) : ℂ)‖ ^ 2 := by
  set g : ℝ → ℝ := fun θ =>
    ‖A * ((Real.cos θ ^ 2 : ℝ) : ℂ) +
      ((Real.sqrt 2 : ℝ) : ℂ) * B * ((Real.cos θ * Real.sin θ : ℝ) : ℂ) +
      C * ((Real.sin θ ^ 2 : ℝ) : ℂ)‖ ^ 2
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hsub : ∫ t in (-δ)..δ, g (Real.pi / 2 + Real.arctan t) * (1 + t ^ 2)⁻¹ =
      ∫ θ in (Real.pi / 2 - Real.arctan δ)..(Real.pi / 2 + Real.arctan δ), g θ := by
    have h := intervalIntegral.integral_comp_mul_deriv
      (f := fun t => Real.pi / 2 + Real.arctan t)
      (f' := fun t => (1 + t ^ 2)⁻¹)
      (g := g) (a := -δ) (b := δ)
      (fun t _ => by simpa only [one_div] using (Real.hasDerivAt_arctan t).const_add (Real.pi / 2))
      (Continuous.continuousOn (Continuous.inv₀ (by fun_prop) fun t => by positivity))
      hg_cont
    simpa [Real.arctan_neg, sub_eq_add_neg] using h
  have hpt : ∀ t ∈ Set.Icc (-δ) δ,
      (1 / 2 : ℝ) * ‖C + (-((Real.sqrt 2 : ℝ) : ℂ) * B) * (t : ℂ) + A * ((t ^ 2 : ℝ) : ℂ)‖ ^ 2 ≤
        g (Real.pi / 2 + Real.arctan t) * (1 + t ^ 2)⁻¹ := by
    intro t ht
    have h1t : 0 < 1 + t ^ 2 := by positivity
    have hcos : Real.cos (Real.pi / 2 + Real.arctan t) = -t / Real.sqrt (1 + t ^ 2) := by
      rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_arctan]; ring
    have hsin : Real.sin (Real.pi / 2 + Real.arctan t) = 1 / Real.sqrt (1 + t ^ 2) := by
      rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.cos_arctan]; ring
    have hc2 : Real.cos (Real.pi / 2 + Real.arctan t) ^ 2 = t ^ 2 / (1 + t ^ 2) := by
      rw [hcos, div_pow, neg_sq, Real.sq_sqrt h1t.le]
    have hs2 : Real.sin (Real.pi / 2 + Real.arctan t) ^ 2 = 1 / (1 + t ^ 2) := by
      rw [hsin, div_pow, one_pow, Real.sq_sqrt h1t.le]
    have hcs : Real.cos (Real.pi / 2 + Real.arctan t) * Real.sin (Real.pi / 2 + Real.arctan t) =
        -t / (1 + t ^ 2) := by
      rw [hcos, hsin, div_mul_div_comm, mul_one, Real.mul_self_sqrt h1t.le]
    have hfact : A * ((Real.cos (Real.pi / 2 + Real.arctan t) ^ 2 : ℝ) : ℂ) +
        ((Real.sqrt 2 : ℝ) : ℂ) * B *
          ((Real.cos (Real.pi / 2 + Real.arctan t) * Real.sin (Real.pi / 2 + Real.arctan t) :
            ℝ) : ℂ) +
        C * ((Real.sin (Real.pi / 2 + Real.arctan t) ^ 2 : ℝ) : ℂ) =
        (((1 + t ^ 2)⁻¹ : ℝ) : ℂ) *
          (C + (-((Real.sqrt 2 : ℝ) : ℂ) * B) * (t : ℂ) + A * ((t ^ 2 : ℝ) : ℂ)) := by
      rw [hc2, hs2, hcs]
      push_cast
      have hne : ((1 + t ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1t.ne'
      field_simp [hne]; ring
    have hgeq : g (Real.pi / 2 + Real.arctan t) * (1 + t ^ 2)⁻¹ =
        ((1 + t ^ 2) ^ 3)⁻¹ *
          ‖C + (-((Real.sqrt 2 : ℝ) : ℂ) * B) * (t : ℂ) + A * ((t ^ 2 : ℝ) : ℂ)‖ ^ 2 := by
      dsimp only [g]
      rw [hfact, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 h1t.le), mul_pow]
      field_simp [h1t.ne']
    rw [hgeq]
    have ht2 : t ^ 2 ≤ 1 / 4 := by
      have habs : |t| ≤ 1 / 2 := (abs_le.2 ht).trans hδhalf
      have hsq := pow_le_pow_left₀ (abs_nonneg t) habs 2
      rw [sq_abs] at hsq; linarith
    have hcube : (1 + t ^ 2) ^ 3 ≤ 2 := by
      have h1 : 1 + t ^ 2 ≤ 5 / 4 := by linarith
      calc (1 + t ^ 2) ^ 3 ≤ (5 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
        _ ≤ 2 := by norm_num
    have hinv : (1 / 2 : ℝ) ≤ ((1 + t ^ 2) ^ 3)⁻¹ := by
      rw [one_div]; exact inv_anti₀ (by positivity) hcube
    exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
  have hint_lhs : IntervalIntegrable (fun t : ℝ =>
      (1 / 2 : ℝ) * ‖C + (-((Real.sqrt 2 : ℝ) : ℂ) * B) * (t : ℂ) + A * ((t ^ 2 : ℝ) : ℂ)‖ ^ 2)
      volume (-δ) δ :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint_rhs : IntervalIntegrable (fun t : ℝ =>
      g (Real.pi / 2 + Real.arctan t) * (1 + t ^ 2)⁻¹) volume (-δ) δ :=
    ((hg_cont.comp (continuous_const.add Real.continuous_arctan)).mul
      (Continuous.inv₀ (by fun_prop) fun t => by positivity)).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on (by linarith) hint_lhs hint_rhs hpt
  rw [intervalIntegral.integral_const_mul] at hmono
  have hpoly := integral_poly2_Icc_scaled_ge hδ0 (by linarith) C (-((Real.sqrt 2 : ℝ) : ℂ) * B) A
  have hnB : ‖-((Real.sqrt 2 : ℝ) : ℂ) * B‖ ^ 2 = 2 * ‖B‖ ^ 2 := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hnB] at hpoly
  have hsum : ‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2 ≤ ‖C‖ ^ 2 + 2 * ‖B‖ ^ 2 + ‖A‖ ^ 2 := by
    linarith [sq_nonneg ‖B‖]
  rw [← hsub]
  calc δ ^ 5 / 14 * (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2)
      = (1 / 2 : ℝ) * (δ ^ 5 / 7 * (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2)) := by ring
    _ ≤ (1 / 2 : ℝ) * (δ ^ 5 / 7 * (‖C‖ ^ 2 + 2 * ‖B‖ ^ 2 + ‖A‖ ^ 2)) := by gcongr
    _ ≤ (1 / 2 : ℝ) * ∫ t in (-δ)..δ,
          ‖C + (-((Real.sqrt 2 : ℝ) : ℂ) * B) * (t : ℂ) + A * ((t ^ 2 : ℝ) : ℂ)‖ ^ 2 := by
        gcongr
    _ ≤ _ := hmono

/-! ## Section 2: Narrow-strip `sin`-substitution for Regime B (`|s| ≤ 1/√F`) -/

private lemma arcsin_half_eq : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
  have h := Real.arcsin_sin (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 6)
    (by linarith [Real.pi_pos] : Real.pi / 6 ≤ Real.pi / 2)
  rwa [Real.sin_pi_div_six] at h

/-- Narrow `sin`-substitution lower bound for Regime B (`2 ‖z‖ ≤ e`, `1 ≤ F`):
integrating over `s ∈ [-1/√F, 1/√F]` keeps the Gaussian weight `≥ exp(-1 / (2 κ_min))`,
completely independent of `F`! -/
theorem scatNormalQuad_ge_sin_sub_narrow {F κ_min a₁ a₂ b ξ e : ℝ}
    (hF : 1 ≤ F) (hκmin : 0 < κ_min)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))
    (heΛ : 2 * ‖zParam F ξ‖ ≤ e) (u : Fin 6 → ℂ) :
    Real.exp (-(1 / (2 * κ_min))) / e *
      (∫ s in (-(1 / Real.sqrt F))..(1 / Real.sqrt F),
        ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin ((‖zParam F ξ‖ / e) * s)) u‖ ^ 2) ≤
      scatNormalQuad F a₁ a₂ b ξ e 0 u := by
  have hF0 : 0 < F := by linarith
  set z := zParam F ξ
  have hzp : 0 < ‖z‖ := norm_zParam_pos hF0 ξ
  have hep : 0 < e := by linarith
  set ε : ℝ := ‖z‖ / e
  have hεp : 0 < ε := div_pos hzp hep
  have hεhalf : ε ≤ 1 / 2 := (div_le_iff₀ hep).2 (by linarith)
  set δB : ℝ := 1 / Real.sqrt F
  have hδBp : 0 < δB := by positivity
  have hδB1 : δB ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.2 hF0), Real.one_le_sqrt]; exact hF
  have hεδ_p : 0 < ε * δB := mul_pos hεp hδBp
  have hεδ_half : ε * δB ≤ 1 / 2 := by nlinarith
  set α : ℝ := Real.arcsin (ε * δB)
  have hαp : 0 < α := Real.arcsin_pos.2 hεδ_p
  have hα_le : α ≤ Real.pi / 6 := by
    rw [← arcsin_half_eq]; exact Real.arcsin_le_arcsin hεδ_half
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
      (Real.exp (-(1 / (2 * κ_min))) / ‖z‖) * (g_u (Real.sin t) * Real.cos t) ≤
        fθ (Real.pi / 2 - t) := by
    intro t ht
    have ht_half : -(Real.pi / 2) ≤ t ∧ t ≤ Real.pi / 2 :=
      ⟨by linarith [ht.1, hα_le, Real.pi_pos], by linarith [ht.2, hα_le, Real.pi_pos]⟩
    have hsin_le : |Real.sin t| ≤ ε * δB := by
      have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [hα_le, Real.pi_pos]) ht_half.2 ht.1
      have h2 := Real.sin_le_sin_of_le_of_le_pi_div_two
        ht_half.1 (by linarith [hα_le, Real.pi_pos]) ht.2
      rw [Real.sin_neg, Real.sin_arcsin (by linarith) (by linarith)] at h1
      rw [Real.sin_arcsin (by linarith) (by linarith)] at h2
      exact abs_le.2 ⟨h1, h2⟩
    have hEq : g_u (Real.sin t) = ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - t) u‖ ^ 2 := by
      dsimp only [g_u]; rw [Real.arcsin_sin ht_half.1 ht_half.2]
    have hExp : Real.exp (-(1 / (2 * κ_min))) ≤
        Real.exp (-(F * (e * Real.cos (Real.pi / 2 - t) +
          0 * Real.sin (Real.pi / 2 - t)) ^ 2) /
          (2 * bendForm a₁ a₂ b (Real.cos (Real.pi / 2 - t))
            (Real.sin (Real.pi / 2 - t)) * ‖z‖ ^ 2)) := by
      apply Real.exp_le_exp.2
      rw [Real.cos_pi_div_two_sub, zero_mul, add_zero, neg_div, neg_le_neg_iff]
      have hκt : κ_min ≤ bendForm a₁ a₂ b (Real.sin t) (Real.sin (Real.pi / 2 - t)) := by
        simpa [Real.cos_pi_div_two_sub] using hbend (Real.pi / 2 - t)
      have hnum : F * (e * Real.sin t) ^ 2 ≤ ‖z‖ ^ 2 := by
        have h1 : |e * Real.sin t| ≤ ‖z‖ * δB := by
          rw [abs_mul, abs_of_pos hep]
          calc e * |Real.sin t| ≤ e * (ε * δB) := mul_le_mul_of_nonneg_left hsin_le hep.le
            _ = (e * ε) * δB := by ring
            _ = ‖z‖ * δB := by dsimp only [ε]; rw [mul_div_cancel₀ _ hep.ne']
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs] at h2
        have hδ2 : F * δB ^ 2 = 1 := by
          dsimp only [δB]; rw [one_div_pow, Real.sq_sqrt hF0.le]; field_simp [hF0.ne']
        calc F * (e * Real.sin t) ^ 2 ≤ F * (‖z‖ * δB) ^ 2 :=
              mul_le_mul_of_nonneg_left h2 hF0.le
          _ = ‖z‖ ^ 2 * (F * δB ^ 2) := by ring
          _ = ‖z‖ ^ 2 := by rw [hδ2, mul_one]
      calc F * (e * Real.sin t) ^ 2 /
            (2 * bendForm a₁ a₂ b (Real.sin t) (Real.sin (Real.pi / 2 - t)) * ‖z‖ ^ 2)
          ≤ ‖z‖ ^ 2 / (2 * κ_min * ‖z‖ ^ 2) := by gcongr
        _ = 1 / (2 * κ_min) := by field_simp [hzp.ne']
    rw [hEq]; dsimp only [fθ]
    calc (Real.exp (-(1 / (2 * κ_min))) / ‖z‖) *
          (‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - t) u‖ ^ 2 * Real.cos t)
        ≤ (Real.exp (-(1 / (2 * κ_min))) / ‖z‖) *
            ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - t) u‖ ^ 2 := by
          gcongr; exact mul_le_of_le_one_right (sq_nonneg _) (Real.cos_le_one t)
      _ = (1 / ‖z‖) * Real.exp (-(1 / (2 * κ_min))) *
            ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - t) u‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hsub1 : ∫ t in (-α)..α, g_u (Real.sin t) * Real.cos t =
      ∫ y in (-(ε * δB))..(ε * δB), g_u y := by
    have h := intervalIntegral.integral_comp_mul_deriv
      (f := Real.sin) (f' := Real.cos) (g := g_u) (a := -α) (b := α)
      (fun t _ => Real.hasDerivAt_sin t) Real.continuous_cos.continuousOn hg_cont
    rw [Real.sin_neg, Real.sin_arcsin (by linarith) (by linarith)] at h
    exact h
  have hsub2 : ∫ y in (-(ε * δB))..(ε * δB), g_u y =
      ε * ∫ s in (-δB)..δB, g_u (ε * s) := by
    have h := intervalIntegral.integral_comp_mul_left (f := g_u) hεp.ne' (a := -δB) (b := δB)
    rw [h, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hεp.ne', one_mul, mul_neg]
  have hmono_int : (Real.exp (-(1 / (2 * κ_min))) / ‖z‖) *
      ∫ t in (-α)..α, g_u (Real.sin t) * Real.cos t ≤
      ∫ t in (-α)..α, fθ (Real.pi / 2 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith)
      ((continuous_const.mul ((hg_cont.comp Real.continuous_sin).mul
        Real.continuous_cos)).intervalIntegrable _ _)
      ((hfθ_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _) hpt
  have hcoef : (Real.exp (-(1 / (2 * κ_min))) / ‖z‖) * ε =
      Real.exp (-(1 / (2 * κ_min))) / e := by
    dsimp only [ε]; field_simp [hzp.ne', hep.ne']
  calc Real.exp (-(1 / (2 * κ_min))) / e * ∫ s in (-δB)..δB, g_u (ε * s)
      = (Real.exp (-(1 / (2 * κ_min))) / ‖z‖) * (ε * ∫ s in (-δB)..δB, g_u (ε * s)) := by
        rw [← mul_assoc, hcoef]
    _ = (Real.exp (-(1 / (2 * κ_min))) / ‖z‖) *
          ∫ t in (-α)..α, g_u (Real.sin t) * Real.cos t := by rw [← hsub2, ← hsub1]
    _ ≤ ∫ t in (-α)..α, fθ (Real.pi / 2 - t) := hmono_int
    _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), fθ θ := by rw [← hshift]; exact hrest

/-! ## Section 3: Regime B polynomial-in-`1/F` coercivity -/

private lemma regimeB_poly_rem {F κ_max a₁ a₂ b ξ e s : ℝ}
    (hF : 0 < F) (hκmax : 0 < κ_max) (ha1 : |a₁| ≤ κ_max) (ha2 : |a₂| ≤ κ_max)
    (hb : |b| ≤ κ_max) (heΛ : 2 * ‖zParam F ξ‖ ≤ e) (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (u : Fin 6 → ℂ) :
    let z := zParam F ξ
    let ε := ‖z‖ / e
    let uhat : ℂ := ((‖z‖ : ℝ) : ℂ) / z
    let c₀ : ℂ := u 2 + 2 * (a₂ : ℂ) / z * u 0
    let c₁ : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) * Complex.I * uhat * u 4
    let c₂ : ℂ := -(uhat ^ 2) * u 0
    let θ := Real.pi / 2 - Real.arcsin (ε * s)
    ‖rayEval F a₁ a₂ b ξ e 0 θ u - (c₀ + c₁ * (s : ℂ) + c₂ * ((s ^ 2 : ℝ) : ℂ))‖ ^ 2 ≤
      6 * ((6 * (κ_max / F)) ^ 2 + 8) * ε ^ 2 * normSq6 u := by
  intro z ε uhat c₀ c₁ c₂ θ
  have hzb : F ≤ ‖z‖ := le_norm_zParam hF ξ
  have hzp : 0 < ‖z‖ := norm_zParam_pos hF ξ
  have hep : 0 < e := by linarith
  have hεp : 0 < ε := div_pos hzp hep
  have hεhalf : ε ≤ 1 / 2 := (div_le_iff₀ hep).2 (by linarith)
  have huhat_n : ‖uhat‖ = 1 := by
    dsimp only [uhat]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hzp.le,
      div_self hzp.ne']
  have hsabs : |s| ≤ 1 := abs_le.2 hs
  have hεs_le_ε : |ε * s| ≤ ε := by
    rw [abs_mul, abs_of_pos hεp]; exact mul_le_of_le_one_right hεp.le hsabs
  have hεs1 : -1 ≤ ε * s ∧ ε * s ≤ 1 := abs_le.1 (hεs_le_ε.trans (by linarith))
  have hcos : Real.cos θ = ε * s := by
    dsimp only [θ]; rw [Real.cos_pi_div_two_sub, Real.sin_arcsin hεs1.1 hεs1.2]
  have hsin : Real.sin θ = Real.sqrt (1 - (ε * s) ^ 2) := by
    dsimp only [θ]; rw [Real.sin_pi_div_two_sub, Real.cos_arcsin]
  set w₂ : ℝ := Real.sqrt (1 - (ε * s) ^ 2)
  have hw2_nn : 0 ≤ w₂ := Real.sqrt_nonneg _
  have hw2_le1 : w₂ ≤ 1 := by rw [Real.sqrt_le_one]; nlinarith only [sq_nonneg (ε * s)]
  have hw2_sq : w₂ ^ 2 = 1 - (ε * s) ^ 2 :=
    Real.sq_sqrt (by nlinarith only [hεs1.1, hεs1.2])
  have hw2_sub : |w₂ - 1| ≤ ε := by
    have h1 : 0 ≤ 1 - w₂ := by linarith
    rw [abs_sub_comm, abs_of_nonneg h1]
    have h2 : (1 - w₂) * (1 + w₂) = (ε * s) ^ 2 := by nlinarith only [hw2_sq]
    have h3 : (ε * s) ^ 2 ≤ ε ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hεs_le_ε 2; rwa [sq_abs] at this
    nlinarith only [h1, hw2_nn, h2, h3, hεhalf, hεp]
  have hdiff : rayEval F a₁ a₂ b ξ e 0 θ u - (c₀ + c₁ * (s : ℂ) + c₂ * ((s ^ 2 : ℝ) : ℂ)) =
      (2 * ((((a₁ - a₂) * (ε * s) ^ 2 + 2 * b * (ε * s) * w₂ : ℝ) : ℂ)) / z) * u 0 +
      (((ε * s) ^ 2 : ℝ) : ℂ) * u 1 +
      ((-((ε * s) ^ 2) : ℝ) : ℂ) * u 2 +
      (((Real.sqrt 2 : ℝ) : ℂ) * ((ε * s : ℝ) : ℂ) * (Complex.I * uhat * (s : ℂ))) * u 3 +
      (((Real.sqrt 2 : ℝ) : ℂ) * (((w₂ - 1 : ℝ) : ℂ)) * (Complex.I * uhat * (s : ℂ))) * u 4 +
      (((Real.sqrt 2 : ℝ) : ℂ) * ((ε * s * w₂ : ℝ) : ℂ)) * u 5 := by
    unfold rayEval rayVec bendForm
    dsimp only [c₀, c₁, c₂, uhat]
    simp only [zero_mul, add_zero]
    rw [hcos, hsin]
    have hεC : (ε : ℂ) = ((‖zParam F ξ‖ : ℝ) : ℂ) / (e : ℂ) := by
      dsimp only [ε, z]; push_cast; rfl
    have hw2C : (w₂ : ℂ) ^ 2 = 1 - (ε : ℂ) ^ 2 * (s : ℂ) ^ 2 := by
      have h : w₂ ^ 2 = 1 - ε ^ 2 * s ^ 2 := by rw [hw2_sq]; ring
      exact_mod_cast h
    have hzne : zParam F ξ ≠ 0 := zParam_ne_zero hF ξ
    have hene : (e : ℂ) ≠ 0 := by exact_mod_cast hep.ne'
    dsimp only [z]; push_cast; rw [hw2C, hεC]; field_simp [hzne, hene]; ring
  rw [hdiff]
  refine (norm_sq_sum6_le _ _ _ _ _ _).trans ?_
  have hεsq_le_ε : (ε * s) ^ 2 ≤ ε := by
    have := pow_le_pow_left₀ (abs_nonneg _) hεs_le_ε 2
    rw [sq_abs] at this; nlinarith only [this, hεhalf, hεp]
  have h0 : ‖2 * ((((a₁ - a₂) * (ε * s) ^ 2 + 2 * b * (ε * s) * w₂ : ℝ) : ℂ)) / z * u 0‖ ^ 2 ≤
      (6 * (κ_max / F)) ^ 2 * ε ^ 2 * ‖u 0‖ ^ 2 := by
    rw [norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      mul_pow]
    have hnum : |(a₁ - a₂) * (ε * s) ^ 2 + 2 * b * (ε * s) * w₂| ≤ 3 * κ_max * ε := by
      have h1 : |a₁ - a₂| ≤ 2 * κ_max := (abs_sub a₁ a₂).trans (by linarith only [ha1, ha2])
      have h2 : |(ε * s) ^ 2| ≤ ε / 2 := by
        rw [abs_of_nonneg (sq_nonneg _)]
        have := pow_le_pow_left₀ (abs_nonneg _) hεs_le_ε 2
        rw [sq_abs] at this; nlinarith only [this, hεhalf, hεp]
      have h3 : |2 * b * (ε * s) * w₂| ≤ 2 * κ_max * ε := by
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg hw2_nn, abs_of_pos hεp]
        have hsw : |s| * w₂ ≤ 1 := by nlinarith only [hsabs, hw2_le1, abs_nonneg s, hw2_nn]
        calc 2 * |b| * (ε * |s|) * w₂ = 2 * |b| * ε * (|s| * w₂) := by ring
          _ ≤ 2 * κ_max * ε * 1 := by gcongr
          _ = 2 * κ_max * ε := mul_one _
      calc |(a₁ - a₂) * (ε * s) ^ 2 + 2 * b * (ε * s) * w₂|
          ≤ |(a₁ - a₂) * (ε * s) ^ 2| + |2 * b * (ε * s) * w₂| := abs_add_le _ _
        _ = |a₁ - a₂| * |(ε * s) ^ 2| + |2 * b * (ε * s) * w₂| := by rw [abs_mul]
        _ ≤ (2 * κ_max) * (ε / 2) + 2 * κ_max * ε := by gcongr
        _ = 3 * κ_max * ε := by ring
    have hfrac : 2 * |(a₁ - a₂) * (ε * s) ^ 2 + 2 * b * (ε * s) * w₂| / ‖z‖ ≤
        6 * (κ_max / F) * ε := by
      calc 2 * |(a₁ - a₂) * (ε * s) ^ 2 + 2 * b * (ε * s) * w₂| / ‖z‖
          ≤ 2 * (3 * κ_max * ε) / F := by gcongr
        _ = 6 * (κ_max / F) * ε := by ring
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hfrac 2)
      (sq_nonneg _)).trans_eq (by ring)
  have h1 : ‖(((ε * s) ^ 2 : ℝ) : ℂ) * u 1‖ ^ 2 ≤ ε ^ 2 * ‖u 1‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hεsq_le_ε 2) (sq_nonneg _)
  have h2 : ‖((-((ε * s) ^ 2) : ℝ) : ℂ) * u 2‖ ^ 2 ≤ ε ^ 2 * ‖u 2‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, norm_neg, Real.norm_of_nonneg (sq_nonneg _), mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hεsq_le_ε 2) (sq_nonneg _)
  have h3 : ‖(((Real.sqrt 2 : ℝ) : ℂ) * ((ε * s : ℝ) : ℂ) *
      (Complex.I * uhat * (s : ℂ))) * u 3‖ ^ 2 ≤ 2 * ε ^ 2 * ‖u 3‖ ^ 2 := by
    simp only [norm_mul, Complex.norm_I, huhat_n, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_eq_abs, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h1' : |ε| ^ 2 * |s| ^ 2 ≤ ε ^ 2 := by
      rw [← mul_pow, ← abs_mul]; exact pow_le_pow_left₀ (abs_nonneg _) hεs_le_ε 2
    have h2' : |s| ^ 2 ≤ 1 := by nlinarith only [hsabs, abs_nonneg s]
    calc 2 * (|ε| ^ 2 * |s| ^ 2) * |s| ^ 2 * ‖u 3‖ ^ 2
        ≤ 2 * ε ^ 2 * 1 * ‖u 3‖ ^ 2 := by gcongr
      _ = 2 * ε ^ 2 * ‖u 3‖ ^ 2 := by ring
  have h4 : ‖(((Real.sqrt 2 : ℝ) : ℂ) * (((w₂ - 1 : ℝ) : ℂ)) *
      (Complex.I * uhat * (s : ℂ))) * u 4‖ ^ 2 ≤ 2 * ε ^ 2 * ‖u 4‖ ^ 2 := by
    simp only [norm_mul, Complex.norm_I, huhat_n, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_eq_abs, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have ha : |w₂ - 1| ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hw2_sub 2
    have hb' : |s| ^ 2 ≤ 1 := by nlinarith only [hsabs, abs_nonneg s]
    calc 2 * |w₂ - 1| ^ 2 * |s| ^ 2 * ‖u 4‖ ^ 2
        ≤ 2 * ε ^ 2 * 1 * ‖u 4‖ ^ 2 := by gcongr
      _ = 2 * ε ^ 2 * ‖u 4‖ ^ 2 := by ring
  have h5 : ‖(((Real.sqrt 2 : ℝ) : ℂ) * ((ε * s * w₂ : ℝ) : ℂ)) * u 5‖ ^ 2 ≤
      2 * ε ^ 2 * ‖u 5‖ ^ 2 := by
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      Real.norm_eq_abs, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hsw : |ε * s * w₂| ≤ ε := by
      rw [abs_mul, abs_of_nonneg hw2_nn]
      exact (mul_le_of_le_one_right (abs_nonneg _) hw2_le1).trans hεs_le_ε
    have h1' : |ε| ^ 2 * |s| ^ 2 * |w₂| ^ 2 ≤ ε ^ 2 := by
      rw [← mul_pow, ← mul_pow, ← abs_mul, ← abs_mul]
      exact pow_le_pow_left₀ (abs_nonneg _) hsw 2
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1' (by norm_num)) (sq_nonneg _)
  set C0 : ℝ := (6 * (κ_max / F)) ^ 2 + 8
  have hC1 : (6 * (κ_max / F)) ^ 2 ≤ C0 := by dsimp only [C0]; linarith
  have hC2 : (2 : ℝ) ≤ C0 := by dsimp only [C0]; nlinarith only [sq_nonneg (6 * (κ_max / F))]
  have hC3 : (1 : ℝ) ≤ C0 := by dsimp only [C0]; nlinarith only [sq_nonneg (6 * (κ_max / F))]
  have h0' : (6 * (κ_max / F)) ^ 2 * ε ^ 2 * ‖u 0‖ ^ 2 ≤ C0 * ε ^ 2 * ‖u 0‖ ^ 2 := by gcongr
  have h1' : ε ^ 2 * ‖u 1‖ ^ 2 ≤ C0 * ε ^ 2 * ‖u 1‖ ^ 2 := by
    calc ε ^ 2 * ‖u 1‖ ^ 2 = 1 * ε ^ 2 * ‖u 1‖ ^ 2 := by ring
      _ ≤ C0 * ε ^ 2 * ‖u 1‖ ^ 2 := by gcongr
  have h2' : ε ^ 2 * ‖u 2‖ ^ 2 ≤ C0 * ε ^ 2 * ‖u 2‖ ^ 2 := by
    calc ε ^ 2 * ‖u 2‖ ^ 2 = 1 * ε ^ 2 * ‖u 2‖ ^ 2 := by ring
      _ ≤ C0 * ε ^ 2 * ‖u 2‖ ^ 2 := by gcongr
  have h3' : 2 * ε ^ 2 * ‖u 3‖ ^ 2 ≤ C0 * ε ^ 2 * ‖u 3‖ ^ 2 := by gcongr
  have h4' : 2 * ε ^ 2 * ‖u 4‖ ^ 2 ≤ C0 * ε ^ 2 * ‖u 4‖ ^ 2 := by gcongr
  have h5' : 2 * ε ^ 2 * ‖u 5‖ ^ 2 ≤ C0 * ε ^ 2 * ‖u 5‖ ^ 2 := by gcongr
  unfold normSq6
  linarith only [h0, h1, h2, h3, h4, h5, h0', h1', h2', h3', h4', h5']

private lemma regimeB_div_bound {F κ_max a₁ a₂ b ξ e : ℝ}
    (hF : 0 < F) (hκmax : 0 < κ_max) (ha1 : |a₁| ≤ κ_max) (ha2 : |a₂| ≤ κ_max)
    (hb : |b| ≤ κ_max) (heΛ : 2 * ‖zParam F ξ‖ ≤ e) (u : Fin 6 → ℂ) :
    let K := κ_max / F
    let ε := ‖zParam F ξ‖ / e
    ‖u 1‖ ^ 2 + ‖u 3‖ ^ 2 + ‖u 5‖ ^ 2 ≤
      4 * (normSq3 (divScatCurved F a₁ a₂ b ξ e 0 u) / e ^ 2) +
      4 * (16 * (1 + 16 * K ^ 2) + 2) * ε ^ 2 * normSq6 u := by
  intro K ε
  set z := zParam F ξ
  set g := divScatCurved F a₁ a₂ b ξ e 0 u
  have hzb : F ≤ ‖z‖ := le_norm_zParam hF ξ
  have hzp : 0 < ‖z‖ := norm_zParam_pos hF ξ
  have hep : 0 < e := by linarith
  have heC : (e : ℂ) ≠ 0 := by exact_mod_cast hep.ne'
  have h1e_le : 1 / e ≤ ε / F := by
    dsimp only [ε]; rw [div_div, div_le_div_iff₀ hep (mul_pos hep hF)]; nlinarith only [hzb, hep]
  have hu1_b : ‖u 1‖ ^ 2 ≤ 2 * (‖g 1‖ ^ 2 / e ^ 2) + ε ^ 2 * ‖u 3‖ ^ 2 := by
    have hg1_eq : -(Complex.I * u 1) =
        g 1 / (e : ℂ) + starRingEnd ℂ z / (((Real.sqrt 2 : ℝ) : ℂ) * (e : ℂ)) * u 3 := by
      dsimp only [g, z, divScatCurved]
      simp only [Complex.ofReal_zero, mul_zero]
      field_simp [heC, sqrt2_ne_zero_complex]; ring
    have h1 : ‖u 1‖ ^ 2 = ‖-(Complex.I * u 1)‖ ^ 2 := by simp
    have htri := norm_sq_add_le_two (g 1 / (e : ℂ))
      (starRingEnd ℂ z / (((Real.sqrt 2 : ℝ) : ℂ) * (e : ℂ)) * u 3)
    have ht1 : ‖g 1 / (e : ℂ)‖ ^ 2 = ‖g 1‖ ^ 2 / e ^ 2 := by
      rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg hep.le]
    have ht2 : ‖starRingEnd ℂ z / (((Real.sqrt 2 : ℝ) : ℂ) * (e : ℂ)) * u 3‖ ^ 2 =
        ε ^ 2 / 2 * ‖u 3‖ ^ 2 := by
      simp only [norm_mul, norm_div, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_of_nonneg hep.le,
        mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      dsimp only [ε]; ring
    rw [h1, hg1_eq]; linarith only [htri, ht1, ht2]
  have hu5_b : ‖u 5‖ ^ 2 ≤ 4 * (‖g 2‖ ^ 2 / e ^ 2) + 2 * ε ^ 2 * ‖u 4‖ ^ 2 := by
    have hg2_eq : -(Complex.I / ((Real.sqrt 2 : ℝ) : ℂ) * u 5) =
        g 2 / (e : ℂ) + starRingEnd ℂ z / (((Real.sqrt 2 : ℝ) : ℂ) * (e : ℂ)) * u 4 := by
      dsimp only [g, z, divScatCurved]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
      field_simp [heC, sqrt2_ne_zero_complex]; ring
    have h1 : ‖u 5‖ ^ 2 / 2 = ‖-(Complex.I / ((Real.sqrt 2 : ℝ) : ℂ) * u 5)‖ ^ 2 := by
      rw [norm_neg, norm_mul, norm_div, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow, div_pow, one_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    have htri := norm_sq_add_le_two (g 2 / (e : ℂ))
      (starRingEnd ℂ z / (((Real.sqrt 2 : ℝ) : ℂ) * (e : ℂ)) * u 4)
    have ht1 : ‖g 2 / (e : ℂ)‖ ^ 2 = ‖g 2‖ ^ 2 / e ^ 2 := by
      rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg hep.le]
    have ht2 : ‖starRingEnd ℂ z / (((Real.sqrt 2 : ℝ) : ℂ) * (e : ℂ)) * u 4‖ ^ 2 =
        ε ^ 2 / 2 * ‖u 4‖ ^ 2 := by
      simp only [norm_mul, norm_div, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_of_nonneg hep.le,
        mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      dsimp only [ε]; ring
    rw [← hg2_eq, ← h1] at htri; linarith only [htri, ht1, ht2]
  have hu3_b : ‖u 3‖ ^ 2 ≤ 4 * (‖g 0‖ ^ 2 / e ^ 2) +
      16 * (1 + 16 * K ^ 2) * ε ^ 2 * normSq6 u := by
    have hg0_eq : -(Complex.I / ((Real.sqrt 2 : ℝ) : ℂ) * u 3) =
        g 0 / (e : ℂ) - (-starRingEnd ℂ z / (e : ℂ) * u 0 + 2 * (a₁ : ℂ) / (e : ℂ) * u 1 +
          2 * (a₂ : ℂ) / (e : ℂ) * u 2 +
          2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) / (e : ℂ) * u 5) := by
      dsimp only [g, z, divScatCurved]
      simp only [Complex.ofReal_zero, mul_zero, zero_div, zero_mul, sub_zero]
      field_simp [heC, sqrt2_ne_zero_complex]; ring
    have h1 : ‖u 3‖ ^ 2 / 2 = ‖-(Complex.I / ((Real.sqrt 2 : ℝ) : ℂ) * u 3)‖ ^ 2 := by
      rw [norm_neg, norm_mul, norm_div, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow, div_pow, one_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    have htri := norm_sq_sub_le_two (g 0 / (e : ℂ))
      (-starRingEnd ℂ z / (e : ℂ) * u 0 + 2 * (a₁ : ℂ) / (e : ℂ) * u 1 +
        2 * (a₂ : ℂ) / (e : ℂ) * u 2 +
        2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) / (e : ℂ) * u 5)
    rw [← hg0_eq, ← h1] at htri
    have hrem := norm_sq_sum4_le (-starRingEnd ℂ z / (e : ℂ) * u 0)
      (2 * (a₁ : ℂ) / (e : ℂ) * u 1) (2 * (a₂ : ℂ) / (e : ℂ) * u 2)
      (2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) / (e : ℂ) * u 5)
    have ha1e : 2 * |a₁| / e ≤ 2 * K * ε := by
      calc 2 * |a₁| / e = 2 * |a₁| * (1 / e) := by ring
        _ ≤ 2 * κ_max * (ε / F) := by gcongr
        _ = 2 * K * ε := by dsimp only [K]; ring
    have ha2e : 2 * |a₂| / e ≤ 2 * K * ε := by
      calc 2 * |a₂| / e = 2 * |a₂| * (1 / e) := by ring
        _ ≤ 2 * κ_max * (ε / F) := by gcongr
        _ = 2 * K * ε := by dsimp only [K]; ring
    have hbe : 2 * Real.sqrt 2 * |b| / e ≤ 4 * K * ε := by
      have hs2l : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      calc 2 * Real.sqrt 2 * |b| / e = 2 * Real.sqrt 2 * |b| * (1 / e) := by ring
        _ ≤ 2 * 2 * κ_max * (ε / F) := by gcongr
        _ = 4 * K * ε := by dsimp only [K]; ring
    have hr0 : ‖-starRingEnd ℂ z / (e : ℂ) * u 0‖ ^ 2 = ε ^ 2 * ‖u 0‖ ^ 2 := by
      rw [norm_mul, norm_div, norm_neg, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg hep.le, mul_pow]
    have hr1 : ‖2 * (a₁ : ℂ) / (e : ℂ) * u 1‖ ^ 2 ≤ 4 * K ^ 2 * ε ^ 2 * ‖u 1‖ ^ 2 := by
      simp only [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg hep.le, mul_pow]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha1e 2)
        (sq_nonneg _)).trans_eq (by ring)
    have hr2 : ‖2 * (a₂ : ℂ) / (e : ℂ) * u 2‖ ^ 2 ≤ 4 * K ^ 2 * ε ^ 2 * ‖u 2‖ ^ 2 := by
      simp only [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg hep.le, mul_pow]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha2e 2)
        (sq_nonneg _)).trans_eq (by ring)
    have hr5 : ‖2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) / (e : ℂ) * u 5‖ ^ 2 ≤
        16 * K ^ 2 * ε ^ 2 * ‖u 5‖ ^ 2 := by
      simp only [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_of_nonneg hep.le, mul_pow]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbe 2)
        (sq_nonneg _)).trans_eq (by ring)
    have hg0n : ‖g 0 / (e : ℂ)‖ ^ 2 = ‖g 0‖ ^ 2 / e ^ 2 := by
      rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg hep.le]
    set M : ℝ := 1 + 16 * K ^ 2
    have hM1 : (1 : ℝ) ≤ M := by dsimp only [M]; nlinarith only [sq_nonneg K]
    have hM4 : 4 * K ^ 2 ≤ M := by dsimp only [M]; nlinarith only [sq_nonneg K]
    have hM16 : 16 * K ^ 2 ≤ M := by dsimp only [M]; linarith
    have hb0 : ε ^ 2 * ‖u 0‖ ^ 2 ≤ M * ε ^ 2 * ‖u 0‖ ^ 2 := by
      calc ε ^ 2 * ‖u 0‖ ^ 2 = 1 * ε ^ 2 * ‖u 0‖ ^ 2 := by ring
        _ ≤ M * ε ^ 2 * ‖u 0‖ ^ 2 := by gcongr
    have hb1 : 4 * K ^ 2 * ε ^ 2 * ‖u 1‖ ^ 2 ≤ M * ε ^ 2 * ‖u 1‖ ^ 2 := by gcongr
    have hb2 : 4 * K ^ 2 * ε ^ 2 * ‖u 2‖ ^ 2 ≤ M * ε ^ 2 * ‖u 2‖ ^ 2 := by gcongr
    have hb5 : 16 * K ^ 2 * ε ^ 2 * ‖u 5‖ ^ 2 ≤ M * ε ^ 2 * ‖u 5‖ ^ 2 := by gcongr
    have hb34 : 0 ≤ M * ε ^ 2 * (‖u 3‖ ^ 2 + ‖u 4‖ ^ 2) := by dsimp only [M]; positivity
    unfold normSq6
    linarith only [htri, hrem, hr0, hr1, hr2, hr5, hg0n, hb0, hb1, hb2, hb5, hb34]
  have hgnn : ‖g 0‖ ^ 2 / e ^ 2 + ‖g 1‖ ^ 2 / e ^ 2 + ‖g 2‖ ^ 2 / e ^ 2 = normSq3 g / e ^ 2 := by
    unfold normSq3; ring
  have hg1_nn : 0 ≤ ‖g 1‖ ^ 2 / e ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hu34_le : ε ^ 2 * ‖u 3‖ ^ 2 + 2 * ε ^ 2 * ‖u 4‖ ^ 2 ≤ 2 * ε ^ 2 * normSq6 u := by
    have h1 : ‖u 3‖ ^ 2 + 2 * ‖u 4‖ ^ 2 ≤ 2 * normSq6 u := by
      unfold normSq6
      linarith only [sq_nonneg ‖u 0‖, sq_nonneg ‖u 1‖, sq_nonneg ‖u 2‖, sq_nonneg ‖u 3‖,
        sq_nonneg ‖u 5‖]
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ε)
    linarith only [h2]
  have hmul4 : 16 * (1 + 16 * K ^ 2) * ε ^ 2 * normSq6 u + 2 * ε ^ 2 * normSq6 u ≤
      4 * (16 * (1 + 16 * K ^ 2) + 2) * ε ^ 2 * normSq6 u := by
    have hnn : 0 ≤ (16 * (1 + 16 * K ^ 2) + 2) * ε ^ 2 * normSq6 u := by
      have := normSq6_nonneg u; positivity
    linarith only [hnn]
  linarith only [hu1_b, hu3_b, hu5_b, hgnn, hg1_nn, hu34_le, hmul4]

/-- **Regime B with explicit polynomial-in-`1/F` constant**:
for `0 < κ_min ≤ κ_max`, there exist `L_B ≥ 2` and `cB₀ > 0` depending ONLY on `(κ_min, κ_max)`
such that for EVERY `F ≥ 1` and every `e ≥ (L_B * F) * ‖z‖`,
`(cB₀ / F ^ 3) / √(‖z‖² + e²) * normSq6 u ≤ scatNormalQuad + gaugePenalty`. -/
theorem regimeB_poly_coercive {κ_min κ_max : ℝ} (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) :
    ∃ LB ≥ (2 : ℝ), ∃ cB₀ > 0, ∀ {F : ℝ}, 1 ≤ F → ∀ (a₁ a₂ b ξ e : ℝ),
      (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      (LB * F) * ‖zParam F ξ‖ ≤ e →
      ∀ u : Fin 6 → ℂ,
        (cB₀ / F ^ 3) / Real.sqrt (‖zParam F ξ‖ ^ 2 + e ^ 2) * normSq6 u ≤
          scatNormalQuad F a₁ a₂ b ξ e 0 u + gaugePenalty F a₁ a₂ b ξ e 0 u := by
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκmin hκle
  set C_lead : ℝ := 14 * (2 + 8 * κ_max ^ 2)
  set C_Rv : ℝ := 6 * ((6 * κ_max) ^ 2 + 8)
  set C_Dg : ℝ := 16 * (1 + 16 * κ_max ^ 2) + 2
  set C_err : ℝ := 4 * C_lead * C_Rv + 4 * C_Dg
  have hClead : 0 < C_lead := by positivity
  have hCerr : 0 < C_err := by positivity
  set LB : ℝ := max 2 (Real.sqrt (2 * C_err))
  have hLB2 : 2 ≤ LB := le_max_left _ _
  have hLBsq : 2 * C_err ≤ LB ^ 2 := by
    have h1 := le_max_right 2 (Real.sqrt (2 * C_err))
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (by positivity)] at h2
  set wB : ℝ := Real.exp (-(1 / (2 * κ_min)))
  have hwB : 0 < wB := Real.exp_pos _
  set C_comb : ℝ := 2 * C_lead + 4
  have hCcomb : 0 < C_comb := by positivity
  refine ⟨LB, hLB2, min wB (1 / 2) / (2 * C_comb), by positivity,
    fun {F} hF a₁ a₂ b ξ e hbend heΛ u => ?_⟩
  have hF0 : 0 < F := by linarith
  have hzb : F ≤ ‖zParam F ξ‖ := le_norm_zParam hF0 ξ
  have hzp : 0 < ‖zParam F ξ‖ := norm_zParam_pos hF0 ξ
  have hLBF2 : 2 ≤ LB * F := by nlinarith
  have he2z : 2 * ‖zParam F ξ‖ ≤ e :=
    (mul_le_mul_of_nonneg_right hLBF2 hzp.le).trans heΛ
  have hep : 0 < e := by linarith
  set z := zParam F ξ
  set ε : ℝ := ‖z‖ / e
  have hεp : 0 < ε := div_pos hzp hep
  have hεΛ : ε ≤ 1 / (LB * F) := by
    rw [div_le_div_iff₀ hep (by positivity)]; linarith
  set δB : ℝ := 1 / Real.sqrt F
  have hδBp : 0 < δB := by positivity
  have hδB1 : δB ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.2 hF0), Real.one_le_sqrt]; exact hF
  have hδB_sq : δB ^ 2 = 1 / F := by
    dsimp only [δB]; rw [one_div_pow, Real.sq_sqrt hF0.le]
  have hδB_pow4 : δB ^ 4 = 1 / F ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hδB_sq, one_div_pow]
  have hδB_pow5_ge : 1 / F ^ 3 ≤ δB ^ 5 := by
    have h1 : δB ^ 5 = δB ^ 4 * δB := by ring
    have h2 : 1 / F ≤ δB := by
      dsimp only [δB]; rw [one_div_le_one_div hF0 (Real.sqrt_pos.2 hF0)]
      exact Real.sqrt_le_iff.2 ⟨hF0.le, by nlinarith⟩
    rw [h1, hδB_pow4]
    calc 1 / F ^ 3 = (1 / F ^ 2) * (1 / F) := by ring
      _ ≤ (1 / F ^ 2) * δB := by gcongr
  obtain ⟨ha1, ha2, hb⟩ :=
    bend_coeff_bounds (fun θ => ⟨lt_of_lt_of_le hκmin (hbend θ).1, (hbend θ).2⟩)
  set K : ℝ := κ_max / F
  have hK_le : K ≤ κ_max := div_le_self hκmax.le hF
  have hK_nn : 0 ≤ K := by positivity
  set uhat : ℂ := ((‖z‖ : ℝ) : ℂ) / z
  have huhat_n : ‖uhat‖ = 1 := by
    dsimp only [uhat]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hzp.le,
      div_self hzp.ne']
  set c₂ : ℂ := -(uhat ^ 2) * u 0
  set c₁ : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) * Complex.I * uhat * u 4
  set c₀ : ℂ := u 2 + 2 * (a₂ : ℂ) / z * u 0
  set p : ℝ → ℂ := fun s => c₀ + c₁ * (s : ℂ) + c₂ * ((s ^ 2 : ℝ) : ℂ)
  have hc_lead : ‖u 0‖ ^ 2 + ‖u 2‖ ^ 2 + ‖u 4‖ ^ 2 ≤
      (2 + 8 * κ_max ^ 2) * (‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2) := by
    have h0 : ‖u 0‖ ^ 2 = ‖c₂‖ ^ 2 := by dsimp only [c₂]; simp [norm_pow, huhat_n]
    have h4 : ‖u 4‖ ^ 2 = ‖c₁‖ ^ 2 / 2 := by
      dsimp only [c₁]
      simp [Complex.norm_I, huhat_n, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : ‖u 2‖ ^ 2 ≤ 2 * ‖c₀‖ ^ 2 + 8 * κ_max ^ 2 * ‖c₂‖ ^ 2 := by
      have heq : u 2 = c₀ - 2 * (a₂ : ℂ) / z * u 0 := by dsimp only [c₀]; ring
      rw [heq]
      have htri := norm_sq_sub_le_two c₀ (2 * (a₂ : ℂ) / z * u 0)
      have ha2z : ‖2 * (a₂ : ℂ) / z‖ ^ 2 ≤ (2 * κ_max) ^ 2 := by
        simp only [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
        have hle : 2 * |a₂| / ‖z‖ ≤ 2 * κ_max := by
          have : |a₂| / ‖z‖ ≤ κ_max :=
            ((div_le_div_of_nonneg_right ha2 hzp.le).trans
              (div_le_div_of_nonneg_left hκmax.le hF0 hzb)).trans hK_le
          rw [mul_div_assoc]; linarith only [this]
        exact pow_le_pow_left₀ (by positivity) hle 2
      have hmul : ‖2 * (a₂ : ℂ) / z * u 0‖ ^ 2 ≤ 4 * κ_max ^ 2 * ‖c₂‖ ^ 2 := by
        rw [norm_mul, mul_pow, h0]
        exact (mul_le_mul_of_nonneg_right ha2z (sq_nonneg _)).trans_eq (by ring)
      linarith only [htri, hmul]
    nlinarith only [h0, h4, h2, sq_nonneg ‖c₀‖, sq_nonneg ‖c₁‖, sq_nonneg ‖c₂‖, sq_nonneg κ_max]
  have hpart1 : ‖u 0‖ ^ 2 + ‖u 2‖ ^ 2 + ‖u 4‖ ^ 2 ≤
      2 * C_lead * F ^ 3 * (∫ s in (-δB)..δB,
        ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin (ε * s)) u‖ ^ 2) +
      4 * C_lead * C_Rv * F ^ 2 * ε ^ 2 * normSq6 u := by
    have hpoly := integral_poly2_Icc_scaled_ge hδBp hδB1 c₀ c₁ c₂
    have hsplit : ∫ s in (-δB)..δB, ‖p s‖ ^ 2 ≤
        2 * (∫ s in (-δB)..δB,
          ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin (ε * s)) u‖ ^ 2) +
        4 * δB * C_Rv * ε ^ 2 * normSq6 u := by
      have hpt : ∀ s ∈ Set.Icc (-δB) δB,
          ‖p s‖ ^ 2 ≤
            2 * ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin (ε * s)) u‖ ^ 2 +
            2 * (C_Rv * ε ^ 2 * normSq6 u) := by
        intro s hs
        have hs1 : s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have h1 : p s = rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin (ε * s)) u -
            (rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin (ε * s)) u - p s) := by ring
        rw [h1]
        have h2 := norm_sq_sub_le_two
          (rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin (ε * s)) u)
          (rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin (ε * s)) u - p s)
        have hrem := regimeB_poly_rem hF0 hκmax ha1 ha2 hb he2z hs1 u
        have hCRv_le : 6 * ((6 * (κ_max / F)) ^ 2 + 8) ≤ C_Rv := by
          dsimp only [C_Rv]
          have : (6 * (κ_max / F)) ^ 2 ≤ (6 * κ_max) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by gcongr) 2
          linarith
        have hrem' : ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin (ε * s)) u - p s‖ ^ 2 ≤
            C_Rv * ε ^ 2 * normSq6 u :=
          hrem.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCRv_le (sq_nonneg ε)) (normSq6_nonneg u))
        linarith only [h2, hrem']
      have hrc : Continuous (fun θ : ℝ => rayEval F a₁ a₂ b ξ e 0 θ u) := by
        simp_rw [rayEval_rotated_eq_trig]; fun_prop
      have hint_ray : IntervalIntegrable (fun s : ℝ =>
          2 * ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin (ε * s)) u‖ ^ 2)
          volume (-δB) δB :=
        (continuous_const.mul ((hrc.comp (continuous_const.sub
          (Real.continuous_arcsin.comp (continuous_const.mul continuous_id)))).norm.pow
            2)).intervalIntegrable _ _
      have hm := intervalIntegral.integral_mono_on (by linarith)
        ((by dsimp only [p]; fun_prop : Continuous _).intervalIntegrable _ _)
        (hint_ray.add intervalIntegrable_const) hpt
      rw [intervalIntegral.integral_add hint_ray intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hm
      simp only [sub_neg_eq_add, smul_eq_mul] at hm
      linarith only [hm]
    have hinv_δ5 : ‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 ≤
        7 / δB ^ 5 * ∫ s in (-δB)..δB, ‖p s‖ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hpoly (by positivity : 0 ≤ 7 / δB ^ 5)
      have hcancel : 7 / δB ^ 5 * (δB ^ 5 / 7 * (‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2)) =
          ‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 := by field_simp [hδBp.ne']
      linarith only [h, hcancel]
    have h7_le : 7 / δB ^ 5 ≤ 7 * F ^ 3 := by
      rw [div_le_iff₀ (by positivity)]
      have h := mul_le_mul_of_nonneg_left hδB_pow5_ge (by positivity : 0 ≤ 7 * F ^ 3)
      have : 7 * F ^ 3 * (1 / F ^ 3) = 7 := by field_simp [hF0.ne']
      linarith
    have h7δ : 7 / δB ^ 5 * (4 * δB) = 28 * F ^ 2 := by
      have : 7 / δB ^ 5 * (4 * δB) = 28 / δB ^ 4 := by field_simp [hδBp.ne']; ring
      rw [this, hδB_pow4]; field_simp [hF0.ne']
    set I_ray : ℝ := ∫ s in (-δB)..δB,
        ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin (ε * s)) u‖ ^ 2
    have hInt_nn : 0 ≤ I_ray :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
    have hcomb1 : ‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 ≤
        14 * F ^ 3 * I_ray +
        28 * C_Rv * F ^ 2 * ε ^ 2 * normSq6 u := by
      have h1 := hinv_δ5.trans (mul_le_mul_of_nonneg_left hsplit (by positivity))
      have h2 : 7 / δB ^ 5 * (2 * I_ray) ≤ 14 * F ^ 3 * I_ray := by
        calc 7 / δB ^ 5 * (2 * I_ray) = (7 / δB ^ 5) * 2 * I_ray := by ring
          _ ≤ (7 * F ^ 3) * 2 * I_ray := by gcongr
          _ = 14 * F ^ 3 * I_ray := by ring
      have h3 : 7 / δB ^ 5 * (4 * δB * C_Rv * ε ^ 2 * normSq6 u) =
          28 * C_Rv * F ^ 2 * ε ^ 2 * normSq6 u := by
        calc 7 / δB ^ 5 * (4 * δB * C_Rv * ε ^ 2 * normSq6 u)
            = (7 / δB ^ 5 * (4 * δB)) * (C_Rv * ε ^ 2 * normSq6 u) := by ring
          _ = 28 * F ^ 2 * (C_Rv * ε ^ 2 * normSq6 u) := by rw [h7δ]
          _ = 28 * C_Rv * F ^ 2 * ε ^ 2 * normSq6 u := by ring
      linarith only [h1, h2, h3]
    have hmul := hc_lead.trans (mul_le_mul_of_nonneg_left hcomb1 (by positivity))
    dsimp only [C_lead]
    have hnn1 : 0 ≤ (2 + 8 * κ_max ^ 2) * (14 * F ^ 3 * I_ray) := by positivity
    have hnn2 : 0 ≤ (2 + 8 * κ_max ^ 2) * (28 * C_Rv * F ^ 2 * ε ^ 2 * normSq6 u) := by
      have := normSq6_nonneg u; positivity
    linarith only [hmul, hnn1, hnn2]
  have hpart2_raw := regimeB_div_bound hF0 hκmax ha1 ha2 hb he2z u
  have hpart2 : ‖u 1‖ ^ 2 + ‖u 3‖ ^ 2 + ‖u 5‖ ^ 2 ≤
      4 * (normSq3 (divScatCurved F a₁ a₂ b ξ e 0 u) / e ^ 2) +
      4 * C_Dg * F ^ 2 * ε ^ 2 * normSq6 u := by
    have hCDg_le : 16 * (1 + 16 * K ^ 2) + 2 ≤ C_Dg := by
      dsimp only [C_Dg]
      have : K ^ 2 ≤ κ_max ^ 2 := pow_le_pow_left₀ hK_nn hK_le 2
      linarith
    have hF2 : 1 ≤ F ^ 2 := one_le_pow₀ hF
    have h2 : 4 * (16 * (1 + 16 * K ^ 2) + 2) * ε ^ 2 * normSq6 u ≤
        4 * C_Dg * F ^ 2 * ε ^ 2 * normSq6 u := by
      have := normSq6_nonneg u
      calc 4 * (16 * (1 + 16 * K ^ 2) + 2) * ε ^ 2 * normSq6 u
          ≤ 4 * C_Dg * ε ^ 2 * normSq6 u := by gcongr
        _ = 4 * C_Dg * 1 * ε ^ 2 * normSq6 u := by ring
        _ ≤ 4 * C_Dg * F ^ 2 * ε ^ 2 * normSq6 u := by gcongr
    linarith only [hpart2_raw, h2]
  have habsorb : C_err * F ^ 2 * ε ^ 2 ≤ 1 / 2 := by
    have h1 : ε ^ 2 ≤ 1 / (LB ^ 2 * F ^ 2) := by
      have h := pow_le_pow_left₀ hεp.le hεΛ 2
      rwa [one_div_pow, mul_pow] at h
    calc C_err * F ^ 2 * ε ^ 2 ≤ C_err * F ^ 2 * (1 / (LB ^ 2 * F ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C_err / LB ^ 2 := by field_simp [hF0.ne', (by linarith : (0 : ℝ) < LB).ne']
      _ ≤ C_err / (2 * C_err) := div_le_div_of_nonneg_left hCerr.le (by positivity) hLBsq
      _ = 1 / 2 := by field_simp [hCerr.ne']
  set g := divScatCurved F a₁ a₂ b ξ e 0 u
  set I_ray : ℝ := ∫ s in (-δB)..δB,
      ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin (ε * s)) u‖ ^ 2
  have hsum : normSq6 u / 2 ≤ 2 * C_lead * F ^ 3 * I_ray + 4 * (normSq3 g / e ^ 2) := by
    have h6 : normSq6 u =
        (‖u 0‖ ^ 2 + ‖u 2‖ ^ 2 + ‖u 4‖ ^ 2) + (‖u 1‖ ^ 2 + ‖u 3‖ ^ 2 + ‖u 5‖ ^ 2) := by
      unfold normSq6; ring
    have hce : 4 * C_lead * C_Rv * F ^ 2 * ε ^ 2 * normSq6 u +
        4 * C_Dg * F ^ 2 * ε ^ 2 * normSq6 u = C_err * F ^ 2 * ε ^ 2 * normSq6 u := by
      dsimp only [C_err]; ring
    have hadd : normSq6 u ≤
        2 * C_lead * F ^ 3 * I_ray +
        4 * (normSq3 g / e ^ 2) + C_err * F ^ 2 * ε ^ 2 * normSq6 u := by
      linarith only [h6, hpart1, hpart2, hce]
    nlinarith only [hadd, habsorb, normSq6_nonneg u]
  set R : ℝ := Real.sqrt (‖z‖ ^ 2 + e ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.2 (by positivity)
  have he_le_R : e ≤ R := by
    rw [Real.le_sqrt hep.le (by positivity)]; nlinarith only [sq_nonneg ‖z‖]
  have hsub_int := scatNormalQuad_ge_sin_sub_narrow hF hκmin (fun θ => (hbend θ).1) he2z u
  have hgauge_B : (1 / 2) / R * (normSq3 g / e ^ 2) ≤ gaugePenalty F a₁ a₂ b ξ e 0 u := by
    unfold gaugePenalty
    have hR0 : Real.sqrt (‖z‖ ^ 2 + e ^ 2 + 0 ^ 2) = R := by simp [R]
    rw [hR0]
    have h1 : (1 / 2) / R * (normSq3 g / e ^ 2) = normSq3 g / (2 * R * e ^ 2) := by
      field_simp [hR_pos.ne', hep.ne']
    have h2 : 1 / R ^ 3 * normSq3 g = normSq3 g / R ^ 3 := by ring
    rw [h1, h2]
    refine div_le_div_of_nonneg_left (normSq3_nonneg g) (pow_pos hR_pos 3) ?_
    have hR2 : R ^ 2 ≤ 2 * e ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; nlinarith only [he2z, hzp]
    have h3 := mul_le_mul_of_nonneg_left hR2 hR_pos.le
    linarith only [h3]
  have h1R_e : 1 / R ≤ 1 / e := one_div_le_one_div_of_le hep he_le_R
  have hInt_nn : 0 ≤ I_ray :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
  have hquad_B : wB / R * I_ray ≤ scatNormalQuad F a₁ a₂ b ξ e 0 u := by
    have h1 : wB / R ≤ wB / e := by gcongr
    exact (mul_le_mul_of_nonneg_right h1 hInt_nn).trans hsub_int
  have hF3_ge1 : 1 ≤ F ^ 3 := one_le_pow₀ hF
  have hsum2 : normSq6 u / (2 * C_comb * F ^ 3) ≤ I_ray + normSq3 g / e ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hGnn : 0 ≤ normSq3 g / e ^ 2 := div_nonneg (normSq3_nonneg g) (sq_nonneg e)
    have h4F : 4 * (normSq3 g / e ^ 2) ≤ 4 * F ^ 3 * (normSq3 g / e ^ 2) := by
      calc 4 * (normSq3 g / e ^ 2) = 4 * 1 * (normSq3 g / e ^ 2) := by ring
        _ ≤ 4 * F ^ 3 * (normSq3 g / e ^ 2) := by gcongr
    dsimp only [C_comb]
    nlinarith only [hsum, h4F, hInt_nn, hGnn, hClead, hF3_ge1]
  calc min wB (1 / 2) / (2 * C_comb) / F ^ 3 / R * normSq6 u
      = min wB (1 / 2) / R * (normSq6 u / (2 * C_comb * F ^ 3)) := by
        field_simp [hCcomb.ne', hF0.ne', hR_pos.ne']
    _ ≤ min wB (1 / 2) / R * (I_ray + normSq3 g / e ^ 2) :=
        mul_le_mul_of_nonneg_left hsum2 (by positivity)
    _ = min wB (1 / 2) / R * I_ray + min wB (1 / 2) / R * (normSq3 g / e ^ 2) := by ring
    _ ≤ wB / R * I_ray + (1 / 2) / R * (normSq3 g / e ^ 2) := by
        have hGnn : 0 ≤ normSq3 g / e ^ 2 := div_nonneg (normSq3_nonneg g) (sq_nonneg e)
        gcongr
        · exact min_le_left _ _
        · exact min_le_right _ _
    _ ≤ scatNormalQuad F a₁ a₂ b ξ e 0 u + gaugePenalty F a₁ a₂ b ξ e 0 u :=
        add_le_add hquad_B hgauge_B

/-! ## Section 4: Regime A polynomial-in-`1/F` coercivity -/

private lemma schur_system_eqs {F : ℝ} (hF : 0 < F) (a₁ a₂ b ξ e : ℝ) (u : Fin 6 → ℂ) :
    let A := coeffA F a₁ ξ e u
    let B := coeffB F b ξ e u
    let C := coeffC F a₂ ξ u
    let g := divScatCurved F a₁ a₂ b ξ e 0 u
    let r₀ := g 0 - 2 * (a₁ : ℂ) * A - 2 * (a₂ : ℂ) * C -
      2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) * B
    let r₁ := g 1 + Complex.I * (e : ℂ) * A
    let r₂ := g 2 + Complex.I * (e : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * B
    schurS00 F a₁ a₂ b ξ e * u 0 + schurS01 F a₁ ξ e * u 3 + schurS02 F b ξ e * u 4 = r₀ ∧
    schurS10 F a₁ ξ e * u 0 + schurS11 F ξ e * u 3 = r₁ ∧
    schurS20 F b ξ e * u 0 + schurS22 F ξ e * u 4 = r₂ := by
  have hz : zParam F ξ ≠ 0 := zParam_ne_zero hF ξ
  have hs2 : (((Real.sqrt 2 : ℝ) : ℂ)) ≠ 0 := sqrt2_ne_zero_complex
  have hs2sq : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := sqrt2_sq_complex
  have hs2_3 : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 3 = 2 * ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [pow_succ, hs2sq]
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  refine ⟨?_, ?_, ?_⟩
  · unfold schurS00 schurS01 schurS02 coeffA coeffB coeffC divScatCurved
    dsimp only; push_cast; field_simp [hz, hs2]; ring_nf; simp only [hs2sq, hs2_3]; ring
  · unfold schurS10 schurS11 coeffA divScatCurved
    dsimp only; push_cast; field_simp [hz, hs2]; ring_nf; simp only [hs2sq, hI2]; ring
  · unfold schurS20 schurS22 coeffB divScatCurved
    dsimp only; push_cast; field_simp [hz, hs2]; ring_nf; simp only [hI2]; ring

private lemma schur_elim_u0 {F : ℝ} (hF : 0 < F) (a₁ a₂ b ξ e : ℝ) (u : Fin 6 → ℂ) :
    let A := coeffA F a₁ ξ e u
    let B := coeffB F b ξ e u
    let C := coeffC F a₂ ξ u
    let g := divScatCurved F a₁ a₂ b ξ e 0 u
    let r₀ := g 0 - 2 * (a₁ : ℂ) * A - 2 * (a₂ : ℂ) * C -
      2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) * B
    let r₁ := g 1 + Complex.I * (e : ℂ) * A
    let r₂ := g 2 + Complex.I * (e : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * B
    schur3Det F a₁ a₂ b ξ e * u 0 =
      schurS11 F ξ e * schurS22 F ξ e * r₀ -
      schurS01 F a₁ ξ e * schurS22 F ξ e * r₁ -
      schurS02 F b ξ e * schurS11 F ξ e * r₂ := by
  obtain ⟨h0, h1, h2⟩ := schur_system_eqs hF a₁ a₂ b ξ e u
  unfold schur3Det
  linear_combination
    schurS11 F ξ e * schurS22 F ξ e * h0 -
    schurS01 F a₁ ξ e * schurS22 F ξ e * h1 -
    schurS02 F b ξ e * schurS11 F ξ e * h2

/-- Polynomial-degree upper bound for Regime A's Schur inversion: for `1 ≤ Λ₀` and `0 < K`,
`normSq6 u ≤ regAConst K * Λ₀ ^ 16 * (‖A‖² + ‖B‖² + ‖C‖² + normSq3 g / ‖z‖²)`. -/
private def regAConst (K : ℝ) : ℝ :=
  let cr0 := 4 * (1 + 24 * K ^ 2)
  let c0 := 12 * (36 * cr0 + 16 * (2 * K + 1) ^ 2 * 4 + 144 * K ^ 2 * 4)
  let c3 := 4 * (4 + (1 + 2 * K) ^ 2 * c0)
  let c4 := 4 * (4 + (2 * K) ^ 2 * c0)
  let c1 := 3 * (1 + (1 + 2 * K) ^ 2 * c0 + 2 * c3)
  let c2 := 2 * (1 + (2 * K) ^ 2 * c0)
  let c5 := 3 * (1 + (4 * K) ^ 2 * c0 + c4)
  c0 + c1 + c2 + c3 + c4 + c5

private lemma regAConst_pos {K : ℝ} (_hK : 0 < K) : 0 < regAConst K := by
  unfold regAConst; positivity

private lemma regimeA_normSq6_poly_le {F K Λ₀ a₁ a₂ b ξ e : ℝ}
    (hF : 0 < F) (hK : 0 < K) (hΛ : 1 ≤ Λ₀)
    (ha1K : |a₁| / ‖zParam F ξ‖ ≤ K) (ha2K : |a₂| / ‖zParam F ξ‖ ≤ K)
    (hbK : |b| / ‖zParam F ξ‖ ≤ K) (he0 : 0 ≤ e) (heΛ : e ≤ Λ₀ * ‖zParam F ξ‖)
    (u : Fin 6 → ℂ) :
    normSq6 u ≤ regAConst K * Λ₀ ^ 16 *
      (‖coeffA F a₁ ξ e u‖ ^ 2 + ‖coeffB F b ξ e u‖ ^ 2 + ‖coeffC F a₂ ξ u‖ ^ 2 +
        normSq3 (divScatCurved F a₁ a₂ b ξ e 0 u) / ‖zParam F ξ‖ ^ 2) := by
  set z := zParam F ξ
  have hzp : 0 < ‖z‖ := norm_zParam_pos hF ξ
  have hez : e / ‖z‖ ≤ Λ₀ := (div_le_iff₀ hzp).2 heΛ
  have hs2_gt1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs2_le2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hΛ2 : 1 ≤ Λ₀ ^ 2 := by nlinarith
  set A := coeffA F a₁ ξ e u
  set B := coeffB F b ξ e u
  set C := coeffC F a₂ ξ u
  set g := divScatCurved F a₁ a₂ b ξ e 0 u
  set E_ABC : ℝ := ‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2 + normSq3 g / ‖z‖ ^ 2
  have hg_nn : 0 ≤ normSq3 g / ‖z‖ ^ 2 := div_nonneg (normSq3_nonneg g) (sq_nonneg _)
  have hE_nn : 0 ≤ E_ABC := by dsimp only [E_ABC]; positivity
  have hA_le : ‖A‖ ^ 2 ≤ E_ABC := by dsimp only [E_ABC]; linarith [sq_nonneg ‖B‖, sq_nonneg ‖C‖]
  have hB_le : ‖B‖ ^ 2 ≤ E_ABC := by dsimp only [E_ABC]; linarith [sq_nonneg ‖A‖, sq_nonneg ‖C‖]
  have hC_le : ‖C‖ ^ 2 ≤ E_ABC := by dsimp only [E_ABC]; linarith [sq_nonneg ‖A‖, sq_nonneg ‖B‖]
  have hG_le : normSq3 g / ‖z‖ ^ 2 ≤ E_ABC := by
    dsimp only [E_ABC]; linarith [sq_nonneg ‖A‖, sq_nonneg ‖B‖, sq_nonneg ‖C‖]
  set r₀ : ℂ := g 0 - 2 * (a₁ : ℂ) * A - 2 * (a₂ : ℂ) * C -
    2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) * B
  set r₁ : ℂ := g 1 + Complex.I * (e : ℂ) * A
  set r₂ : ℂ := g 2 + Complex.I * (e : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * B
  set cr0 : ℝ := 4 * (1 + 24 * K ^ 2)
  have hcr0_nn : 0 ≤ cr0 := by positivity
  have hr0 : ‖r₀‖ ^ 2 ≤ cr0 * ‖z‖ ^ 2 * E_ABC := by
    have h1 : ‖r₀‖ ^ 2 ≤ 4 * (‖g 0‖ ^ 2 + ‖-2 * (a₁ : ℂ) * A‖ ^ 2 +
        ‖-2 * (a₂ : ℂ) * C‖ ^ 2 + ‖-2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) * B‖ ^ 2) := by
      have : r₀ = g 0 + (-2 * (a₁ : ℂ) * A) + (-2 * (a₂ : ℂ) * C) +
          (-2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) * B) := by ring
      rw [this]; exact norm_sq_sum4_le _ _ _ _
    have ht1 : ‖-2 * (a₁ : ℂ) * A‖ ^ 2 ≤ 4 * K ^ 2 * ‖z‖ ^ 2 * E_ABC := by
      simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        mul_pow]
      have h : |a₁| ≤ K * ‖z‖ := (div_le_iff₀ hzp).1 ha1K
      have hsq : (2 * |a₁|) ^ 2 ≤ (2 * K * ‖z‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hmul := mul_le_mul hsq hA_le (sq_nonneg _) (by positivity)
      linarith only [hmul]
    have ht2 : ‖-2 * (a₂ : ℂ) * C‖ ^ 2 ≤ 4 * K ^ 2 * ‖z‖ ^ 2 * E_ABC := by
      simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        mul_pow]
      have h : |a₂| ≤ K * ‖z‖ := (div_le_iff₀ hzp).1 ha2K
      have hsq : (2 * |a₂|) ^ 2 ≤ (2 * K * ‖z‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hmul := mul_le_mul hsq hC_le (sq_nonneg _) (by positivity)
      linarith only [hmul]
    have ht3 : ‖-2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) * B‖ ^ 2 ≤
        16 * K ^ 2 * ‖z‖ ^ 2 * E_ABC := by
      simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_eq_abs, mul_pow]
      have h : Real.sqrt 2 * |b| ≤ 2 * (K * ‖z‖) :=
        mul_le_mul hs2_le2 ((div_le_iff₀ hzp).1 hbK) (abs_nonneg b) (by norm_num)
      have hsq : (2 * Real.sqrt 2 * |b|) ^ 2 ≤ (4 * K * ‖z‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hmul := mul_le_mul hsq hB_le (sq_nonneg _) (by positivity)
      linarith only [hmul]
    have hg0 : ‖g 0‖ ^ 2 ≤ ‖z‖ ^ 2 * E_ABC := by
      have h0 : ‖g 0‖ ^ 2 ≤ ‖z‖ ^ 2 * (normSq3 g / ‖z‖ ^ 2) := by
        rw [mul_div_cancel₀ _ (pow_ne_zero 2 hzp.ne')]
        unfold normSq3; nlinarith only [sq_nonneg ‖g 1‖, sq_nonneg ‖g 2‖]
      exact h0.trans (mul_le_mul_of_nonneg_left hG_le (sq_nonneg _))
    dsimp only [cr0]; linarith only [h1, ht1, ht2, ht3, hg0]
  have hr1 : ‖r₁‖ ^ 2 ≤ 4 * Λ₀ ^ 2 * ‖z‖ ^ 2 * E_ABC := by
    have h1 := norm_sq_add_le_two (g 1) (Complex.I * (e : ℂ) * A)
    have ht : ‖Complex.I * (e : ℂ) * A‖ ^ 2 ≤ Λ₀ ^ 2 * ‖z‖ ^ 2 * E_ABC := by
      simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg he0,
        mul_pow]
      have hsq : e ^ 2 ≤ (Λ₀ * ‖z‖) ^ 2 := pow_le_pow_left₀ he0 heΛ 2
      have hmul := mul_le_mul hsq hA_le (sq_nonneg _) (by positivity)
      linarith only [hmul]
    have hg1 : ‖g 1‖ ^ 2 ≤ Λ₀ ^ 2 * ‖z‖ ^ 2 * E_ABC := by
      have h0 : ‖g 1‖ ^ 2 ≤ ‖z‖ ^ 2 * (normSq3 g / ‖z‖ ^ 2) := by
        rw [mul_div_cancel₀ _ (pow_ne_zero 2 hzp.ne')]
        unfold normSq3; nlinarith only [sq_nonneg ‖g 0‖, sq_nonneg ‖g 2‖]
      have h0' := h0.trans (mul_le_mul_of_nonneg_left hG_le (sq_nonneg _))
      nlinarith only [h0', hΛ2, sq_nonneg ‖z‖, hE_nn]
    linarith only [h1, ht, hg1]
  have hr2 : ‖r₂‖ ^ 2 ≤ 4 * Λ₀ ^ 2 * ‖z‖ ^ 2 * E_ABC := by
    have h1 := norm_sq_add_le_two (g 2) (Complex.I * (e : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * B)
    have ht : ‖Complex.I * (e : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * B‖ ^ 2 ≤
        Λ₀ ^ 2 * ‖z‖ ^ 2 * E_ABC := by
      simp only [norm_mul, norm_div, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg he0, Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow]
      have hd : e / Real.sqrt 2 ≤ e := div_le_self he0 hs2_gt1
      have hsq : (e / Real.sqrt 2) ^ 2 ≤ (Λ₀ * ‖z‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hd.trans heΛ) 2
      have hmul := mul_le_mul hsq hB_le (sq_nonneg _) (by positivity)
      linarith only [hmul]
    have hg2 : ‖g 2‖ ^ 2 ≤ Λ₀ ^ 2 * ‖z‖ ^ 2 * E_ABC := by
      have h0 : ‖g 2‖ ^ 2 ≤ ‖z‖ ^ 2 * (normSq3 g / ‖z‖ ^ 2) := by
        rw [mul_div_cancel₀ _ (pow_ne_zero 2 hzp.ne')]
        unfold normSq3; nlinarith only [sq_nonneg ‖g 0‖, sq_nonneg ‖g 1‖]
      have h0' := h0.trans (mul_le_mul_of_nonneg_left hG_le (sq_nonneg _))
      nlinarith only [h0', hΛ2, sq_nonneg ‖z‖, hE_nn]
    linarith only [h1, ht, hg2]
  have hS11 : ‖schurS11 F ξ e‖ ≤ 3 * Λ₀ ^ 2 * ‖z‖ := by
    unfold schurS11; rw [norm_neg]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_of_nonneg he0, Complex.norm_conj]
    have h1 : Real.sqrt 2 * e ^ 2 / ‖z‖ ≤ 2 * Λ₀ ^ 2 * ‖z‖ := by
      rw [div_le_iff₀ hzp]
      have hsq : e ^ 2 ≤ (Λ₀ * ‖z‖) ^ 2 := pow_le_pow_left₀ he0 heΛ 2
      nlinarith only [hsq, hs2_le2, sq_nonneg e]
    have h2 : ‖z‖ / Real.sqrt 2 ≤ Λ₀ ^ 2 * ‖z‖ :=
      (div_le_self hzp.le hs2_gt1).trans (by nlinarith only [hΛ2, hzp])
    linarith only [h1, h2]
  have hS22 : ‖schurS22 F ξ e‖ ≤ 2 * Λ₀ ^ 2 * ‖z‖ := by
    unfold schurS22; rw [norm_neg]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_of_nonneg he0, Complex.norm_conj]
    have h1 : ‖z‖ / Real.sqrt 2 ≤ Λ₀ ^ 2 * ‖z‖ :=
      (div_le_self hzp.le hs2_gt1).trans (by nlinarith only [hΛ2, hzp])
    have h2 : e ^ 2 / (Real.sqrt 2 * ‖z‖) ≤ Λ₀ ^ 2 * ‖z‖ := by
      rw [div_le_iff₀ (mul_pos (Real.sqrt_pos.2 (by norm_num)) hzp)]
      have hsq : e ^ 2 ≤ (Λ₀ * ‖z‖) ^ 2 := pow_le_pow_left₀ he0 heΛ 2
      nlinarith only [hsq, hs2_gt1, sq_nonneg ‖z‖, sq_nonneg Λ₀]
    linarith only [h1, h2]
  have hS01 : ‖schurS01 F a₁ ξ e‖ ≤ 2 * (2 * K + 1) * Λ₀ * ‖z‖ := by
    unfold schurS01
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, norm_div, norm_neg, Complex.norm_ofNat, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_of_nonneg he0, Real.norm_eq_abs,
      mul_one, one_mul]
    have ht1 : 2 * |a₁| * (Real.sqrt 2 * e / ‖z‖) ≤ 4 * K * Λ₀ * ‖z‖ := by
      have ha : |a₁| ≤ K * ‖z‖ := (div_le_iff₀ hzp).1 ha1K
      have he : Real.sqrt 2 * e / ‖z‖ ≤ 2 * Λ₀ := by
        rw [div_le_iff₀ hzp]
        have hm := mul_le_mul hs2_le2 heΛ he0 (by norm_num)
        linarith only [hm]
      have := mul_le_mul ha he (by positivity) (by positivity)
      linarith only [this]
    have ht2 : e / Real.sqrt 2 ≤ 2 * Λ₀ * ‖z‖ :=
      ((div_le_self he0 hs2_gt1).trans heΛ).trans (by nlinarith only [hΛ, hzp])
    dsimp only [z] at ht1 ht2 ⊢; linarith only [ht1, ht2]
  have hS02 : ‖schurS02 F b ξ e‖ ≤ 4 * K * Λ₀ * ‖z‖ := by
    unfold schurS02
    simp only [norm_mul, norm_div, norm_neg, Complex.norm_ofNat, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_of_nonneg he0, Real.norm_eq_abs, one_mul]
    have hb' : |b| ≤ K * ‖z‖ := (div_le_iff₀ hzp).1 hbK
    have h1 : Real.sqrt 2 * |b| ≤ 2 * K * ‖z‖ := by
      have := mul_le_mul hs2_le2 hb' (abs_nonneg b) (by norm_num); linarith only [this]
    have h2 := mul_le_mul h1 hez (by positivity) (by positivity)
    linarith only [h2]
  have hquad_bd : ‖-(e / z) ^ 2 + 2 * (a₁ : ℂ) / z‖ ≤ (1 + 2 * K) * Λ₀ ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_neg, norm_pow, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg he0, Real.norm_eq_abs]
    have hsq : (e / ‖z‖) ^ 2 ≤ Λ₀ ^ 2 := pow_le_pow_left₀ (by positivity) hez 2
    rw [mul_div_assoc]
    nlinarith only [hsq, ha1K, hΛ2, hK]
  have hS10 : ‖schurS10 F a₁ ξ e‖ ≤ (1 + 2 * K) * Λ₀ ^ 3 * ‖z‖ := by
    unfold schurS10
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg he0]
    exact (mul_le_mul heΛ hquad_bd (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hS20 : ‖schurS20 F b ξ e‖ ≤ 2 * K * Λ₀ * ‖z‖ := by
    unfold schurS20
    simp only [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg he0, Real.norm_eq_abs]
    have hb' : |b| ≤ K * ‖z‖ := (div_le_iff₀ hzp).1 hbK
    have h1 := mul_le_mul hez hb' (abs_nonneg b) (by positivity)
    have h2 : 2 * e * |b| / ‖z‖ = 2 * ((e / ‖z‖) * |b|) := by ring
    rw [h2]; linarith only [h1]
  set c0 : ℝ := 12 * (36 * cr0 + 16 * (2 * K + 1) ^ 2 * 4 + 144 * K ^ 2 * 4)
  have hc0_nn : 0 ≤ c0 := by positivity
  have hu0 : ‖u 0‖ ^ 2 ≤ c0 * Λ₀ ^ 8 * E_ABC := by
    have helim := schur_elim_u0 hF a₁ a₂ b ξ e u
    have hdet := norm_schur3Det_ge hF a₁ a₂ b ξ e
    have hlhs : (‖z‖ ^ 3 / 2) ^ 2 * ‖u 0‖ ^ 2 ≤ ‖schur3Det F a₁ a₂ b ξ e * u 0‖ ^ 2 := by
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hdet 2) (sq_nonneg _)
    have hrhs : ‖schur3Det F a₁ a₂ b ξ e * u 0‖ ^ 2 ≤
        3 * (36 * cr0 + 16 * (2 * K + 1) ^ 2 * 4 + 144 * K ^ 2 * 4) *
          Λ₀ ^ 8 * ‖z‖ ^ 6 * E_ABC := by
      rw [helim]
      have hrew : schurS11 F ξ e * schurS22 F ξ e * r₀ -
          schurS01 F a₁ ξ e * schurS22 F ξ e * r₁ -
          schurS02 F b ξ e * schurS11 F ξ e * r₂ =
        schurS11 F ξ e * schurS22 F ξ e * r₀ +
          (-(schurS01 F a₁ ξ e * schurS22 F ξ e * r₁)) +
          (-(schurS02 F b ξ e * schurS11 F ξ e * r₂)) := by ring
      have htri := hrew ▸ norm_sq_sum3_le (schurS11 F ξ e * schurS22 F ξ e * r₀)
        (-(schurS01 F a₁ ξ e * schurS22 F ξ e * r₁))
        (-(schurS02 F b ξ e * schurS11 F ξ e * r₂))
      have ht0 : ‖schurS11 F ξ e * schurS22 F ξ e * r₀‖ ^ 2 ≤
          36 * cr0 * Λ₀ ^ 8 * ‖z‖ ^ 6 * E_ABC := by
        simp only [norm_mul, mul_pow]
        have h12 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hS11 2)
          (pow_le_pow_left₀ (norm_nonneg _) hS22 2) (sq_nonneg _) (by positivity)
        have h123 := mul_le_mul h12 hr0 (sq_nonneg _) (by positivity)
        linarith only [h123]
      have ht1 : ‖-(schurS01 F a₁ ξ e * schurS22 F ξ e * r₁)‖ ^ 2 ≤
          16 * (2 * K + 1) ^ 2 * 4 * Λ₀ ^ 8 * ‖z‖ ^ 6 * E_ABC := by
        simp only [norm_neg, norm_mul, mul_pow]
        have h12 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hS01 2)
          (pow_le_pow_left₀ (norm_nonneg _) hS22 2) (sq_nonneg _) (by positivity)
        have h123 := mul_le_mul h12 hr1 (sq_nonneg _) (by positivity)
        linarith only [h123]
      have ht2 : ‖-(schurS02 F b ξ e * schurS11 F ξ e * r₂)‖ ^ 2 ≤
          144 * K ^ 2 * 4 * Λ₀ ^ 8 * ‖z‖ ^ 6 * E_ABC := by
        simp only [norm_neg, norm_mul, mul_pow]
        have h12 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hS02 2)
          (pow_le_pow_left₀ (norm_nonneg _) hS11 2) (sq_nonneg _) (by positivity)
        have h123 := mul_le_mul h12 hr2 (sq_nonneg _) (by positivity)
        linarith only [h123]
      linarith only [htri, ht0, ht1, ht2]
    have hz6 : 0 < ‖z‖ ^ 6 := pow_pos hzp 6
    dsimp only [c0]; nlinarith only [hlhs, hrhs, hz6]
  obtain ⟨_, hrow1, hrow2⟩ := schur_system_eqs hF a₁ a₂ b ξ e u
  set c3 : ℝ := 4 * (4 + (1 + 2 * K) ^ 2 * c0)
  have hu3 : ‖u 3‖ ^ 2 ≤ c3 * Λ₀ ^ 14 * E_ABC := by
    have hlow := norm_schurS11_ge hF ξ e
    have hsq : ‖z‖ ^ 2 / 2 * ‖u 3‖ ^ 2 ≤ ‖schurS11 F ξ e * u 3‖ ^ 2 := by
      rw [norm_mul, mul_pow]
      have h2 := pow_le_pow_left₀ (by positivity) hlow 2
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h2
      exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    have heq : schurS11 F ξ e * u 3 = r₁ - schurS10 F a₁ ξ e * u 0 := eq_sub_of_add_eq' hrow1
    have hΛ2_14 : Λ₀ ^ 2 ≤ Λ₀ ^ 14 := pow_le_pow_right₀ hΛ (by norm_num)
    have hup : ‖schurS11 F ξ e * u 3‖ ^ 2 ≤
        2 * (4 + (1 + 2 * K) ^ 2 * c0) * Λ₀ ^ 14 * ‖z‖ ^ 2 * E_ABC := by
      rw [heq]
      have h1 := norm_sq_sub_le_two r₁ (schurS10 F a₁ ξ e * u 0)
      have hr1' : ‖r₁‖ ^ 2 ≤ 4 * Λ₀ ^ 14 * ‖z‖ ^ 2 * E_ABC := by
        refine hr1.trans ?_; gcongr
      have h2 : ‖schurS10 F a₁ ξ e * u 0‖ ^ 2 ≤
          (1 + 2 * K) ^ 2 * c0 * Λ₀ ^ 14 * ‖z‖ ^ 2 * E_ABC := by
        rw [norm_mul, mul_pow]
        exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hS10 2) hu0
          (sq_nonneg _) (by positivity)).trans_eq (by ring)
      linarith only [h1, hr1', h2]
    have hz2 : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hzp
    dsimp only [c3]; nlinarith only [hsq, hup, hz2]
  set c4 : ℝ := 4 * (4 + (2 * K) ^ 2 * c0)
  have hu4 : ‖u 4‖ ^ 2 ≤ c4 * Λ₀ ^ 10 * E_ABC := by
    have hlow := norm_schurS22_ge hF ξ e
    have hsq : ‖z‖ ^ 2 / 2 * ‖u 4‖ ^ 2 ≤ ‖schurS22 F ξ e * u 4‖ ^ 2 := by
      rw [norm_mul, mul_pow]
      have h2 := pow_le_pow_left₀ (by positivity) hlow 2
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h2
      exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    have heq : schurS22 F ξ e * u 4 = r₂ - schurS20 F b ξ e * u 0 := eq_sub_of_add_eq' hrow2
    have hΛ2_10 : Λ₀ ^ 2 ≤ Λ₀ ^ 10 := pow_le_pow_right₀ hΛ (by norm_num)
    have hup : ‖schurS22 F ξ e * u 4‖ ^ 2 ≤
        2 * (4 + (2 * K) ^ 2 * c0) * Λ₀ ^ 10 * ‖z‖ ^ 2 * E_ABC := by
      rw [heq]
      have h1 := norm_sq_sub_le_two r₂ (schurS20 F b ξ e * u 0)
      have hr2' : ‖r₂‖ ^ 2 ≤ 4 * Λ₀ ^ 10 * ‖z‖ ^ 2 * E_ABC := by
        refine hr2.trans ?_; gcongr
      have h2 : ‖schurS20 F b ξ e * u 0‖ ^ 2 ≤
          (2 * K) ^ 2 * c0 * Λ₀ ^ 10 * ‖z‖ ^ 2 * E_ABC := by
        rw [norm_mul, mul_pow]
        exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hS20 2) hu0
          (sq_nonneg _) (by positivity)).trans_eq (by ring)
      linarith only [h1, hr2', h2]
    have hz2 : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hzp
    dsimp only [c4]; nlinarith only [hsq, hup, hz2]
  have hΛ0_16 : (1 : ℝ) ≤ Λ₀ ^ 16 := one_le_pow₀ hΛ
  have hΛ8_16 : Λ₀ ^ 8 ≤ Λ₀ ^ 16 := pow_le_pow_right₀ hΛ (by norm_num)
  have hΛ10_16 : Λ₀ ^ 10 ≤ Λ₀ ^ 16 := pow_le_pow_right₀ hΛ (by norm_num)
  have hΛ12_16 : Λ₀ ^ 12 ≤ Λ₀ ^ 16 := pow_le_pow_right₀ hΛ (by norm_num)
  have hΛ14_16 : Λ₀ ^ 14 ≤ Λ₀ ^ 16 := pow_le_pow_right₀ hΛ (by norm_num)
  set c1 : ℝ := 3 * (1 + (1 + 2 * K) ^ 2 * c0 + 2 * c3)
  have hu1 : ‖u 1‖ ^ 2 ≤ c1 * Λ₀ ^ 16 * E_ABC := by
    have heq : u 1 = A + (-((-(e / z) ^ 2 + 2 * (a₁ : ℂ) / z) * u 0)) +
        (-(((Real.sqrt 2 : ℝ) : ℂ) * Complex.I * (e : ℂ) / z * u 3)) := by
      dsimp only [A, coeffA]; ring
    rw [heq]
    have h1 := norm_sq_sum3_le A (-((-(e / z) ^ 2 + 2 * (a₁ : ℂ) / z) * u 0))
      (-(((Real.sqrt 2 : ℝ) : ℂ) * Complex.I * (e : ℂ) / z * u 3))
    have ht1 : ‖-((-(e / z) ^ 2 + 2 * (a₁ : ℂ) / z) * u 0)‖ ^ 2 ≤
        (1 + 2 * K) ^ 2 * c0 * Λ₀ ^ 16 * E_ABC := by
      rw [norm_neg, norm_mul, mul_pow]
      have h12 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hquad_bd 2) hu0
        (sq_nonneg _) (by positivity)
      calc _ ≤ ((1 + 2 * K) * Λ₀ ^ 2) ^ 2 * (c0 * Λ₀ ^ 8 * E_ABC) := h12
        _ = (1 + 2 * K) ^ 2 * c0 * Λ₀ ^ 12 * E_ABC := by ring
        _ ≤ (1 + 2 * K) ^ 2 * c0 * Λ₀ ^ 16 * E_ABC := by gcongr
    have ht2 : ‖-(((Real.sqrt 2 : ℝ) : ℂ) * Complex.I * (e : ℂ) / z * u 3)‖ ^ 2 ≤
        2 * c3 * Λ₀ ^ 16 * E_ABC := by
      rw [norm_neg, norm_mul, mul_pow]
      have hc : ‖((Real.sqrt 2 : ℝ) : ℂ) * Complex.I * (e : ℂ) / z‖ ^ 2 ≤ 2 * Λ₀ ^ 2 := by
        simp only [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_of_nonneg he0]
        rw [mul_div_assoc, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hez 2) (by norm_num)
      exact (mul_le_mul hc hu3 (sq_nonneg _) (by positivity)).trans_eq (by ring)
    have hA16 : ‖A‖ ^ 2 ≤ Λ₀ ^ 16 * E_ABC :=
      hA_le.trans (by nlinarith only [hΛ0_16, hE_nn])
    dsimp only [c1]; linarith only [h1, ht1, ht2, hA16]
  set c2 : ℝ := 2 * (1 + (2 * K) ^ 2 * c0)
  have hu2 : ‖u 2‖ ^ 2 ≤ c2 * Λ₀ ^ 16 * E_ABC := by
    have heq : u 2 = C - 2 * (a₂ : ℂ) / z * u 0 := by dsimp only [C, coeffC]; ring
    rw [heq]
    have h1 := norm_sq_sub_le_two C (2 * (a₂ : ℂ) / z * u 0)
    have ht : ‖2 * (a₂ : ℂ) / z * u 0‖ ^ 2 ≤ (2 * K) ^ 2 * c0 * Λ₀ ^ 16 * E_ABC := by
      rw [norm_mul, mul_pow]
      have hc : ‖2 * (a₂ : ℂ) / z‖ ^ 2 ≤ (2 * K) ^ 2 := by
        simp only [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
        rw [mul_div_assoc]
        exact pow_le_pow_left₀ (by positivity) (by linarith only [ha2K]) 2
      have h12 := mul_le_mul hc hu0 (sq_nonneg _) (by positivity)
      calc _ ≤ (2 * K) ^ 2 * (c0 * Λ₀ ^ 8 * E_ABC) := h12
        _ = (2 * K) ^ 2 * c0 * Λ₀ ^ 8 * E_ABC := by ring
        _ ≤ (2 * K) ^ 2 * c0 * Λ₀ ^ 16 * E_ABC := by gcongr
    have hC16 : ‖C‖ ^ 2 ≤ Λ₀ ^ 16 * E_ABC :=
      hC_le.trans (by nlinarith only [hΛ0_16, hE_nn])
    dsimp only [c2]; linarith only [h1, ht, hC16]
  set c5 : ℝ := 3 * (1 + (4 * K) ^ 2 * c0 + c4)
  have hu5 : ‖u 5‖ ^ 2 ≤ c5 * Λ₀ ^ 16 * E_ABC := by
    have heq : u 5 = B + (-(2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) / z * u 0)) +
        (-(Complex.I * (e : ℂ) / z * u 4)) := by dsimp only [B, coeffB]; ring
    rw [heq]
    have h1 := norm_sq_sum3_le B (-(2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) / z * u 0))
      (-(Complex.I * (e : ℂ) / z * u 4))
    have ht1 : ‖-(2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) / z * u 0)‖ ^ 2 ≤
        (4 * K) ^ 2 * c0 * Λ₀ ^ 16 * E_ABC := by
      rw [norm_neg, norm_mul, mul_pow]
      have hc : ‖2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) / z‖ ^ 2 ≤ (4 * K) ^ 2 := by
        simp only [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_eq_abs]
        have hle : 2 * Real.sqrt 2 * |b| / ‖z‖ ≤ 4 * K := by
          rw [mul_div_assoc]
          have := mul_le_mul hs2_le2 hbK (by positivity) (by norm_num)
          linarith only [this]
        exact pow_le_pow_left₀ (by positivity) hle 2
      have h12 := mul_le_mul hc hu0 (sq_nonneg _) (by positivity)
      calc _ ≤ (4 * K) ^ 2 * (c0 * Λ₀ ^ 8 * E_ABC) := h12
        _ = (4 * K) ^ 2 * c0 * Λ₀ ^ 8 * E_ABC := by ring
        _ ≤ (4 * K) ^ 2 * c0 * Λ₀ ^ 16 * E_ABC := by gcongr
    have ht2 : ‖-(Complex.I * (e : ℂ) / z * u 4)‖ ^ 2 ≤ c4 * Λ₀ ^ 16 * E_ABC := by
      rw [norm_neg, norm_mul, mul_pow]
      have hc : ‖Complex.I * (e : ℂ) / z‖ ^ 2 ≤ Λ₀ ^ 2 := by
        simp only [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg he0]
        exact pow_le_pow_left₀ (by positivity) hez 2
      have h12 := mul_le_mul hc hu4 (sq_nonneg _) (by positivity)
      calc _ ≤ Λ₀ ^ 2 * (c4 * Λ₀ ^ 10 * E_ABC) := h12
        _ = c4 * Λ₀ ^ 12 * E_ABC := by ring
        _ ≤ c4 * Λ₀ ^ 16 * E_ABC := by gcongr
    have hB16 : ‖B‖ ^ 2 ≤ Λ₀ ^ 16 * E_ABC :=
      hB_le.trans (by nlinarith only [hΛ0_16, hE_nn])
    dsimp only [c5]; linarith only [h1, ht1, ht2, hB16]
  have hu0' : ‖u 0‖ ^ 2 ≤ c0 * Λ₀ ^ 16 * E_ABC := hu0.trans (by gcongr)
  have hu3' : ‖u 3‖ ^ 2 ≤ c3 * Λ₀ ^ 16 * E_ABC := hu3.trans (by gcongr)
  have hu4' : ‖u 4‖ ^ 2 ≤ c4 * Λ₀ ^ 16 * E_ABC := hu4.trans (by gcongr)
  have hsum : regAConst K = c0 + c1 + c2 + c3 + c4 + c5 := rfl
  unfold normSq6
  rw [hsum]
  linarith only [hu0', hu1, hu2, hu3', hu4', hu5]

/-- **Regime A with explicit polynomial-in-`1/F` constant**:
for `0 < κ_min ≤ κ_max` and `LB ≥ 2`, there exists `cA₀ > 0` depending ONLY on `(κ_min, κ_max, LB)`
such that for EVERY `F ≥ 1` and every `0 ≤ e ≤ (LB * F) * ‖z‖`,
`(cA₀ / F ^ 24) / √(‖z‖² + e²) * normSq6 u ≤ scatNormalQuad + gaugePenalty`. -/
theorem regimeA_poly_coercive {κ_min κ_max LB : ℝ}
    (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hLB : 2 ≤ LB) :
    ∃ cA₀ > 0, ∀ {F : ℝ}, 1 ≤ F → ∀ (a₁ a₂ b ξ e : ℝ),
      (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      0 ≤ e → e ≤ (LB * F) * ‖zParam F ξ‖ →
      ∀ u : Fin 6 → ℂ,
        (cA₀ / F ^ 24) / Real.sqrt (‖zParam F ξ‖ ^ 2 + e ^ 2) * normSq6 u ≤
          scatNormalQuad F a₁ a₂ b ξ e 0 u + gaugePenalty F a₁ a₂ b ξ e 0 u := by
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκmin hκle
  set CA : ℝ := regAConst κ_max
  have hCA : 0 < CA := regAConst_pos hκmax
  set wA0 : ℝ := Real.exp (-(1 / (2 * κ_min))) / (14 * LB ^ 5)
  set wG0 : ℝ := 1 / (2 * LB ^ 2)
  have hwA0 : 0 < wA0 := by positivity
  have hwG0 : 0 < wG0 := by positivity
  refine ⟨min wA0 wG0 / (CA * LB ^ 16), by positivity,
    fun {F} hF a₁ a₂ b ξ e hbend he0 heΛ u => ?_⟩
  have hF0 : 0 < F := by linarith
  have hzb : F ≤ ‖zParam F ξ‖ := le_norm_zParam hF0 ξ
  have hzp : 0 < ‖zParam F ξ‖ := norm_zParam_pos hF0 ξ
  set Λ₀ : ℝ := LB * F
  have hΛ2 : 2 ≤ Λ₀ := by dsimp only [Λ₀]; nlinarith
  have hΛ1 : 1 ≤ Λ₀ := by linarith
  obtain ⟨ha1, ha2, hb⟩ :=
    bend_coeff_bounds (fun θ => ⟨lt_of_lt_of_le hκmin (hbend θ).1, (hbend θ).2⟩)
  have ha1K : |a₁| / ‖zParam F ξ‖ ≤ κ_max :=
    ((div_le_div_of_nonneg_right ha1 hzp.le).trans
      (div_le_div_of_nonneg_left hκmax.le hF0 hzb)).trans (div_le_self hκmax.le hF)
  have ha2K : |a₂| / ‖zParam F ξ‖ ≤ κ_max :=
    ((div_le_div_of_nonneg_right ha2 hzp.le).trans
      (div_le_div_of_nonneg_left hκmax.le hF0 hzb)).trans (div_le_self hκmax.le hF)
  have hbK : |b| / ‖zParam F ξ‖ ≤ κ_max :=
    ((div_le_div_of_nonneg_right hb hzp.le).trans
      (div_le_div_of_nonneg_left hκmax.le hF0 hzb)).trans (div_le_self hκmax.le hF)
  have hnorm_le := regimeA_normSq6_poly_le hF0 hκmax hΛ1 ha1K ha2K hbK he0 heΛ u
  set z := zParam F ξ
  set A := coeffA F a₁ ξ e u
  set B := coeffB F b ξ e u
  set C := coeffC F a₂ ξ u
  set g := divScatCurved F a₁ a₂ b ξ e 0 u
  set R : ℝ := Real.sqrt (‖z‖ ^ 2 + e ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hz_le_R : ‖z‖ ≤ R := by
    rw [Real.le_sqrt hzp.le (by positivity)]; nlinarith only [sq_nonneg e]
  set δA : ℝ := 1 / (Λ₀ * Real.sqrt F)
  have hδAp : 0 < δA := by positivity
  have hδAhalf : δA ≤ 1 / 2 := by
    dsimp only [δA]
    rw [div_le_div_iff₀ (by positivity) two_pos]
    have h1 : 1 ≤ Real.sqrt F := Real.one_le_sqrt.2 hF
    nlinarith
  set α : ℝ := Real.arctan δA
  have hαp : 0 < α := Real.arctan_pos.2 hδAp
  have hα_le : α ≤ Real.pi / 4 := by
    have h1 : δA ≤ 1 := by linarith
    calc α ≤ Real.arctan 1 := Real.arctan_mono h1
      _ = Real.pi / 4 := Real.arctan_one
  have hδA5 : 1 / (LB ^ 5 * F ^ 8) ≤ δA ^ 5 := by
    have hF_sq : Real.sqrt F ≤ F := Real.sqrt_le_iff.2 ⟨hF0.le, by nlinarith⟩
    have hsq : (Real.sqrt F) ^ 5 ≤ F ^ 3 := by
      have hs2 : Real.sqrt F ^ 2 = F := Real.sq_sqrt hF0.le
      have h5' : Real.sqrt F ^ 5 = F ^ 2 * Real.sqrt F := by
        calc Real.sqrt F ^ 5 = (Real.sqrt F ^ 2) ^ 2 * Real.sqrt F := by ring
          _ = F ^ 2 * Real.sqrt F := by rw [hs2]
      rw [h5']; nlinarith [sq_nonneg F]
    have hpow : (Λ₀ * Real.sqrt F) ^ 5 ≤ LB ^ 5 * F ^ 8 := by
      dsimp only [Λ₀]; rw [mul_pow, mul_pow]
      calc LB ^ 5 * F ^ 5 * Real.sqrt F ^ 5 ≤ LB ^ 5 * F ^ 5 * F ^ 3 := by gcongr
        _ = LB ^ 5 * F ^ 8 := by ring
    dsimp only [δA]; rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) hpow
  have hquad_low : (wA0 / F ^ 8) / R * (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2) ≤
      scatNormalQuad F a₁ a₂ b ξ e 0 u := by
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
        (mul_pos (mul_pos two_pos (lt_of_lt_of_le hκmin (hbend θ).1)) (sq_pos_of_pos hzp)).ne'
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
    have hExp : ∀ θ ∈ Set.Icc (Real.pi / 2 - α) (Real.pi / 2 + α),
        Real.exp (-(1 / (2 * κ_min))) ≤
          Real.exp (-(F * (e * Real.cos θ + 0 * Real.sin θ) ^ 2) /
            (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖z‖ ^ 2)) := by
      intro θ hθ
      apply Real.exp_le_exp.2
      rw [zero_mul, add_zero, neg_div, neg_le_neg_iff]
      have hκθ := (hbend θ).1
      have hcos_le : |Real.cos θ| ≤ δA := by
        have hsin_eq : Real.cos θ = -Real.sin (θ - Real.pi / 2) := by
          rw [Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
        have habs : |θ - Real.pi / 2| ≤ α := abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        have h1 : |Real.sin (θ - Real.pi / 2)| ≤ |θ - Real.pi / 2| := Real.abs_sin_le_abs
        have h2 : α ≤ δA := by
          have := Real.arctan_le_self hδAp.le
          exact this
        rw [hsin_eq, abs_neg]
        exact (h1.trans habs).trans h2
      have hnum : F * (e * Real.cos θ) ^ 2 ≤ ‖z‖ ^ 2 := by
        have h1 : |e * Real.cos θ| ≤ ‖z‖ / Real.sqrt F := by
          rw [abs_mul, abs_of_nonneg he0]
          calc e * |Real.cos θ| ≤ (Λ₀ * ‖z‖) * δA :=
                mul_le_mul heΛ hcos_le (abs_nonneg _) (by positivity)
            _ = ‖z‖ / Real.sqrt F := by
                dsimp only [δA]; field_simp [(by linarith : (0 : ℝ) < Λ₀).ne']
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs, div_pow, Real.sq_sqrt hF0.le] at h2
        calc F * (e * Real.cos θ) ^ 2 ≤ F * (‖z‖ ^ 2 / F) :=
              mul_le_mul_of_nonneg_left h2 hF0.le
          _ = ‖z‖ ^ 2 := mul_div_cancel₀ _ hF0.ne'
      calc F * (e * Real.cos θ) ^ 2 /
            (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖z‖ ^ 2)
          ≤ ‖z‖ ^ 2 / (2 * κ_min * ‖z‖ ^ 2) := by gcongr
        _ = 1 / (2 * κ_min) := by field_simp [hzp.ne']
    have hmono : (1 / ‖z‖) * Real.exp (-(1 / (2 * κ_min))) *
        (∫ θ in (Real.pi / 2 - α)..(Real.pi / 2 + α), ‖rayEval F a₁ a₂ b ξ e 0 θ u‖ ^ 2) ≤
        ∫ θ in (Real.pi / 2 - α)..(Real.pi / 2 + α), fθ θ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith)
        ((continuous_const.mul (hrc.norm.pow 2)).intervalIntegrable _ _)
        (hfθ_cont.intervalIntegrable _ _) fun θ hθ => ?_
      dsimp only [fθ]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hExp θ hθ) (by positivity)) (sq_nonneg _)
    have htrig : δA ^ 5 / 14 * (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2) ≤
        ∫ θ in (Real.pi / 2 - α)..(Real.pi / 2 + α), ‖rayEval F a₁ a₂ b ξ e 0 θ u‖ ^ 2 := by
      simp_rw [rayEval_rotated_eq_trig]; exact integral_quad_trig_narrow_ge hδAp hδAhalf A B C
    have h1R : 1 / R ≤ 1 / ‖z‖ := one_div_le_one_div_of_le hzp hz_le_R
    calc (wA0 / F ^ 8) / R * (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2)
        = (1 / R) * Real.exp (-(1 / (2 * κ_min))) *
            ((1 / (LB ^ 5 * F ^ 8)) / 14 * (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2)) := by
          dsimp only [wA0]; ring
      _ ≤ (1 / ‖z‖) * Real.exp (-(1 / (2 * κ_min))) *
            (δA ^ 5 / 14 * (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2)) := by gcongr
      _ ≤ (1 / ‖z‖) * Real.exp (-(1 / (2 * κ_min))) *
            (∫ θ in (Real.pi / 2 - α)..(Real.pi / 2 + α), ‖rayEval F a₁ a₂ b ξ e 0 θ u‖ ^ 2) := by
          gcongr
      _ ≤ ∫ θ in (Real.pi / 2 - α)..(Real.pi / 2 + α), fθ θ := hmono
      _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), fθ θ := hrest
  have hgauge_low : (wG0 / F ^ 8) / R * (normSq3 g / ‖z‖ ^ 2) ≤
      gaugePenalty F a₁ a₂ b ξ e 0 u := by
    unfold gaugePenalty
    have hR2_le : R ^ 2 ≤ 2 * LB ^ 2 * F ^ 8 * ‖z‖ ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      have hsq : e ^ 2 ≤ (Λ₀ * ‖z‖) ^ 2 := pow_le_pow_left₀ he0 heΛ 2
      have hF2 : F ^ 2 ≤ F ^ 8 := pow_le_pow_right₀ hF (by norm_num)
      have h1 : 1 ≤ LB ^ 2 * F ^ 8 := by nlinarith [pow_le_pow_right₀ hF (by norm_num : 2 ≤ 8)]
      have h2 : Λ₀ ^ 2 ≤ LB ^ 2 * F ^ 8 := by dsimp only [Λ₀]; rw [mul_pow]; gcongr
      nlinarith only [hsq, h1, h2, sq_nonneg ‖z‖]
    have h1 : (wG0 / F ^ 8) / R * (normSq3 g / ‖z‖ ^ 2) =
        normSq3 g / (R * (2 * LB ^ 2 * F ^ 8 * ‖z‖ ^ 2)) := by
      dsimp only [wG0]; field_simp [hR_pos.ne', hzp.ne', hF0.ne', (by linarith : (0 : ℝ) < LB).ne']
    have h2 : (1 / Real.sqrt (‖z‖ ^ 2 + e ^ 2 + 0 ^ 2) ^ 3) * normSq3 g =
        normSq3 g / (R * R ^ 2) := by
      have : Real.sqrt (‖z‖ ^ 2 + e ^ 2 + 0 ^ 2) = R := by simp [R]
      rw [this]; field_simp [hR_pos.ne']
    rw [h1, h2]
    exact div_le_div_of_nonneg_left (normSq3_nonneg g) (by positivity)
      (mul_le_mul_of_nonneg_left hR2_le hR_pos.le)
  have hg_nn : 0 ≤ normSq3 g / ‖z‖ ^ 2 := div_nonneg (normSq3_nonneg g) (sq_nonneg _)
  have hnorm_le' : normSq6 u ≤ CA * LB ^ 16 * F ^ 16 *
      (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2 + normSq3 g / ‖z‖ ^ 2) := by
    have : CA * Λ₀ ^ 16 = CA * LB ^ 16 * F ^ 16 := by dsimp only [Λ₀]; rw [mul_pow]; ring
    simpa only [CA, this] using hnorm_le
  calc (min wA0 wG0 / (CA * LB ^ 16) / F ^ 24) / R * normSq6 u
      ≤ (min wA0 wG0 / F ^ 8) / R * (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2 + normSq3 g / ‖z‖ ^ 2) := by
        have h := mul_le_mul_of_nonneg_left hnorm_le'
          (by positivity : 0 ≤ (min wA0 wG0 / (CA * LB ^ 16) / F ^ 24) / R)
        refine h.trans_eq ?_
        field_simp [hCA.ne', hR_pos.ne', hF0.ne', (by linarith : (0 : ℝ) < LB).ne']
    _ = (min wA0 wG0 / F ^ 8) / R * (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2) +
          (min wA0 wG0 / F ^ 8) / R * (normSq3 g / ‖z‖ ^ 2) := by ring
    _ ≤ (wA0 / F ^ 8) / R * (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2) +
          (wG0 / F ^ 8) / R * (normSq3 g / ‖z‖ ^ 2) := by
        gcongr
        · exact min_le_left _ _
        · exact min_le_right _ _
    _ ≤ scatNormalQuad F a₁ a₂ b ξ e 0 u + gaugePenalty F a₁ a₂ b ξ e 0 u :=
        add_le_add hquad_low hgauge_low

/-! ## Section 5: Master Polynomial-in-`1/F` Ellipticity Theorem on All of `ℝ³` -/

/-- **Master Polynomial-in-`1/F` Ellipticity Theorem (`P3-A`)**:
for any uniform convexity bounds `0 < κ_min ≤ κ_max`, there exists `c₀ > 0` depending **only** on
`(κ_min, κ_max)` (completely independent of `F`!) such that for EVERY `F ≥ 1`, every positive-
definite anisotropic parabolic bend `(a₁, a₂, b)`, every `(ξ, e₁, e₂) ∈ ℝ³`, and every `u ∈ ℂ⁶`:
`(c₀ / F ^ 24) / √(F² + ξ² + e₁² + e₂²) * normSq6 u ≤ scatNormalQuad + gaugePenalty`. -/
theorem scattering_tensor_symbol_poly_coercive
    {κ_min κ_max : ℝ} (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) :
    ∃ c₀ > 0, ∀ {F : ℝ}, 1 ≤ F → ∀ (a₁ a₂ b ξ e₁ e₂ : ℝ),
      (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      ∀ u : Fin 6 → ℂ,
        (c₀ / F ^ 24) / Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2) * normSq6 u ≤
          scatNormalQuad F a₁ a₂ b ξ e₁ e₂ u + gaugePenalty F a₁ a₂ b ξ e₁ e₂ u := by
  obtain ⟨LB, hLB2, cB₀, hcB₀, hB⟩ := regimeB_poly_coercive hκmin hκle
  obtain ⟨cA₀, hcA₀, hA⟩ := regimeA_poly_coercive hκmin hκle hLB2
  refine ⟨min cA₀ cB₀, lt_min hcA₀ hcB₀, fun {F} hF a₁ a₂ b ξ e₁ e₂ hbend u => ?_⟩
  have hF0 : 0 < F := by linarith
  set e : ℝ := Real.sqrt (e₁ ^ 2 + e₂ ^ 2)
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  have he_sq : e ^ 2 = e₁ ^ 2 + e₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hrot_exists : ∃ φ : ℝ, e₁ = e * Real.cos φ ∧ e₂ = e * Real.sin φ := by
    by_cases he : e = 0
    · refine ⟨0, ?_, ?_⟩
      · have h0 : e₁ ^ 2 + e₂ ^ 2 = 0 := by rw [← he_sq, he]; ring
        have h1 : e₁ = 0 := by nlinarith only [h0, sq_nonneg e₁, sq_nonneg e₂]
        simp [h1, he]
      · have h0 : e₁ ^ 2 + e₂ ^ 2 = 0 := by rw [← he_sq, he]; ring
        have h2 : e₂ = 0 := by nlinarith only [h0, sq_nonneg e₁, sq_nonneg e₂]
        simp [h2, he]
    · set w : ℂ := ⟨e₁ / e, e₂ / e⟩
      have hwn : ‖w‖ = 1 := by
        rw [Complex.norm_eq_sqrt_sq_add_sq]
        have : (e₁ / e) ^ 2 + (e₂ / e) ^ 2 = 1 := by
          rw [div_pow, div_pow, ← add_div, ← he_sq, div_self (pow_ne_zero 2 he)]
        simp [w, this]
      refine ⟨Complex.arg w, ?_, ?_⟩
      · have hc := Complex.cos_arg (show w ≠ 0 by intro h; simp [h] at hwn)
        rw [hwn, div_one] at hc
        change e₁ = e * Real.cos (Complex.arg w)
        rw [hc]; simp [w, mul_div_cancel₀ _ he]
      · have hs := Complex.sin_arg w
        rw [hwn, div_one] at hs
        change e₂ = e * Real.sin (Complex.arg w)
        rw [hs]; simp [w, mul_div_cancel₀ _ he]
  obtain ⟨φ, he1, he2⟩ := hrot_exists
  set a₁' := rotA1 φ a₁ a₂ b
  set a₂' := rotA2 φ a₁ a₂ b
  set b' := rotB φ a₁ a₂ b
  set u' := rotU φ u
  have hbend' : ∀ θ : ℝ, κ_min ≤ bendForm a₁' a₂' b' (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁' a₂' b' (Real.cos θ) (Real.sin θ) ≤ κ_max := fun θ => by
    rw [bendForm_rot]; exact hbend (θ + φ)
  have hR_eq : Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2) =
      Real.sqrt (‖zParam F ξ‖ ^ 2 + e ^ 2) := by
    rw [norm_sq_zParam, he_sq]; ring_nf
  have hQ_eq : scatNormalQuad F a₁' a₂' b' ξ e 0 u' =
      scatNormalQuad F a₁ a₂ b ξ e₁ e₂ u := by
    rw [he1, he2]; exact scatNormalQuad_rot F a₁ a₂ b ξ e φ u
  have hG_eq : gaugePenalty F a₁' a₂' b' ξ e 0 u' =
      gaugePenalty F a₁ a₂ b ξ e₁ e₂ u := by
    unfold gaugePenalty
    have hnorm3 : normSq3 (divScatCurved F a₁' a₂' b' ξ e 0 u') =
        normSq3 (divScatCurved F a₁ a₂ b ξ e₁ e₂ u) := by
      rw [he1, he2]; exact normSq3_divScatCurved_rot F a₁ a₂ b ξ e φ u
    rw [hnorm3, he_sq]; ring_nf
  rw [hR_eq, ← normSq6_rotU φ u, ← hQ_eq, ← hG_eq]
  by_cases hreg : e ≤ (LB * F) * ‖zParam F ξ‖
  · exact (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (min_le_left cA₀ cB₀) (by positivity))
        (Real.sqrt_nonneg _))
      (normSq6_nonneg u')).trans (hA hF a₁' a₂' b' ξ e hbend' he0 hreg u')
  · push Not at hreg
    have hF3_24 : F ^ 3 ≤ F ^ 24 := pow_le_pow_right₀ hF (by norm_num)
    have h1 : min cA₀ cB₀ / F ^ 24 ≤ cB₀ / F ^ 3 :=
      (div_le_div_of_nonneg_right (min_le_right cA₀ cB₀) (by positivity)).trans
        (div_le_div_of_nonneg_left hcB₀.le (by positivity) hF3_24)
    exact (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _))
      (normSq6_nonneg u')).trans (hB hF a₁' a₂' b' ξ e hbend' hreg.le u')

end MathlibExt.Analysis.Scattering.ScatSymbolPolyCoercive3D

