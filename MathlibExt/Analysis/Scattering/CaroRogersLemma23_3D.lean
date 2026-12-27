/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CaroRogersTheorem2_3D

/-!
# Caro–Rogers Lemma 2.3 on `𝓢(ℝ³)` (AH78, rung 5a)

Multiplication by a Schwartz function of `x₂` is bounded on `Y^{1/2}`, uniformly in `1 ≤ M ≤ τ`:
`‖f(x₂) u‖_{Y^{1/2}} ≤ K'(f) ‖u‖_{Y^{1/2}}`, `K'(f) = ∫ |𝓕f(η)| 2(1 + 2π|η|) dη`.

Route: `𝓕(f(x₂)u)(ξ) = ∫ 𝓕f(η) 𝓕u(ξ - η e₂) dη` (`fourier_mulChi`), the shift comparison
`m^{1/2}(a + η e₂) ≤ 2(1 + 2π|η|) m^{1/2}(a)` (from `crSymSq_shift_le`), and the `e₂`-Schur bound
`lintegral_schur_e2`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CaroRogersLemma23_3D

open MeasureTheory Real SchwartzMap FourierTransform
open scoped SchwartzMap
open MathlibExt.Analysis.Scattering.CaroRogersFourierMultiplier3D
open MathlibExt.Analysis.Scattering.CaroRogersMultiplierCommutator3D
open MathlibExt.Analysis.Scattering.CaroRogersPhiCommutator3D
open MathlibExt.Analysis.Scattering.CaroRogersCutoffCommutator3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

variable {M τ : ℝ}

theorem crSym_half_pow_four (hM : 0 < M) (hτ : 0 < τ) (ξ : R3) :
    crSym M τ (1 / 2) ξ ^ 4 = crSymSq M τ (freq ξ) := by
  have : crSym M τ (1 / 2) ξ ^ 4 = crSym M τ 2 ξ := by
    rw [show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl, pow_succ, pow_succ, pow_succ, pow_one,
      ← crSym_add hM hτ, ← crSym_add hM hτ, ← crSym_add hM hτ]; norm_num
  rw [this, crSym_two]

/-- **Shift comparison for `m^{1/2}`** (`1 ≤ M ≤ τ`):
`m^{1/2}(a + η e₂) ≤ 2 (1 + 2π|η|) m^{1/2}(a)`. -/
theorem crSym_half_shift_le (hM : 1 ≤ M) (hMτ : M ≤ τ) (a : R3) (η : ℝ) :
    crSym M τ (1 / 2) (a + η • e2) ≤ 2 * (1 + 2 * π * |η|) * crSym M τ (1 / 2) a := by
  have hM0 : 0 < M := by linarith
  have hτ : 0 < τ := by linarith
  have hB : 0 ≤ 1 + 2 * π * |η| := by positivity
  have h1 := crSymSq_shift_le hM0 hMτ (freq a) (2 * π * η)
  rw [← freq_add_e2] at h1
  have hq := (crSymSq_pos hM0 hτ (freq a)).le
  have hdiv : 1 + |2 * π * η| / M ≤ 1 + 2 * π * |η| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    have : 2 * π * |η| / M ≤ 2 * π * |η| :=
      div_le_self (by positivity) hM
    linarith
  have h2 : (1 + |2 * π * η| / M) ^ 4 ≤ (1 + 2 * π * |η|) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hdiv 4
  have h3 :
      crSymSq M τ (freq (a + η • e2)) ≤ 16 * (1 + 2 * π * |η|) ^ 4 * crSymSq M τ (freq a) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 3)) hq
    nlinarith [pow_nonneg hB 4]
  refine (pow_le_pow_iff_left₀ (crSym_pos hM0 hτ _ _).le
    (mul_nonneg (by positivity) (crSym_pos hM0 hτ _ _).le) (by norm_num : (4 : ℕ) ≠ 0)).mp ?_
  rw [mul_pow, mul_pow, crSym_half_pow_four hM0 hτ, crSym_half_pow_four hM0 hτ]
  norm_num
  linarith

/-- The weight `2(1 + 2π|η|)` of Lemma 2.3. -/
def mulW (η : ℝ) : ℝ := 2 * (1 + 2 * π * |η|)

/-- The Lemma 2.3 constant `K'(f) = ∫ |𝓕f(η)| 2(1 + 2π|η|) dη`. -/
def mulK (f : 𝓢(ℝ, ℂ)) : ℝ := ∫ η, ‖𝓕 f η‖ * mulW η

theorem mulW_nonneg (η : ℝ) : 0 ≤ mulW η := by unfold mulW; positivity

theorem integrable_mulW (ψ : 𝓢(ℝ, ℂ)) : Integrable (fun η ↦ ‖ψ η‖ * mulW η) := by
  have hg : Integrable (fun η : ℝ ↦ 2 * ‖η‖ ^ 0 * ‖ψ η‖ + 4 * π * (‖η‖ ^ 1 * ‖ψ η‖)) :=
    (((ψ.integrable_pow_mul volume 0).const_mul 2).add
      ((ψ.integrable_pow_mul volume 1).const_mul (4 * π))).congr
      (Filter.Eventually.of_forall fun η ↦ by simp only [Pi.add_apply]; ring)
  refine hg.congr (Filter.Eventually.of_forall fun η ↦ ?_)
  simp only [mulW, Real.norm_eq_abs, pow_zero, pow_one]; ring

theorem mulK_nonneg (f : 𝓢(ℝ, ℂ)) : 0 ≤ mulK f :=
  integral_nonneg fun η ↦ mul_nonneg (norm_nonneg _) (mulW_nonneg η)

/-- **Caro–Rogers Lemma 2.3 on `𝓢(ℝ³)`**: for `1 ≤ M ≤ τ` and `f ∈ 𝓢(ℝ)`,
`‖f(x₂) u‖_{Y^{1/2}} ≤ K'(f) ‖u‖_{Y^{1/2}}`. -/
theorem crY_half_mulChi_le (hM : 1 ≤ M) (hMτ : M ≤ τ) (f : 𝓢(ℝ, ℂ)) (u : 𝓢(R3, ℂ)) :
    crY M τ (1 / 2) (mulChi f u) ≤ mulK f * crY M τ (1 / 2) u := by
  have hM0 : 0 < M := by linarith
  have hτ : 0 < τ := by linarith
  set ψ := 𝓕 f with hψ
  set v := mulChi f u with hv
  set G : R3 → ℝ := fun ξ ↦ crSym M τ (1 / 2) ξ * ‖𝓕 u ξ‖ with hG_def
  set kR : ℝ → ℝ := fun η ↦ ‖ψ η‖ * mulW η with hkR
  have hpt : ∀ ξ, ENNReal.ofReal (crSym M τ (1 / 2) ξ * ‖𝓕 v ξ‖) ≤
      ∫⁻ η, ENNReal.ofReal (kR η) * ENNReal.ofReal (G (ξ - η • e2)) := by
    intro ξ
    have e : (crSym M τ (1 / 2) ξ : ℂ) * 𝓕 v ξ =
        ∫ η : ℝ, ψ η * ((crSym M τ (1 / 2) ξ : ℂ) * 𝓕 u (ξ - η • e2)) := by
      rw [hv, fourier_mulChi, ← integral_const_mul]
      congr 1; funext η; ring
    have hnorm : ENNReal.ofReal (crSym M τ (1 / 2) ξ * ‖𝓕 v ξ‖) =
        ‖(crSym M τ (1 / 2) ξ : ℂ) * 𝓕 v ξ‖ₑ := by
      rw [← ofReal_norm, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (crSym_pos hM0 hτ _ ξ).le]
    rw [hnorm, e]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun η ↦ ?_)
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (mulW_nonneg η))]
    apply ENNReal.ofReal_le_ofReal
    have hd := crSym_half_shift_le hM hMτ (ξ - η • e2) η
    rw [sub_add_cancel] at hd
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (crSym_pos hM0 hτ _ ξ).le]
    have hp := norm_nonneg (ψ η)
    have hu := norm_nonneg (𝓕 u (ξ - η • e2))
    calc ‖ψ η‖ * (crSym M τ (1 / 2) ξ * ‖𝓕 u (ξ - η • e2)‖)
        ≤ ‖ψ η‖ * (2 * (1 + 2 * π * |η|) * crSym M τ (1 / 2) (ξ - η • e2) *
          ‖𝓕 u (ξ - η • e2)‖) := by gcongr
      _ = kR η * G (ξ - η • e2) := by simp only [hkR, hG_def, mulW]; ring
  have hk : Measurable fun η ↦ ENNReal.ofReal (kR η) := by
    refine Measurable.ennreal_ofReal (Continuous.measurable ?_)
    simp only [hkR, mulW]; exact ψ.continuous.norm.mul (by fun_prop)
  have hGm : Measurable fun ξ ↦ ENNReal.ofReal (G ξ) := by
    refine Measurable.ennreal_ofReal (Continuous.measurable ?_)
    exact (continuous_crSym hM0 hτ _).mul (𝓕 u).continuous.norm
  have hL : ∫⁻ ξ, ENNReal.ofReal (crSym M τ (1 / 2) ξ * ‖𝓕 v ξ‖) ^ 2 ≤
      (∫⁻ η, ENNReal.ofReal (kR η)) ^ 2 * ∫⁻ ξ, ENNReal.ofReal (G ξ) ^ 2 :=
    (lintegral_mono fun ξ ↦ pow_le_pow_left₀ zero_le (hpt ξ) 2).trans
      (lintegral_schur_e2 hk hGm)
  have cY : ∀ w : 𝓢(R3, ℂ), ∫⁻ ξ, ENNReal.ofReal (crSym M τ (1 / 2) ξ * ‖𝓕 w ξ‖) ^ 2 =
      ENNReal.ofReal (crY M τ (1 / 2) w ^ 2) := fun w ↦ by
    rw [crY_sq_eq_integral hM0 hτ, ofReal_integral_eq_lintegral_ofReal
      (integrable_crSym_fourier hM0 hτ (1 / 2) w)
      (Filter.Eventually.of_forall fun ξ ↦ by
        have := (crSym_pos hM0 hτ (2 * (1 / 2)) ξ).le; simp only [Pi.zero_apply]; positivity)]
    congr 1; funext ξ
    rw [← ENNReal.ofReal_pow (by have := (crSym_pos hM0 hτ (1 / 2) ξ).le; positivity)]
    congr 1
    rw [show (2 : ℝ) * (1 / 2) = 1 / 2 + 1 / 2 by norm_num, crSym_add hM0 hτ]; ring
  have c3 : ∫⁻ η, ENNReal.ofReal (kR η) = ENNReal.ofReal (mulK f) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_mulW ψ)
      (Filter.Eventually.of_forall fun η ↦ by
        simp only [Pi.zero_apply]; have := mulW_nonneg η; positivity)]
    rfl
  rw [cY v, show (fun ξ ↦ ENNReal.ofReal (G ξ) ^ 2) =
      fun ξ ↦ ENNReal.ofReal (crSym M τ (1 / 2) ξ * ‖𝓕 u ξ‖) ^ 2 from rfl, cY u, c3,
    ← ENNReal.ofReal_pow (mulK_nonneg f),
    ← ENNReal.ofReal_mul (by have := mulK_nonneg f; positivity),
    ENNReal.ofReal_le_ofReal_iff (by have := mulK_nonneg f; positivity)] at hL
  have hK : 0 ≤ mulK f * crY M τ (1 / 2) u := mul_nonneg (mulK_nonneg f) (crY_nonneg _ _)
  refine (pow_le_pow_iff_left₀ (crY_nonneg _ _) hK (by norm_num : (2:ℕ) ≠ 0)).mp ?_
  rw [mul_pow]; exact hL

end MathlibExt.Analysis.Scattering.CaroRogersLemma23_3D
