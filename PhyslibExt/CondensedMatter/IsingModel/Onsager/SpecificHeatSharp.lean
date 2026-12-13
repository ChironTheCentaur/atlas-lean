/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.PhaseTransitionCapstone
public import PhyslibExt.CondensedMatter.IsingModel.Onsager.LogAsymptotic

/-!

# The sharp logarithmic divergence of Onsager's specific heat (`α = 0`, `β → β_c⁺`)

For `β_c < β ≤ β_c + 1/560`,

`|p''(β) - (8/π) log (1 / (β - β_c))| ≤ ons_sharpC`,

where `p = ons_pressure` is Onsager's pressure and `ons_sharpC` is an explicit constant. So the
specific heat `C_v = β² p''` diverges like `(8/π) β_c² log (1 / (β - β_c)) + O(1)`, with the sharp
coefficient and a two-sided bounded remainder.

## i. Overview

`PhaseTransitionCapstone` gives `p'' = (1/8π²) (Φ''(s) (2 cosh 2β)² + Φ'(s) 4 s)` with
`s = sinh 2β > 1`, and a non-sharp one-sided lower bound `p'' ≥ c log (1/(β - β_c)) - C`.

Here the inner momentum integrals of `Φ'` and `Φ''` are replaced by their closed forms
(`ons_integral_innerF1`, `ons_integral_innerF2` in `CosineKernel`), so that `Φ''(1 + ε)` and
`Φ'(1 + ε)` are the single integrals controlled in `LogAsymptotic`:
`Φ''(1 + ε) = 8π log (1/ε) + O(1)` and `Φ'(1 + ε) = O(1)`. With
`(2 cosh 2β)² = 4 (1 + s²) = 8 + O(ε)`, `ε log (1/ε) ≤ 1` and `2 (β - β_c) ≤ ε ≤ 7 (β - β_c)`, this
gives `p'' = (8/π) log (1/(β - β_c)) + O(1)`.

## ii. Key results

- `onsPhi2_eq_integral_innerF2` : `Φ''(s) = ∫_{-π}^{π} ons_innerF2 s k dk` for `s > 1`
- `onsPhi1_eq_integral_innerF1` : `Φ'(s) = ∫_{-π}^{π} ons_innerF1 s k dk` for `s > 1`
- `onsager_specific_heat_sharp_bound` : the explicit two-sided bound above
- `onsager_specific_heat_sharp` : existential form
- `onsager_second_deriv_div_log_tendsto` : `p''(β) / log (1/(β - β_c)) → 8/π` as `β → β_c⁺`

## iii. Table of contents

- A. The double integrals as single integrals
- B. `sinh 2β - 1` against `β - β_c`
- C. The sharp asymptotic

## iv. References

- L. Onsager, *Crystal statistics. I. A two-dimensional model with an order-disorder
  transition*, Phys. Rev. 65 (1944), 117–149

-/

@[expose] public section

namespace StatMech.Onsager

open Filter Topology Real

/-! ## A. The double integrals as single integrals -/

section SingleIntegrals

/-- `Φ''(s)` as a single integral of the closed-form inner integral, for `s > 1`. -/
theorem onsPhi2_eq_integral_innerF2 {s : ℝ} (hs : 1 < s) :
    onsPhi2 s = ∫ k in (-π)..π, ons_innerF2 s k := by
  unfold onsPhi2
  refine intervalIntegral.integral_congr fun k₁ _ => ?_
  simp only [onsF2, onsDen, onsU]
  exact ons_integral_innerF2 hs k₁

/-- `Φ'(s)` as a single integral of the closed-form inner integral, for `s > 1`. -/
theorem onsPhi1_eq_integral_innerF1 {s : ℝ} (hs : 1 < s) :
    onsPhi1 s = ∫ k in (-π)..π, ons_innerF1 s k := by
  unfold onsPhi1
  refine intervalIntegral.integral_congr fun k₁ _ => ?_
  simp only [onsF1, onsDen, onsU]
  exact ons_integral_innerF1 (by linarith) hs.ne' k₁

end SingleIntegrals

/-! ## B. `sinh 2β - 1` against `β - β_c` -/

section SinhComparison

lemma ons_sinh_two_eq {β : ℝ} :
    Real.sinh (2 * β) =
      Real.cosh (2 * (β - ons_betaC)) +
        Real.cosh (2 * ons_betaC) * Real.sinh (2 * (β - ons_betaC)) := by
  rw [show 2 * β = 2 * ons_betaC + 2 * (β - ons_betaC) by ring, Real.sinh_add, ons_betaC_sinh,
    one_mul]

/-- Lower comparison: `2 (β - β_c) ≤ sinh 2β - 1` for `β ≥ β_c`. -/
lemma ons_two_mul_sub_le_sinh_sub_one {β : ℝ} (hβ : ons_betaC ≤ β) :
    2 * (β - ons_betaC) ≤ Real.sinh (2 * β) - 1 := by
  have hx : 0 ≤ 2 * (β - ons_betaC) := by linarith
  have h1 := Real.one_le_cosh (2 * (β - ons_betaC))
  have h2 := Real.one_le_cosh (2 * ons_betaC)
  have h3 : 2 * (β - ons_betaC) ≤ Real.sinh (2 * (β - ons_betaC)) :=
    Real.self_le_sinh_iff.mpr hx
  have h4 : 0 ≤ Real.sinh (2 * (β - ons_betaC)) := by linarith
  rw [ons_sinh_two_eq]
  nlinarith

/-- Upper comparison: `sinh 2β - 1 ≤ 7 (β - β_c)` for `β_c < β ≤ β_c + 1/560`. -/
lemma ons_sinh_sub_one_le_seven {β : ℝ} (hβ1 : ons_betaC < β)
    (hβ2 : β ≤ ons_betaC + 1 / 560) :
    Real.sinh (2 * β) - 1 ≤ 7 * (β - ons_betaC) := by
  set x : ℝ := 2 * (β - ons_betaC) with hxdef
  have hx0 : 0 < x := by linarith
  have hx_small : x ≤ 1 / 2 := by linarith
  have hexp_neg : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hexp_pos : Real.exp x ≤ 1 + 2 * x := by
    have h1mx : 0 < 1 - x := by linarith
    have hinv : 1 - x ≤ (Real.exp x)⁻¹ := by rw [← Real.exp_neg]; exact hexp_neg
    have h1 : Real.exp x ≤ (1 - x)⁻¹ := by
      rw [le_inv_comm₀ (Real.exp_pos x) h1mx]; exact hinv
    have h2 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
      rw [inv_le_comm₀ h1mx (by positivity), inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith
    exact h1.trans h2
  have hexp_neg_le1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hcosh_x : Real.cosh x ≤ 1 + x := by rw [Real.cosh_eq]; linarith
  have hsinh_x : Real.sinh x ≤ (3 / 2) * x := by rw [Real.sinh_eq]; linarith
  have hcosh_bc : Real.cosh (2 * ons_betaC) ≤ 3 / 2 := by
    have hsq := Real.cosh_sq_sub_sinh_sq (2 * ons_betaC)
    rw [ons_betaC_sinh] at hsq
    have hnn := (Real.cosh_pos (2 * ons_betaC)).le
    nlinarith
  have hsinh_nn : 0 ≤ Real.sinh x := Real.sinh_nonneg_iff.mpr hx0.le
  rw [ons_sinh_two_eq, ← hxdef]
  nlinarith

/-- `|log (1/ε) - log (1/h)| ≤ log 7` when `2h ≤ ε ≤ 7h`. -/
lemma ons_abs_log_inv_sub_le {ε h : ℝ} (hh : 0 < h) (hlo : 2 * h ≤ ε) (hhi : ε ≤ 7 * h) :
    |Real.log (1 / ε) - Real.log (1 / h)| ≤ Real.log 7 := by
  have hε : 0 < ε := by linarith
  have heq : Real.log (1 / ε) - Real.log (1 / h) = Real.log (h / ε) := by
    rw [Real.log_div hh.ne' hε.ne', one_div, one_div, Real.log_inv, Real.log_inv]
    ring
  rw [heq, abs_le]
  constructor
  · have h1 : 1 / 7 ≤ h / ε := by rw [div_le_div_iff₀ (by norm_num) hε]; linarith
    have h2 := Real.log_le_log (by norm_num) h1
    rw [one_div, Real.log_inv] at h2
    linarith
  · have h1 : h / ε ≤ 1 := by rw [div_le_one hε]; linarith
    have h2 := Real.log_nonpos (by positivity) h1
    have h7 : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
    linarith

end SinhComparison

/-! ## C. The sharp asymptotic -/

section Sharp

/-- The explicit remainder bound for `Φ''(1 + ε) - 8π log (1/ε)` from `LogAsymptotic`. -/
noncomputable def ons_phi2C : ℝ :=
  4 * π ^ 2 + 4 * π * (8 * π + 2) + 28 * π * (8 * π + 4) + 1152 * π

/-- The explicit bound for `|Φ'(1 + ε)|` from `LogAsymptotic`. -/
noncomputable def ons_phi1C : ℝ := 8 * π ^ 2 + 6 * π * (8 * π + 4)

/-- The explicit constant of the sharp specific-heat asymptotic. -/
noncomputable def ons_sharpC : ℝ :=
  (96 * π + 20 * ons_phi2C + 8 * ons_phi1C) / (8 * π ^ 2) + 8 / π * Real.log 7

lemma ons_abs_integral_innerF1_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    |∫ k in (-π)..π, ons_innerF1 (1 + ε) k| ≤ ons_phi1C := by
  have h := ons_integral_innerF1_bound hε0 hε1
  have h2 := abs_sub_abs_le_abs_sub (∫ k in (-π)..π, ons_innerF1 (1 + ε) k) (4 * π ^ 2)
  rw [abs_of_pos (by positivity : (0 : ℝ) < 4 * π ^ 2)] at h2
  unfold ons_phi1C
  linarith

/-- The algebraic core: if `|P2 - 8π L| ≤ C2`, `|P1| ≤ C1`, `ε L ≤ 1`, `0 < ε ≤ 1`, `L ≥ 0`, then
`|(1/8π²)(P2 · 4(1 + (1 + ε)²) + P1 · 4(1 + ε)) - (8/π) L| ≤ (96π + 20 C2 + 8 C1)/(8π²)`. -/
lemma ons_sharp_core {ε L P1 P2 C1 C2 : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hL0 : 0 ≤ L)
    (hεL : ε * L ≤ 1) (h2 : |P2 - 8 * π * L| ≤ C2) (h1 : |P1| ≤ C1) :
    |(1 / (8 * π ^ 2)) * (P2 * (4 * (1 + (1 + ε) ^ 2)) + P1 * (4 * (1 + ε))) - 8 / π * L| ≤
      (96 * π + 20 * C2 + 8 * C1) / (8 * π ^ 2) := by
  have hpi := pi_pos
  set R := P2 - 8 * π * L with hR
  have hsplit :
      (1 / (8 * π ^ 2)) * (P2 * (4 * (1 + (1 + ε) ^ 2)) + P1 * (4 * (1 + ε))) - 8 / π * L =
        (1 / (8 * π ^ 2)) *
          ((8 * ε + 4 * ε ^ 2) * (8 * π) * L + (8 + 8 * ε + 4 * ε ^ 2) * R +
            4 * (1 + ε) * P1) := by
    rw [hR]
    field_simp
    ring
  rw [hsplit, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (8 * π ^ 2)), one_div,
    inv_mul_eq_div]
  gcongr
  have hC2 : 0 ≤ C2 := (abs_nonneg _).trans h2
  have hC1 : 0 ≤ C1 := (abs_nonneg _).trans h1
  have ha : |(8 * ε + 4 * ε ^ 2) * (8 * π) * L| ≤ 96 * π := by
    rw [abs_of_nonneg (by positivity)]
    have h0 := mul_nonneg (mul_nonneg hε0.le hL0) (sub_nonneg.2 hε1)
    have : (8 * ε + 4 * ε ^ 2) * L ≤ 12 * (ε * L) := by nlinarith
    nlinarith
  have hb : |(8 + 8 * ε + 4 * ε ^ 2) * R| ≤ 20 * C2 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have : 8 + 8 * ε + 4 * ε ^ 2 ≤ 20 := by nlinarith
    calc (8 + 8 * ε + 4 * ε ^ 2) * |R| ≤ 20 * |R| := by gcongr
      _ ≤ 20 * C2 := by gcongr
  have hc : |4 * (1 + ε) * P1| ≤ 8 * C1 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc 4 * (1 + ε) * |P1| ≤ 8 * |P1| := by gcongr; linarith
      _ ≤ 8 * C1 := by gcongr
  calc |(8 * ε + 4 * ε ^ 2) * (8 * π) * L + (8 + 8 * ε + 4 * ε ^ 2) * R + 4 * (1 + ε) * P1|
      ≤ |(8 * ε + 4 * ε ^ 2) * (8 * π) * L| + |(8 + 8 * ε + 4 * ε ^ 2) * R| +
          |4 * (1 + ε) * P1| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ 96 * π + 20 * C2 + 8 * C1 := by linarith

/-- `p''` against `(8/π) log (1/ε)` with `ε = sinh 2β - 1`, for `β_c < β ≤ β_c + 1/560`. -/
lemma ons_second_deriv_sub_log_eps_le {β : ℝ} (hβ1 : ons_betaC < β)
    (hβ2 : β ≤ ons_betaC + 1 / 560) :
    |deriv (deriv ons_pressure) β - 8 / π * Real.log (1 / (Real.sinh (2 * β) - 1))| ≤
      (96 * π + 20 * ons_phi2C + 8 * ons_phi1C) / (8 * π ^ 2) := by
  set ε := Real.sinh (2 * β) - 1 with hεdef
  have hε0 : 0 < ε := by
    have := ons_two_mul_sub_le_sinh_sub_one hβ1.le
    linarith
  have hε1 : ε ≤ 1 := by
    have := ons_sinh_sub_one_le_seven hβ1 hβ2
    linarith
  have hs : Real.sinh (2 * β) = 1 + ε := by rw [hεdef]; ring
  have hs1 : 1 < 1 + ε := by linarith
  have hcosh : (2 * Real.cosh (2 * β)) ^ 2 = 4 * (1 + (1 + ε) ^ 2) := by
    have hsq := Real.cosh_sq_sub_sinh_sq (2 * β)
    rw [hs] at hsq
    nlinarith
  obtain ⟨hL0, hεL⟩ := ons_log_inv_bounds hε0 hε1
  have h2 := ons_integral_innerF2_log_bound hε0 hε1
  rw [← onsPhi2_eq_integral_innerF2 hs1] at h2
  have h1 := ons_abs_integral_innerF1_le hε0 hε1
  rw [← onsPhi1_eq_integral_innerF1 hs1] at h1
  rw [deriv_deriv_ons_pressure_eq hβ1, hcosh, hs]
  exact ons_sharp_core hε0 hε1 hL0 hεL h2 h1

/-- **Sharp logarithmic divergence of the 2D Ising specific heat (`α = 0`), `β → β_c⁺`.**
For `β_c < β ≤ β_c + 1/560`, `|p''(β) - (8/π) log (1/(β - β_c))| ≤ ons_sharpC`. -/
theorem onsager_specific_heat_sharp_bound {β : ℝ} (hβ1 : ons_betaC < β)
    (hβ2 : β ≤ ons_betaC + 1 / 560) :
    |deriv (deriv ons_pressure) β - 8 / π * Real.log (1 / (β - ons_betaC))| ≤ ons_sharpC := by
  have hmain := ons_second_deriv_sub_log_eps_le hβ1 hβ2
  have hh : 0 < β - ons_betaC := by linarith
  have hlog := ons_abs_log_inv_sub_le hh (ons_two_mul_sub_le_sinh_sub_one hβ1.le)
    (ons_sinh_sub_one_le_seven hβ1 hβ2)
  have hpi := pi_pos
  have hlog' :
      |8 / π * Real.log (1 / (Real.sinh (2 * β) - 1)) -
          8 / π * Real.log (1 / (β - ons_betaC))| ≤ 8 / π * Real.log 7 := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    gcongr
  unfold ons_sharpC
  calc |deriv (deriv ons_pressure) β - 8 / π * Real.log (1 / (β - ons_betaC))|
      ≤ |deriv (deriv ons_pressure) β - 8 / π * Real.log (1 / (Real.sinh (2 * β) - 1))| +
          |8 / π * Real.log (1 / (Real.sinh (2 * β) - 1)) -
            8 / π * Real.log (1 / (β - ons_betaC))| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add hmain hlog'

/-- **Sharp logarithmic divergence (`α = 0`), existential form:** there is `C` with
`|p''(β) - (8/π) log (1/(β - β_c))| ≤ C` on `(β_c, β_c + 1/560]`. -/
theorem onsager_specific_heat_sharp :
    ∃ C : ℝ, ∀ β : ℝ, ons_betaC < β → β ≤ ons_betaC + 1 / 560 →
      |deriv (deriv ons_pressure) β - 8 / π * Real.log (1 / (β - ons_betaC))| ≤ C :=
  ⟨ons_sharpC, fun _ h1 h2 => onsager_specific_heat_sharp_bound h1 h2⟩

/-- **The sharp coefficient:** `p''(β) / log (1/(β - β_c)) → 8/π` as `β → β_c⁺`. -/
theorem onsager_second_deriv_div_log_tendsto :
    Tendsto (fun β : ℝ => deriv (deriv ons_pressure) β / Real.log (1 / (β - ons_betaC)))
      (𝓝[>] ons_betaC) (𝓝 (8 / π)) := by
  have hsub : Tendsto (fun β : ℝ => β - ons_betaC) (𝓝[>] ons_betaC) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc1 : ContinuousAt (fun β : ℝ => β - ons_betaC) ons_betaC := by fun_prop
      simpa using hc1.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with β hβ
      exact sub_pos.mpr hβ
  have hinv : Tendsto (fun β : ℝ => 1 / (β - ons_betaC)) (𝓝[>] ons_betaC) atTop := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hsub
  have hlog : Tendsto (fun β : ℝ => Real.log (1 / (β - ons_betaC))) (𝓝[>] ons_betaC) atTop :=
    Real.tendsto_log_atTop.comp hinv
  have hrem : Tendsto (fun β : ℝ => ons_sharpC / Real.log (1 / (β - ons_betaC)))
      (𝓝[>] ons_betaC) (𝓝 0) :=
    hlog.const_div_atTop _
  have hmem : Set.Ioc ons_betaC (ons_betaC + 1 / 560) ∈ 𝓝[>] ons_betaC :=
    Ioc_mem_nhdsGT (by linarith)
  have hpos : ∀ᶠ β in 𝓝[>] ons_betaC, 0 < Real.log (1 / (β - ons_betaC)) :=
    hlog.eventually_gt_atTop 0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hrem
  filter_upwards [hmem, hpos] with β hβ hL
  have hb := onsager_specific_heat_sharp_bound hβ.1 hβ.2
  rw [Real.norm_eq_abs, show deriv (deriv ons_pressure) β / Real.log (1 / (β - ons_betaC)) -
      8 / π = (deriv (deriv ons_pressure) β - 8 / π * Real.log (1 / (β - ons_betaC))) /
        Real.log (1 / (β - ons_betaC)) by field_simp, abs_div, abs_of_pos hL]
  gcongr

end Sharp

end StatMech.Onsager
