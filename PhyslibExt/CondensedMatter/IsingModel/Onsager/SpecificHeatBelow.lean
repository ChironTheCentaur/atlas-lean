/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.SpecificHeatSharp

/-!

# The sharp logarithmic divergence of Onsager's specific heat below `β_c`

For `β_c - 1/560 ≤ β < β_c`,

`|p''(β) - (8/π) log (1 / (β_c - β))| ≤ ons_sharpCBelow`,

and, combined with `SpecificHeatSharp`, for `0 < |β - β_c| ≤ 1/560`,

`|p''(β) - (8/π) log (1 / |β - β_c|)| ≤ ons_sharpC + ons_sharpCBelow`,

so `C_v = β² p''` is `(8/π) β_c² log (1 / |β - β_c|) + O(1)` on both sides of the critical point.

## i. Overview

The capstone's derivative machinery for `Φ(s) = ∫∫ log ((s - 1)² + s u)` is for `s > 1` only. The
low-temperature side `0 < s < 1` is reached by Kramers–Wannier duality at the level of the
integrand: `(1/s - 1)² + u/s = ((s - 1)² + s u) / s²`, hence

`Φ(s) = Φ(1/s) + 8π² log s` for `0 < s`, `s ≠ 1`,

and so `p(β) = log 2 + log (sinh 2β) + (1/8π²) Φ(1 / sinh 2β)` for `0 < β < β_c`, with
`1 / sinh 2β > 1`. Differentiating twice with the existing `hasDerivAt_onsPhi`,
`hasDerivAt_onsPhi1` and writing `x = 1 / sinh 2β = 1 + ε`,

`p'' = -4x² + (1/8π²) (Φ''(x) · 4(x⁴ + x²) + Φ'(x) · (8x³ + 4x))`,

and `4(x⁴ + x²) = 8 + O(ε)`, so `LogAsymptotic` gives `p'' = (8/π) log (1/ε) + O(1)`. Finally
`β_c - β ≤ ε ≤ 9 (β_c - β)`.

## ii. Key results

- `onsPhi_eq_dual` : `Φ(s) = Φ(1/s) + 8π² log s` for `0 < s`, `s ≠ 1`
- `ons_pressure_eq_dual` : `p(β) = log 2 + log (sinh 2β) + (1/8π²) Φ(1 / sinh 2β)`, `0 < β < β_c`
- `deriv_deriv_ons_pressure_eq_below` : the exact formula for `p''` on `(0, β_c)`
- `onsager_specific_heat_sharp_bound_below` : the explicit bound below `β_c`
- `onsager_specific_heat_sharp_two_sided` : the two-sided bound in `|β - β_c|`
- `onsager_second_deriv_div_log_tendsto_punctured` : `p''(β) / log (1/|β - β_c|) → 8/π` as
  `β → β_c`, `β ≠ β_c`

## iii. Table of contents

- A. Kramers–Wannier duality of `Φ`
- B. The second derivative below `β_c`
- C. `1 - sinh 2β` against `β_c - β`
- D. The sharp asymptotic below `β_c` and on both sides

## iv. References

- L. Onsager, *Crystal statistics. I. A two-dimensional model with an order-disorder
  transition*, Phys. Rev. 65 (1944), 117–149
- H. A. Kramers, G. H. Wannier, *Statistics of the two-dimensional ferromagnet. Part I*,
  Phys. Rev. 60 (1941), 252–262

-/

@[expose] public section

namespace StatMech.Onsager

open Filter Topology Real

/-! ## A. Kramers–Wannier duality of `Φ` -/

section Duality

lemma ons_den_pos_of_ne {s u : ℝ} (hs0 : 0 < s) (hs1 : s ≠ 1) (hu : 0 ≤ u) :
    0 < onsDen s u := by
  unfold onsDen
  have hsq : 0 < (s - 1) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hs1)))
  nlinarith

lemma ons_onsU_nonneg (k1 k2 : ℝ) : 0 ≤ onsU k1 k2 := by
  unfold onsU
  linarith [Real.cos_le_one k1, Real.cos_le_one k2]

lemma ons_log_onsDen_inv {s u : ℝ} (hs0 : 0 < s) (hs1 : s ≠ 1) (hu : 0 ≤ u) :
    Real.log (onsDen s⁻¹ u) = Real.log (onsDen s u) - 2 * Real.log s := by
  have hD := ons_den_pos_of_ne hs0 hs1 hu
  have heq : onsDen s⁻¹ u = onsDen s u / s ^ 2 := by
    unfold onsDen
    field_simp
    ring
  rw [heq, Real.log_div hD.ne' (by positivity), Real.log_pow]
  push_cast
  ring

lemma ons_continuous_log_onsDen {s : ℝ} (hs0 : 0 < s) (hs1 : s ≠ 1) :
    Continuous (Function.uncurry fun k1 k2 => Real.log (onsDen s (onsU k1 k2))) := by
  refine Continuous.log ?_ fun p => (ons_den_pos_of_ne hs0 hs1 (ons_onsU_nonneg _ _)).ne'
  unfold onsDen onsU
  fun_prop

/-- **Kramers–Wannier duality of `Φ`.** For `0 < s`, `s ≠ 1`, `Φ(s) = Φ(1/s) + 8π² log s`. -/
theorem onsPhi_eq_dual {s : ℝ} (hs0 : 0 < s) (hs1 : s ≠ 1) :
    onsPhi s = onsPhi s⁻¹ + 8 * π ^ 2 * Real.log s := by
  have hc := ons_continuous_log_onsDen hs0 hs1
  have hin : ∀ k1 : ℝ, Continuous fun k2 => Real.log (onsDen s (onsU k1 k2)) :=
    fun k1 => hc.comp (Continuous.prodMk_right k1)
  have hout : Continuous fun k1 =>
      ∫ k2 in (-π)..π, Real.log (onsDen s (onsU k1 k2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc _ _
  have hinner : ∀ k1 : ℝ,
      ∫ k2 in (-π)..π, Real.log (onsDen s⁻¹ (onsU k1 k2)) =
        (∫ k2 in (-π)..π, Real.log (onsDen s (onsU k1 k2))) - 2 * π * (2 * Real.log s) := by
    intro k1
    rw [intervalIntegral.integral_congr fun k2 _ =>
      ons_log_onsDen_inv hs0 hs1 (ons_onsU_nonneg k1 k2)]
    rw [intervalIntegral.integral_sub ((hin k1).intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hdual : onsPhi s⁻¹ = onsPhi s - 8 * π ^ 2 * Real.log s := by
    unfold onsPhi
    simp_rw [hinner]
    rw [intervalIntegral.integral_sub (hout.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hdual]
  ring

lemma ons_sinh_two_pos {t : ℝ} (ht : 0 < t) : 0 < Real.sinh (2 * t) :=
  Real.sinh_pos_iff.mpr (by linarith)

lemma ons_sinh_two_lt_one {t : ℝ} (ht : t < ons_betaC) : Real.sinh (2 * t) < 1 := by
  rw [← ons_betaC_sinh]
  exact Real.sinh_strictMono (by linarith)

lemma ons_one_lt_inv_sinh_two {t : ℝ} (ht0 : 0 < t) (ht : t < ons_betaC) :
    1 < (Real.sinh (2 * t))⁻¹ :=
  (one_lt_inv₀ (ons_sinh_two_pos ht0)).mpr (ons_sinh_two_lt_one ht)

/-- The pressure below `β_c` through the dual integral, which lives at `1 / sinh 2β > 1`. -/
theorem ons_pressure_eq_dual {t : ℝ} (ht0 : 0 < t) (ht : t < ons_betaC) :
    ons_pressure t = Real.log 2 + Real.log (Real.sinh (2 * t)) +
      (1 / (8 * π ^ 2)) * onsPhi (Real.sinh (2 * t))⁻¹ := by
  have hs0 := ons_sinh_two_pos ht0
  have hs1 := (ons_sinh_two_lt_one ht).ne
  rw [ons_pressure_eq_onsPhi, onsPhi_eq_dual hs0 hs1]
  field_simp
  ring

end Duality

/-! ## B. The second derivative below `β_c` -/

section DerivBelow

private lemma hasDerivAt_sinh_two (t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sinh (2 * x)) (2 * Real.cosh (2 * t)) t := by
  have h1 := (Real.hasDerivAt_sinh (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)
  exact h1.congr_deriv (by ring)

private lemma hasDerivAt_two_cosh_two (t : ℝ) :
    HasDerivAt (fun x : ℝ => 2 * Real.cosh (2 * x)) (4 * Real.sinh (2 * t)) t := by
  have h1 := ((Real.hasDerivAt_cosh (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).const_mul 2
  exact h1.congr_deriv (by ring)

private lemma hasDerivAt_inv_sinh_two {t : ℝ} (ht0 : 0 < t) :
    HasDerivAt (fun x : ℝ => (Real.sinh (2 * x))⁻¹)
      (-(2 * Real.cosh (2 * t)) / Real.sinh (2 * t) ^ 2) t :=
  (hasDerivAt_sinh_two t).fun_inv (ons_sinh_two_pos ht0).ne'

/-- `p'` below `β_c`. -/
theorem hasDerivAt_ons_pressure_below {t : ℝ} (ht0 : 0 < t) (ht : t < ons_betaC) :
    HasDerivAt ons_pressure
      (2 * Real.cosh (2 * t) / Real.sinh (2 * t) +
        (1 / (8 * π ^ 2)) * (onsPhi1 (Real.sinh (2 * t))⁻¹ *
          (-(2 * Real.cosh (2 * t)) / Real.sinh (2 * t) ^ 2))) t := by
  have heq : (fun x => Real.log 2 + Real.log (Real.sinh (2 * x)) +
      (1 / (8 * π ^ 2)) * onsPhi (Real.sinh (2 * x))⁻¹) =ᶠ[𝓝 t] ons_pressure := by
    filter_upwards [Ioo_mem_nhds ht0 ht] with x hx
    exact (ons_pressure_eq_dual hx.1 hx.2).symm
  have hlog := (hasDerivAt_sinh_two t).log (ons_sinh_two_pos ht0).ne'
  have hphi := (hasDerivAt_onsPhi (ons_one_lt_inv_sinh_two ht0 ht)).comp t
    (hasDerivAt_inv_sinh_two ht0)
  have h := ((hlog.const_add (Real.log 2)).fun_add (hphi.const_mul (1 / (8 * π ^ 2))))
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq.symm
  simpa only [Function.comp_def] using h

/-- **The second derivative of Onsager's pressure below `β_c`.** For `0 < β < β_c`, with
`s = sinh 2β` and `c = cosh 2β`,
`p'' = (4s² - 4c²)/s² + (1/8π²) (Φ''(1/s) (2c/s²)² + Φ'(1/s) (8c²/s³ - 4/s))`. -/
theorem deriv_deriv_ons_pressure_eq_below {β : ℝ} (hβ0 : 0 < β) (hβ : β < ons_betaC) :
    deriv (deriv ons_pressure) β =
      (4 * Real.sinh (2 * β) ^ 2 - 4 * Real.cosh (2 * β) ^ 2) / Real.sinh (2 * β) ^ 2 +
        (1 / (8 * π ^ 2)) *
          (onsPhi2 (Real.sinh (2 * β))⁻¹ * (2 * Real.cosh (2 * β) / Real.sinh (2 * β) ^ 2) ^ 2 +
            onsPhi1 (Real.sinh (2 * β))⁻¹ *
              (8 * Real.cosh (2 * β) ^ 2 / Real.sinh (2 * β) ^ 3 - 4 / Real.sinh (2 * β))) := by
  have hs0 := ons_sinh_two_pos hβ0
  have heq : deriv ons_pressure =ᶠ[𝓝 β] fun x =>
      2 * Real.cosh (2 * x) / Real.sinh (2 * x) +
        (1 / (8 * π ^ 2)) * (onsPhi1 (Real.sinh (2 * x))⁻¹ *
          (-(2 * Real.cosh (2 * x)) / Real.sinh (2 * x) ^ 2)) := by
    filter_upwards [Ioo_mem_nhds hβ0 hβ] with x hx
    exact (hasDerivAt_ons_pressure_below hx.1 hx.2).deriv
  have hA := (hasDerivAt_two_cosh_two β).fun_div (hasDerivAt_sinh_two β) hs0.ne'
  have hphi1 := (hasDerivAt_onsPhi1 (ons_one_lt_inv_sinh_two hβ0 hβ)).comp β
    (hasDerivAt_inv_sinh_two hβ0)
  have hsq := (hasDerivAt_sinh_two β).fun_pow 2
  have hg := ((hasDerivAt_two_cosh_two β).fun_neg).fun_div hsq (pow_ne_zero 2 hs0.ne')
  have h := hA.fun_add ((hphi1.fun_mul hg).const_mul (1 / (8 * π ^ 2)))
  have hfull := (h.congr_of_eventuallyEq heq).deriv
  rw [hfull]
  simp only [Function.comp_apply]
  field_simp
  ring

end DerivBelow

/-! ## C. `1 - sinh 2β` against `β_c - β` -/

section SinhBelow

lemma ons_sinh_two_eq_below {β : ℝ} :
    Real.sinh (2 * β) =
      Real.cosh (2 * (ons_betaC - β)) -
        Real.cosh (2 * ons_betaC) * Real.sinh (2 * (ons_betaC - β)) := by
  rw [show 2 * β = 2 * ons_betaC - 2 * (ons_betaC - β) by ring, Real.sinh_sub, ons_betaC_sinh,
    one_mul]

/-- `β_c - β ≤ 1 - sinh 2β ≤ (9/2)(β_c - β)` for `β_c - 1/560 ≤ β ≤ β_c`. -/
lemma ons_one_sub_sinh_bounds {β : ℝ} (hβ1 : ons_betaC - 1 / 560 ≤ β) (hβ2 : β ≤ ons_betaC) :
    ons_betaC - β ≤ 1 - Real.sinh (2 * β) ∧
      1 - Real.sinh (2 * β) ≤ 9 / 2 * (ons_betaC - β) := by
  set x : ℝ := 2 * (ons_betaC - β) with hxdef
  have hx0 : 0 ≤ x := by linarith
  have hx_small : x ≤ 1 / 2 := by linarith
  have hsinh_nn : 0 ≤ Real.sinh x := Real.sinh_nonneg_iff.mpr hx0
  have hcosh1 := Real.one_le_cosh x
  have hcbc1 := Real.one_le_cosh (2 * ons_betaC)
  have hcosh_bc : Real.cosh (2 * ons_betaC) ≤ 3 / 2 := by
    have hsq := Real.cosh_sq_sub_sinh_sq (2 * ons_betaC)
    rw [ons_betaC_sinh] at hsq
    have hnn := (Real.cosh_pos (2 * ons_betaC)).le
    nlinarith
  have hexp_x : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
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
  have hsinh_x : Real.sinh x ≤ (3 / 2) * x := by rw [Real.sinh_eq]; linarith
  -- `1 - e^{-x} ≥ x / 2` from `e^x ≥ 1 + x`
  have hemx : Real.exp (-x) * (1 + x) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hexp_x (Real.exp_pos (-x)).le
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  have hlow : x / 2 ≤ 1 - Real.exp (-x) := by
    have hpos := (Real.exp_pos (-x)).le
    nlinarith
  have hcs : Real.cosh x - Real.sinh x = Real.exp (-x) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  rw [ons_sinh_two_eq_below, ← hxdef]
  constructor
  · have : Real.sinh x ≤ Real.cosh (2 * ons_betaC) * Real.sinh x :=
      le_mul_of_one_le_left hsinh_nn hcbc1
    nlinarith
  · have : Real.cosh (2 * ons_betaC) * Real.sinh x ≤ 3 / 2 * (3 / 2 * x) :=
      mul_le_mul hcosh_bc hsinh_x hsinh_nn (by norm_num)
    nlinarith

/-- `|log (1/ε) - log (1/h)| ≤ log K` when `h ≤ ε ≤ K h`. -/
lemma ons_abs_log_inv_sub_le_of {ε h K : ℝ} (hh : 0 < h) (hlo : h ≤ ε) (hhi : ε ≤ K * h) :
    |Real.log (1 / ε) - Real.log (1 / h)| ≤ Real.log K := by
  have hε : 0 < ε := by linarith
  have hK : 1 ≤ K := by
    by_contra hK
    have hK' : K < 1 := lt_of_not_ge hK
    nlinarith
  have heq : Real.log (1 / ε) - Real.log (1 / h) = Real.log (h / ε) := by
    rw [Real.log_div hh.ne' hε.ne', one_div, one_div, Real.log_inv, Real.log_inv]
    ring
  rw [heq, abs_le]
  constructor
  · have h1 : K⁻¹ ≤ h / ε := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) hε]; linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_inv] at h2
    linarith
  · have h1 : h / ε ≤ 1 := by rw [div_le_one hε]; linarith
    have h2 := Real.log_nonpos (by positivity) h1
    have h7 : 0 ≤ Real.log K := Real.log_nonneg hK
    linarith

end SinhBelow

/-! ## D. The sharp asymptotic below `β_c` and on both sides -/

section SharpBelow

/-- The explicit constant of the sharp specific-heat asymptotic below `β_c`. -/
noncomputable def ons_sharpCBelow : ℝ :=
  16 + (576 * π + 80 * ons_phi2C + 72 * ons_phi1C) / (8 * π ^ 2) + 8 / π * Real.log 9

/-- The algebraic core below `β_c`, with `x = 1 + ε`. -/
lemma ons_sharp_core_below {ε L P1 P2 C1 C2 : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hL0 : 0 ≤ L)
    (hεL : ε * L ≤ 1) (h2 : |P2 - 8 * π * L| ≤ C2) (h1 : |P1| ≤ C1) :
    |-4 * (1 + ε) ^ 2 + (1 / (8 * π ^ 2)) *
        (P2 * (4 * ((1 + ε) ^ 4 + (1 + ε) ^ 2)) + P1 * (8 * (1 + ε) ^ 3 + 4 * (1 + ε))) -
        8 / π * L| ≤
      16 + (576 * π + 80 * C2 + 72 * C1) / (8 * π ^ 2) := by
  have hpi := pi_pos
  set R := P2 - 8 * π * L with hR
  set q := ε * (24 + 28 * ε + 16 * ε ^ 2 + 4 * ε ^ 3) with hq
  have hqe : 4 * ((1 + ε) ^ 4 + (1 + ε) ^ 2) = 8 + q := by rw [hq]; ring
  have hsplit :
      -4 * (1 + ε) ^ 2 + (1 / (8 * π ^ 2)) *
          (P2 * (4 * ((1 + ε) ^ 4 + (1 + ε) ^ 2)) + P1 * (8 * (1 + ε) ^ 3 + 4 * (1 + ε))) -
          8 / π * L =
        -4 * (1 + ε) ^ 2 + (1 / (8 * π ^ 2)) *
          (q * (8 * π) * L + (8 + q) * R + (8 * (1 + ε) ^ 3 + 4 * (1 + ε)) * P1) := by
    rw [hqe, hR]
    field_simp
    ring
  have hC2 : 0 ≤ C2 := (abs_nonneg _).trans h2
  have hC1 : 0 ≤ C1 := (abs_nonneg _).trans h1
  have hq0 : 0 ≤ q := by positivity
  have hq72 : q ≤ 72 * ε := by
    rw [hq]
    have : 28 * ε + 16 * ε ^ 2 + 4 * ε ^ 3 ≤ 48 := by
      have h2' : ε ^ 2 ≤ 1 := by nlinarith
      have h3' : ε ^ 3 ≤ 1 := by nlinarith
      linarith
    nlinarith
  have ha : |q * (8 * π) * L| ≤ 576 * π := by
    rw [abs_of_nonneg (by positivity)]
    have : q * L ≤ 72 * (ε * L) := by nlinarith
    nlinarith
  have hb : |(8 + q) * R| ≤ 80 * C2 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc (8 + q) * |R| ≤ 80 * |R| := by gcongr; linarith
      _ ≤ 80 * C2 := by gcongr
  have hc : |(8 * (1 + ε) ^ 3 + 4 * (1 + ε)) * P1| ≤ 72 * C1 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have h3 : (1 + ε) ^ 3 ≤ 8 := by
      have : 1 + ε ≤ 2 := by linarith
      calc (1 + ε) ^ 3 ≤ 2 ^ 3 := by gcongr
        _ = 8 := by norm_num
    calc (8 * (1 + ε) ^ 3 + 4 * (1 + ε)) * |P1| ≤ 72 * |P1| := by gcongr; linarith
      _ ≤ 72 * C1 := by gcongr
  have hd : |-4 * (1 + ε) ^ 2| ≤ 16 := by
    have : (1 + ε) ^ 2 ≤ 4 := by nlinarith
    rw [abs_le]
    constructor <;> nlinarith
  have hsum : |q * (8 * π) * L + (8 + q) * R + (8 * (1 + ε) ^ 3 + 4 * (1 + ε)) * P1| ≤
      576 * π + 80 * C2 + 72 * C1 := by
    refine (abs_add_le _ _).trans ?_
    have := (abs_add_le (q * (8 * π) * L) ((8 + q) * R))
    linarith
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (1 / (8 * π ^ 2)), abs_of_pos (by positivity : (0 : ℝ) < 1 / (8 * π ^ 2)),
    one_div, inv_mul_eq_div]
  have : |q * (8 * π) * L + (8 + q) * R + (8 * (1 + ε) ^ 3 + 4 * (1 + ε)) * P1| /
      (8 * π ^ 2) ≤ (576 * π + 80 * C2 + 72 * C1) / (8 * π ^ 2) := by gcongr
  linarith

/-- `p''` against `(8/π) log (1/ε)` with `ε = 1 / sinh 2β - 1`, for `β_c - 1/560 ≤ β < β_c`. -/
lemma ons_second_deriv_sub_log_eps_le_below {β : ℝ} (hβ1 : ons_betaC - 1 / 560 ≤ β)
    (hβ2 : β < ons_betaC) :
    |deriv (deriv ons_pressure) β - 8 / π * Real.log (1 / ((Real.sinh (2 * β))⁻¹ - 1))| ≤
      16 + (576 * π + 80 * ons_phi2C + 72 * ons_phi1C) / (8 * π ^ 2) := by
  obtain ⟨hlo, hhi⟩ := ons_one_sub_sinh_bounds hβ1 hβ2.le
  set s := Real.sinh (2 * β) with hsdef
  have hs_half : 1 / 2 ≤ s := by linarith
  have hs1 : s < 1 := by linarith
  have hs0 : 0 < s := by linarith
  have hβ0 : 0 < β := by
    by_contra h0
    have h : β ≤ 0 := le_of_not_gt h0
    have : Real.sinh (2 * β) ≤ 0 := Real.sinh_nonpos_iff.mpr (by linarith)
    linarith
  set ε := s⁻¹ - 1 with hεdef
  have hx : s⁻¹ = 1 + ε := by rw [hεdef]; ring
  have hε0 : 0 < ε := by
    have : 1 < s⁻¹ := (one_lt_inv₀ hs0).mpr hs1
    linarith
  have hε1 : ε ≤ 1 := by
    have : s⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hs0 (by norm_num)]; linarith
    linarith
  have hc2 : Real.cosh (2 * β) ^ 2 = 1 + s ^ 2 := by
    have := Real.cosh_sq_sub_sinh_sq (2 * β)
    rw [← hsdef] at this
    linarith
  obtain ⟨hL0, hεL⟩ := ons_log_inv_bounds hε0 hε1
  have h2 := ons_integral_innerF2_log_bound hε0 hε1
  rw [← onsPhi2_eq_integral_innerF2 (by linarith), ← hx] at h2
  have h1 := ons_abs_integral_innerF1_le hε0 hε1
  rw [← onsPhi1_eq_integral_innerF1 (by linarith), ← hx] at h1
  have hcore := ons_sharp_core_below hε0 hε1 hL0 hεL h2 h1
  rw [deriv_deriv_ons_pressure_eq_below hβ0 hβ2, ← hsdef]
  have e1 : (4 * s ^ 2 - 4 * Real.cosh (2 * β) ^ 2) / s ^ 2 = -4 * (1 + ε) ^ 2 := by
    rw [hc2, ← hx]; field_simp; ring
  have e2 : (2 * Real.cosh (2 * β) / s ^ 2) ^ 2 = 4 * ((1 + ε) ^ 4 + (1 + ε) ^ 2) := by
    rw [div_pow, mul_pow, hc2, ← hx]; field_simp; ring
  have e3 : 8 * Real.cosh (2 * β) ^ 2 / s ^ 3 - 4 / s =
      8 * (1 + ε) ^ 3 + 4 * (1 + ε) := by
    rw [hc2, ← hx]; field_simp; ring
  rw [e1, e2, e3]
  exact hcore

/-- **Sharp logarithmic divergence of the 2D Ising specific heat (`α = 0`), `β → β_c⁻`.**
For `β_c - 1/560 ≤ β < β_c`, `|p''(β) - (8/π) log (1/(β_c - β))| ≤ ons_sharpCBelow`. -/
theorem onsager_specific_heat_sharp_bound_below {β : ℝ} (hβ1 : ons_betaC - 1 / 560 ≤ β)
    (hβ2 : β < ons_betaC) :
    |deriv (deriv ons_pressure) β - 8 / π * Real.log (1 / (ons_betaC - β))| ≤
      ons_sharpCBelow := by
  have hmain := ons_second_deriv_sub_log_eps_le_below hβ1 hβ2
  obtain ⟨hlo, hhi⟩ := ons_one_sub_sinh_bounds hβ1 hβ2.le
  set s := Real.sinh (2 * β) with hsdef
  have hh : 0 < ons_betaC - β := by linarith
  have hs0 : 0 < s := by linarith
  have hs1 : s < 1 := by linarith
  -- `ε = (1 - s)/s ∈ [h, 9h]`
  have hεeq : s⁻¹ - 1 = (1 - s) / s := by field_simp
  have hεlo : ons_betaC - β ≤ s⁻¹ - 1 := by
    rw [hεeq, le_div_iff₀ hs0]; nlinarith
  have hεhi : s⁻¹ - 1 ≤ 9 * (ons_betaC - β) := by
    rw [hεeq, div_le_iff₀ hs0]; nlinarith
  have hlog := ons_abs_log_inv_sub_le_of hh hεlo hεhi
  have hpi := pi_pos
  have hlog' :
      |8 / π * Real.log (1 / (s⁻¹ - 1)) - 8 / π * Real.log (1 / (ons_betaC - β))| ≤
        8 / π * Real.log 9 := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    gcongr
  unfold ons_sharpCBelow
  calc |deriv (deriv ons_pressure) β - 8 / π * Real.log (1 / (ons_betaC - β))|
      ≤ |deriv (deriv ons_pressure) β - 8 / π * Real.log (1 / (s⁻¹ - 1))| +
          |8 / π * Real.log (1 / (s⁻¹ - 1)) - 8 / π * Real.log (1 / (ons_betaC - β))| :=
        abs_sub_le _ _ _
    _ ≤ _ := add_le_add hmain hlog'

lemma ons_sharpC_nonneg : 0 ≤ ons_sharpC := by
  unfold ons_sharpC ons_phi2C ons_phi1C
  have := Real.log_nonneg (show (1 : ℝ) ≤ 7 by norm_num)
  have := pi_pos
  positivity

lemma ons_sharpCBelow_nonneg : 0 ≤ ons_sharpCBelow := by
  unfold ons_sharpCBelow ons_phi2C ons_phi1C
  have := Real.log_nonneg (show (1 : ℝ) ≤ 9 by norm_num)
  have := pi_pos
  positivity

/-- **Sharp logarithmic divergence on both sides of `β_c`.** For `0 < |β - β_c| ≤ 1/560`,
`|p''(β) - (8/π) log (1/|β - β_c|)| ≤ ons_sharpC + ons_sharpCBelow`. -/
theorem onsager_specific_heat_sharp_two_sided {β : ℝ} (hβ0 : β ≠ ons_betaC)
    (hβ1 : |β - ons_betaC| ≤ 1 / 560) :
    |deriv (deriv ons_pressure) β - 8 / π * Real.log (1 / |β - ons_betaC|)| ≤
      ons_sharpC + ons_sharpCBelow := by
  rcases lt_or_gt_of_ne hβ0 with h | h
  · have hab : |β - ons_betaC| = ons_betaC - β := by
      rw [abs_of_neg (by linarith)]; ring
    rw [hab] at hβ1 ⊢
    have := onsager_specific_heat_sharp_bound_below (by linarith) h
    linarith [ons_sharpC_nonneg]
  · have hab : |β - ons_betaC| = β - ons_betaC := abs_of_pos (by linarith)
    rw [hab] at hβ1 ⊢
    have := onsager_specific_heat_sharp_bound h (by linarith)
    linarith [ons_sharpCBelow_nonneg]

/-- **Sharp logarithmic divergence on both sides, existential form.** -/
theorem onsager_specific_heat_sharp_two_sided_exists :
    ∃ C : ℝ, ∀ β : ℝ, β ≠ ons_betaC → |β - ons_betaC| ≤ 1 / 560 →
      |deriv (deriv ons_pressure) β - 8 / π * Real.log (1 / |β - ons_betaC|)| ≤ C :=
  ⟨_, fun _ h0 h1 => onsager_specific_heat_sharp_two_sided h0 h1⟩

/-- **The sharp coefficient on both sides:** `p''(β) / log (1/|β - β_c|) → 8/π` as `β → β_c`,
`β ≠ β_c`. -/
theorem onsager_second_deriv_div_log_tendsto_punctured :
    Tendsto (fun β : ℝ => deriv (deriv ons_pressure) β / Real.log (1 / |β - ons_betaC|))
      (𝓝[≠] ons_betaC) (𝓝 (8 / π)) := by
  have hsub : Tendsto (fun β : ℝ => |β - ons_betaC|) (𝓝[≠] ons_betaC) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc1 : ContinuousAt (fun β : ℝ => |β - ons_betaC|) ons_betaC := by fun_prop
      simpa using hc1.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with β hβ
      exact abs_pos.mpr (sub_ne_zero.mpr hβ)
  have hinv : Tendsto (fun β : ℝ => 1 / |β - ons_betaC|) (𝓝[≠] ons_betaC) atTop := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hsub
  have hlog : Tendsto (fun β : ℝ => Real.log (1 / |β - ons_betaC|)) (𝓝[≠] ons_betaC) atTop :=
    Real.tendsto_log_atTop.comp hinv
  have hrem : Tendsto (fun β : ℝ => (ons_sharpC + ons_sharpCBelow) /
      Real.log (1 / |β - ons_betaC|)) (𝓝[≠] ons_betaC) (𝓝 0) :=
    hlog.const_div_atTop _
  have hmem : ∀ᶠ β in 𝓝[≠] ons_betaC, |β - ons_betaC| ≤ 1 / 560 := by
    have : Metric.closedBall ons_betaC (1 / 560) ∈ 𝓝 ons_betaC :=
      Metric.closedBall_mem_nhds _ (by norm_num)
    filter_upwards [nhdsWithin_le_nhds this] with β hβ
    simpa [Metric.mem_closedBall, Real.dist_eq] using hβ
  have hpos : ∀ᶠ β in 𝓝[≠] ons_betaC, 0 < Real.log (1 / |β - ons_betaC|) :=
    hlog.eventually_gt_atTop 0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hrem
  filter_upwards [hmem, hpos, self_mem_nhdsWithin] with β hβ hL hne
  have hb := onsager_specific_heat_sharp_two_sided hne hβ
  rw [Real.norm_eq_abs, show deriv (deriv ons_pressure) β / Real.log (1 / |β - ons_betaC|) -
      8 / π = (deriv (deriv ons_pressure) β - 8 / π * Real.log (1 / |β - ons_betaC|)) /
        Real.log (1 / |β - ons_betaC|) by field_simp, abs_div, abs_of_pos hL]
  gcongr

end SharpBelow

end StatMech.Onsager
