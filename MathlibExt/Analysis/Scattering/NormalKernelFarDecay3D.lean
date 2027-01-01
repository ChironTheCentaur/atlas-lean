/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KernelToBox3D
public import MathlibExt.Analysis.Scattering.LaunchKernelCoV3D

/-!
# Far decay of the true normal kernel: weight vs conjugation, near-kernel size (K2B-5a, K5c)

The normal operator `N` (`KernelToBox3D.normalFn`) integrates, along each launch `(μ, θ)` from `z`,
the own-bend weight `W′ = ownBendWeightCut F S χ ζ x κ μ` against the conjugation factor
`e^{F (X(γ s) - X(z))}` (`X = 1/x`). Along a launch with bend at least `(1 - ε) κ` (`ε ≤ 1/20`),
`X(z) - X(γ s) ≥ μ s + (1 - ε) κ s²`. This file shows that the Gaussian part `e^{-F μ²/(2κ)}` of
`W′` beats the growth of the conjugation, with room to spare for decay in the scattering distance:

* `quad_lower`: for `ε ≤ 1/20`, the exact quadratic inequality
  `(1/5)(|μ s| + κ s²) + (1/100)(κ s² + μ²/κ) ≤ μ s + (1 - ε) κ s² + μ²/(2κ)`;
* `weight_conj_le`: hence
  `W′ · e^{-F Δ} ≤ (launchMoment / (2κ)) · e^{-(F/5)(|μ s| + κ s²) - (F/100)(κ s² + μ²/κ)}`
  whenever `Δ ≥ μ s + (1 - ε) κ s²` (the cutoff `ζ ∈ [0, 1]` only lowers the weight);
* `quad_absorb_linear`: the spare `κ s²` absorbs any linear term,
  `L |s| ≤ (F/100) κ s² + 25 L²/(F κ)`;
* K5c (size, near kernel): `inv_sq_gauss_le` (the launch density's `1/s²` is paid by the Gaussian
  in `μ` once `|μ s| + κ s² + |s|` is bounded below), `sheet_le` (one sheet:
  `|a| / (s² J) ≤ sheetConst · e^{-(F/(5(1+ε₁))) dsc}` when
  `1 ≤ dsc ≤ (1+ε₁)(|μ s| + κ s²) + C_l |s|`),
  `launchKernel_abs_le` (both sheets of `LaunchKernelCoV3D.launchKernel`, factor `2`);
* K5c (derivative core): `inv_abs_s_le` (`dsc ≥ 1` keeps `|s|⁻¹ ≤ 2(1+2κ+C_l)(1+|μ|)`),
  `poly_gauss_le`, `sq_gauss_le`, `poly_sheet_le` (polynomial factors `(1+|μ|)^n (1+s²)` and a
  density `|s|^{-k}` at rate `F/(6(1+ε₁))`);
* K5c (derivative): `hasFDerivAt_sheet_quot` (quotient rule for a sheet `a/(s² J)` in the base
  point, in norm), `sheet_hasFDerivAt_le` (each sheet's `z`-derivative is at most
  `sheetDerivConst · e^{-(F/(6(1+ε₁))) dsc}`, from `‖a'‖ ≤ M (1+|μ|)^n (1+s²) W′ e^{-F Δ}`,
  `‖s'‖ ≤ C_s`, `‖J'‖ ≤ C_J`), `sheet_hasFDerivAt_le_ruled` (at `SlackRuled ε₁`, i.e. `ε₁ ≤ 1/20`,
  the rate is `2F/13 = 8 · F/52`), `twoSheet_hasFDerivAt_le` (both sheets, factor `2`);
* control `quarter_gaussian_no_decay`: with the Gaussian `e^{-F μ²/(4κ)}` instead of
  `e^{-F μ²/(2κ)}` (and `ε = 0`) no bound `≤ A e^{-c |μ s + κ s²|}` with `c > 0` holds: along
  `μ = -2κ s` the product is `1` while `|μ s + κ s²| = κ s²` is unbounded. The rate `1/5` is below
  the exact threshold `√5 - 2`
  (`kernel2box/k2b5/decay_check.py`).

## Scope
The curve-shape inputs `Δ ≥ μ s + (1 - ε) κ s²` and `dsc ≤ (1 + ε₁)(|μ s| + κ s²) + C_l |s|` are
hypotheses (their supplier is K2B-4's `X″` bound with `LaunchStayPositive3D.taylor_lower`, with
`ε, ε₁` small by the collar width). The `z`-derivative inputs (`‖∂_z a‖`, `‖∂_z s‖`, `‖∂_z J‖`)
are hypotheses too: they come from `ψ`'s `C²`/`C³` bounds on `|y - z| < ρ₁/4` (B1, #1750) through
the chain rule, which is not done here. Only the NEAR kernel (amplitude `A · χ_ρ`) is bounded
here; the launch part beyond `ρ` has no kernel and goes through rung 4f-B2's `far_h1_sum` at
launch level. The far-pair form `TrueNormalKernelDecay` (K5d) is a later step.

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145).
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.NormalKernelFarDecay3D

open Real MathlibExt.Analysis.Scattering.KernelToBox3D
open MathlibExt.Analysis.Scattering.LaunchKernelCoV3D

/-- The quadratic core in homogeneous form (`a = μ`, `b = κ s`). -/
theorem quad_lower_hom {ε a b : ℝ} (hε : ε ≤ 1 / 20) :
    (1 / 5) * (|a * b| + b ^ 2) + (1 / 100) * (b ^ 2 + a ^ 2) ≤
      a * b + (1 - ε) * b ^ 2 + a ^ 2 / 2 := by
  have hb : ε * b ^ 2 ≤ (1 / 20) * b ^ 2 := mul_le_mul_of_nonneg_right hε (sq_nonneg b)
  rcases le_total 0 (a * b) with h | h
  · rw [abs_of_nonneg h]
    nlinarith [sq_nonneg a, sq_nonneg b]
  · rw [abs_of_nonpos h]
    nlinarith [sq_nonneg (49 * a + 60 * b), sq_nonneg b]

/-- **The exact quadratic inequality**: for `κ > 0` and `0 ≤ ε ≤ 1/20`,
`(1/5)(|μ s| + κ s²) + (1/100)(κ s² + μ²/κ) ≤ μ s + (1 - ε) κ s² + μ²/(2κ)`. -/
theorem quad_lower {ε κ μ s : ℝ} (hκ : 0 < κ) (hε : ε ≤ 1 / 20) :
    (1 / 5) * (|μ * s| + κ * s ^ 2) + (1 / 100) * (κ * s ^ 2 + μ ^ 2 / κ) ≤
      μ * s + (1 - ε) * κ * s ^ 2 + μ ^ 2 / (2 * κ) := by
  have h := quad_lower_hom (a := μ) (b := κ * s) hε
  have hab : |μ * (κ * s)| = κ * |μ * s| := by
    rw [show μ * (κ * s) = κ * (μ * s) by ring, abs_mul, abs_of_pos hκ]
  rw [hab] at h
  have key : κ * ((1 / 5) * (|μ * s| + κ * s ^ 2) + (1 / 100) * (κ * s ^ 2 + μ ^ 2 / κ)) ≤
      κ * (μ * s + (1 - ε) * κ * s ^ 2 + μ ^ 2 / (2 * κ)) := by
    have e1 : κ * ((1 / 5) * (|μ * s| + κ * s ^ 2) + (1 / 100) * (κ * s ^ 2 + μ ^ 2 / κ)) =
        (1 / 5) * (κ * |μ * s| + (κ * s) ^ 2) + (1 / 100) * ((κ * s) ^ 2 + μ ^ 2) := by
      field_simp
    have e2 : κ * (μ * s + (1 - ε) * κ * s ^ 2 + μ ^ 2 / (2 * κ)) =
        μ * (κ * s) + (1 - ε) * (κ * s) ^ 2 + μ ^ 2 / 2 := by
      field_simp
    rw [e1, e2]; exact h
  exact le_of_mul_le_mul_left key hκ

/-- **The spare quadratic absorbs any linear term**: `L |s| ≤ (F/100) κ s² + 25 L²/(F κ)`. -/
theorem quad_absorb_linear {F κ L s : ℝ} (hF : 0 < F) (hκ : 0 < κ) :
    L * |s| ≤ (F / 100) * (κ * s ^ 2) + 25 * L ^ 2 / (F * κ) := by
  have hFκ : 0 < F * κ := mul_pos hF hκ
  have h : 0 ≤ (F * κ * |s| - 50 * L) ^ 2 := sq_nonneg _
  have hs : |s| ^ 2 = s ^ 2 := sq_abs s
  rw [← sub_nonneg]
  have e : (F / 100) * (κ * s ^ 2) + 25 * L ^ 2 / (F * κ) - L * |s| =
      (F * κ * |s| - 50 * L) ^ 2 / (100 * (F * κ)) := by
    field_simp; rw [← hs]; ring
  rw [e]; positivity

/-- **The weight beats the conjugation.** If the launch's normal displacement satisfies
`Δ ≥ μ s + (1 - ε) κ s²` (`Δ = X(z) - X(γ s)`, `ε ≤ 1/20`), then
`W′ · e^{-F Δ} ≤ (launchMoment / (2κ)) · e^{-(F/5)(|μ s| + κ s²) - (F/100)(κ s² + μ²/κ)}`. -/
theorem weight_conj_le {F S x κ μ s ε Δ : ℝ} {χ ζ : ℝ → ℝ} (hF : 0 ≤ F) (hS : 0 ≤ S)
    (hκ : 0 < κ) (hζ1 : ∀ t, ζ t ≤ 1) (hε : ε ≤ 1 / 20)
    (hΔ : μ * s + (1 - ε) * κ * s ^ 2 ≤ Δ) :
    ownBendWeightCut F S χ ζ x κ μ * exp (-F * Δ) ≤
      launchMoment F S χ κ / (2 * κ) *
        exp (-(F / 5) * (|μ * s| + κ * s ^ 2) - (F / 100) * (κ * s ^ 2 + μ ^ 2 / κ)) := by
  have hm : 0 ≤ launchMoment F S χ κ / (2 * κ) := by
    have : 0 ≤ launchMoment F S χ κ :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity
    positivity
  have hq := quad_lower (μ := μ) (s := s) hκ hε
  unfold ownBendWeightCut ownBendWeight
  calc launchMoment F S χ κ / (2 * κ) * exp (-F * μ ^ 2 / (2 * κ)) * ζ (x * μ ^ 2 / (4 * κ)) *
        exp (-F * Δ)
      ≤ launchMoment F S χ κ / (2 * κ) * exp (-F * μ ^ 2 / (2 * κ)) * 1 * exp (-F * Δ) := by
        gcongr
        exact hζ1 _
    _ = launchMoment F S χ κ / (2 * κ) * exp (-F * (Δ + μ ^ 2 / (2 * κ))) := by
        rw [mul_one, mul_assoc, ← exp_add]; ring_nf
    _ ≤ _ := by
        gcongr
        nlinarith [mul_le_mul_of_nonneg_left (add_le_add_right hΔ (μ ^ 2 / (2 * κ))) hF]

/-! ## K5c (size): the launch-kernel sheet bound -/

/-- **The `1/s²` singularity is paid by the Gaussian in `μ`.** If `|μ s| + κ s² + |s| ≥ m > 0`
then `s⁻² e^{-t μ²} ≤ 9/m² + 3κ/m + 9/(t m²)`: either `|s|` or `κ s²` is at least `m/3`, or
`|μ| ≥ m/(3|s|)` and `μ² e^{-t μ²} ≤ 1/t`. -/
theorem inv_sq_gauss_le {m t κ μ s : ℝ} (hm : 0 < m) (ht : 0 < t) (hκ : 0 < κ) (hs : s ≠ 0)
    (hsum : m ≤ |μ * s| + κ * s ^ 2 + |s|) :
    (s ^ 2)⁻¹ * exp (-t * μ ^ 2) ≤ 9 / m ^ 2 + 3 * κ / m + 9 / (t * m ^ 2) := by
  have hs2 : 0 < s ^ 2 := by positivity
  have he1 : exp (-t * μ ^ 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg μ])
  have hepos : 0 < exp (-t * μ ^ 2) := exp_pos _
  have h0 : 0 ≤ 9 / m ^ 2 := by positivity
  have h1 : 0 ≤ 3 * κ / m := by positivity
  have h2 : 0 ≤ 9 / (t * m ^ 2) := by positivity
  have habs : |s| ^ 2 = s ^ 2 := sq_abs s
  by_cases hA : m / 3 ≤ |s|
  · have : (s ^ 2)⁻¹ ≤ 9 / m ^ 2 := by
      rw [inv_le_comm₀ hs2 (by positivity), inv_div, ← habs]
      nlinarith [abs_nonneg s]
    calc (s ^ 2)⁻¹ * exp (-t * μ ^ 2) ≤ (s ^ 2)⁻¹ * 1 := by gcongr
      _ ≤ _ := by linarith
  by_cases hB : m / 3 ≤ κ * s ^ 2
  · have : (s ^ 2)⁻¹ ≤ 3 * κ / m := by
      rw [inv_le_comm₀ hs2 (by positivity), inv_div, div_le_iff₀ (by positivity)]
      linarith
    calc (s ^ 2)⁻¹ * exp (-t * μ ^ 2) ≤ (s ^ 2)⁻¹ * 1 := by gcongr
      _ ≤ _ := by linarith
  · push Not at hA hB
    have hC : m / 3 ≤ |μ * s| := by linarith
    have hμs : m ^ 2 / 9 ≤ μ ^ 2 * s ^ 2 := by
      have := mul_le_mul hC hC (by positivity) (abs_nonneg _)
      rw [abs_mul_abs_self] at this
      nlinarith
    have hinv : (s ^ 2)⁻¹ ≤ 9 * μ ^ 2 / m ^ 2 := by
      have h1' : 1 ≤ s ^ 2 * (9 * μ ^ 2 / m ^ 2) := by
        rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; nlinarith
      calc (s ^ 2)⁻¹ = (s ^ 2)⁻¹ * 1 := (mul_one _).symm
        _ ≤ (s ^ 2)⁻¹ * (s ^ 2 * (9 * μ ^ 2 / m ^ 2)) := by gcongr
        _ = 9 * μ ^ 2 / m ^ 2 := by field_simp
    have hx : t * μ ^ 2 ≤ exp (t * μ ^ 2) := by
      linarith [add_one_le_exp (t * μ ^ 2)]
    have hgx : μ ^ 2 * exp (-t * μ ^ 2) ≤ 1 / t := by
      rw [le_div_iff₀ ht, show -t * μ ^ 2 = -(t * μ ^ 2) by ring, exp_neg]
      have hp : 0 < exp (t * μ ^ 2) := exp_pos _
      rw [show μ ^ 2 * (exp (t * μ ^ 2))⁻¹ * t = t * μ ^ 2 / exp (t * μ ^ 2) by field_simp]
      rw [div_le_one hp]; exact hx
    calc (s ^ 2)⁻¹ * exp (-t * μ ^ 2) ≤ 9 * μ ^ 2 / m ^ 2 * exp (-t * μ ^ 2) := by gcongr
      _ = 9 / m ^ 2 * (μ ^ 2 * exp (-t * μ ^ 2)) := by ring
      _ ≤ 9 / m ^ 2 * (1 / t) := by gcongr
      _ = 9 / (t * m ^ 2) := by field_simp
      _ ≤ _ := by linarith

/-- The constant of the sheet bound (`C_m = 1 + ε₁ + C_l`). -/
def sheetConst (F S : ℝ) (χ : ℝ → ℝ) (κ M J₀ ε₁ Cl : ℝ) : ℝ :=
  M / J₀ * (launchMoment F S χ κ / (2 * κ)) * exp (F * Cl ^ 2 / κ) *
    (9 * (1 + ε₁ + Cl) ^ 2 + 3 * κ * (1 + ε₁ + Cl) + 900 * κ * (1 + ε₁ + Cl) ^ 2 / F)

/-- **K5c (size), one sheet.** An amplitude `a` bounded by `M · W′ · e^{-F Δ}` on a launch with
`Δ ≥ μ s + (1 - ε) κ s²` (`ε ≤ 1/20`), at a point whose scattering distance from the base satisfies
`1 ≤ dsc ≤ (1 + ε₁)(|μ s| + κ s²) + C_l |s|`, divided by the launch density's `s² J`
(`J ≥ J₀ > 0`), is at most `sheetConst · e^{-(F/(5(1 + ε₁))) dsc}`. The coefficient `1 + ε₁` on the
quadratic part divides the rate; the linear part `C_l |s|` only enters the constant. -/
theorem sheet_le {F S x κ μ s ε Δ M J₀ J ε₁ Cl dsc a : ℝ} {χ ζ : ℝ → ℝ} (hF : 0 < F)
    (hS : 0 ≤ S) (hκ : 0 < κ) (hζ1 : ∀ t, ζ t ≤ 1) (hε : ε ≤ 1 / 20)
    (hΔ : μ * s + (1 - ε) * κ * s ^ 2 ≤ Δ) (hs : s ≠ 0) (hε₁ : 0 ≤ ε₁) (hCl : 0 ≤ Cl)
    (hdsc : dsc ≤ (1 + ε₁) * (|μ * s| + κ * s ^ 2) + Cl * |s|) (h1 : 1 ≤ dsc) (hM : 0 ≤ M)
    (hJ₀ : 0 < J₀) (hJ : J₀ ≤ J) (ha : |a| ≤ M * (ownBendWeightCut F S χ ζ x κ μ * exp (-F * Δ))) :
    |a| / (s ^ 2 * J) ≤
      sheetConst F S χ κ M J₀ ε₁ Cl * exp (-(F / (5 * (1 + ε₁))) * dsc) := by
  set G := launchMoment F S χ κ / (2 * κ)
  set r := F / (5 * (1 + ε₁)) with hr
  set Cm := 1 + ε₁ + Cl with hCm
  have hG : 0 ≤ G := by
    have : 0 ≤ launchMoment F S χ κ :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity
    positivity
  have hr0 : 0 ≤ r := by positivity
  have hrF : r ≤ F / 5 := by
    rw [hr]; exact div_le_div_of_nonneg_left hF.le (by norm_num) (by nlinarith)
  have hw := weight_conj_le (x := x) (μ := μ) (s := s) hF.le hS hκ hζ1 hε hΔ (χ := χ)
  have hlin := quad_absorb_linear (L := r * Cl) (s := s) hF hκ
  have hL : 25 * (r * Cl) ^ 2 / (F * κ) ≤ F * Cl ^ 2 / κ := by
    rw [div_le_div_iff₀ (by positivity) hκ]
    have : r ^ 2 ≤ (F / 5) ^ 2 := pow_le_pow_left₀ hr0 hrF 2
    nlinarith [sq_nonneg Cl, mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ Cl ^ 2 * κ)]
  have hsum : 1 / Cm ≤ |μ * s| + κ * s ^ 2 + |s| := by
    rw [div_le_iff₀ (by positivity)]
    have h2 : 0 ≤ |μ * s| + κ * s ^ 2 := by positivity
    nlinarith [abs_nonneg s]
  have hexp : -(F / 5) * (|μ * s| + κ * s ^ 2) - (F / 100) * (κ * s ^ 2 + μ ^ 2 / κ) ≤
      (F * Cl ^ 2 / κ - r * dsc) + (-(F / (100 * κ)) * μ ^ 2) := by
    have hd : r * dsc ≤ (F / 5) * (|μ * s| + κ * s ^ 2) + r * Cl * |s| := by
      have h5 : r * (1 + ε₁) = F / 5 := by rw [hr]; field_simp
      have := mul_le_mul_of_nonneg_left hdsc hr0
      have e : r * ((1 + ε₁) * (|μ * s| + κ * s ^ 2) + Cl * |s|) =
          r * (1 + ε₁) * (|μ * s| + κ * s ^ 2) + r * Cl * |s| := by ring
      rw [e, h5] at this; exact this
    have : (F / 100) * (μ ^ 2 / κ) = (F / (100 * κ)) * μ ^ 2 := by field_simp
    nlinarith
  have hsq := inv_sq_gauss_le (t := F / (100 * κ)) (by positivity : (0 : ℝ) < 1 / Cm)
    (by positivity) hκ hs hsum
  have hm : 9 / (1 / Cm) ^ 2 + 3 * κ / (1 / Cm) + 9 / (F / (100 * κ) * (1 / Cm) ^ 2) =
      9 * Cm ^ 2 + 3 * κ * Cm + 900 * κ * Cm ^ 2 / F := by field_simp; ring
  rw [hm] at hsq
  have hJpos : 0 < J := hJ₀.trans_le hJ
  have hs2 : 0 < s ^ 2 := by positivity
  calc |a| / (s ^ 2 * J) ≤ M * (G * exp (-(F / 5) * (|μ * s| + κ * s ^ 2) -
          (F / 100) * (κ * s ^ 2 + μ ^ 2 / κ))) / (s ^ 2 * J₀) := by
        gcongr
        exact ha.trans (mul_le_mul_of_nonneg_left hw hM)
    _ ≤ M * (G * (exp (F * Cl ^ 2 / κ - r * dsc) * exp (-(F / (100 * κ)) * μ ^ 2))) /
          (s ^ 2 * J₀) := by
        rw [← exp_add]; gcongr
    _ = M / J₀ * G * exp (F * Cl ^ 2 / κ) * ((s ^ 2)⁻¹ * exp (-(F / (100 * κ)) * μ ^ 2)) *
          exp (-r * dsc) := by
        rw [sub_eq_add_neg, exp_add, show -(r * dsc) = -r * dsc by ring]
        field_simp
    _ ≤ M / J₀ * G * exp (F * Cl ^ 2 / κ) * (9 * Cm ^ 2 + 3 * κ * Cm + 900 * κ * Cm ^ 2 / F) *
          exp (-r * dsc) := by gcongr
    _ = _ := by simp only [sheetConst, G, Cm, r]

/-- **K5c (size) at the ruled slack `ε₁ ≤ 1/20`** (plan owner 20:38Z, far-pair rate `F/52`):
the rate is at least `4F/21 = F/5.25`. -/
theorem sheet_le_slack {F S x κ μ s ε Δ M J₀ J ε₁ Cl dsc a : ℝ} {χ ζ : ℝ → ℝ} (hF : 0 < F)
    (hS : 0 ≤ S) (hκ : 0 < κ) (hζ1 : ∀ t, ζ t ≤ 1) (hε : ε ≤ 1 / 20)
    (hΔ : μ * s + (1 - ε) * κ * s ^ 2 ≤ Δ) (hs : s ≠ 0) (hε₁0 : 0 ≤ ε₁) (hε₁ : ε₁ ≤ 1 / 20)
    (hCl : 0 ≤ Cl) (hdsc : dsc ≤ (1 + ε₁) * (|μ * s| + κ * s ^ 2) + Cl * |s|) (h1 : 1 ≤ dsc)
    (hM : 0 ≤ M) (hJ₀ : 0 < J₀) (hJ : J₀ ≤ J)
    (ha : |a| ≤ M * (ownBendWeightCut F S χ ζ x κ μ * exp (-F * Δ))) :
    |a| / (s ^ 2 * J) ≤ sheetConst F S χ κ M J₀ ε₁ Cl * exp (-(4 * F / 21) * dsc) := by
  refine (sheet_le hF hS hκ hζ1 hε hΔ hs hε₁0 hCl hdsc h1 hM hJ₀ hJ ha).trans ?_
  have hc : 0 ≤ sheetConst F S χ κ M J₀ ε₁ Cl := by
    have : 0 ≤ launchMoment F S χ κ :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity
    unfold sheetConst; positivity
  have hd : 0 ≤ dsc := by linarith
  have hr : 4 * F / 21 ≤ F / (5 * (1 + ε₁)) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hc
  nlinarith [mul_le_mul_of_nonneg_right hr hd]

/-! ## K5c (derivative core): polynomial factors are paid by the spare weight -/

/-- **`dsc ≥ 1` keeps `s` away from `0`, polynomially in `μ`**: if
`1 ≤ dsc ≤ (1+ε₁)(|μ s| + κ s²) + C_l |s|` with `ε₁ ≤ 1`, then
`|s|⁻¹ ≤ 2(1 + 2κ + C_l)(1 + |μ|)`. -/
theorem inv_abs_s_le {κ μ s ε₁ Cl dsc : ℝ} (hκ : 0 < κ) (hε₁0 : 0 ≤ ε₁) (hε₁ : ε₁ ≤ 1)
    (hCl : 0 ≤ Cl) (hdsc : dsc ≤ (1 + ε₁) * (|μ * s| + κ * s ^ 2) + Cl * |s|) (h1 : 1 ≤ dsc) :
    |s|⁻¹ ≤ 2 * (1 + 2 * κ + Cl) * (1 + |μ|) := by
  have hs : s ≠ 0 := by
    rintro rfl; simp at hdsc; linarith
  have hsp : 0 < |s| := abs_pos.2 hs
  have hμ := abs_nonneg μ
  rw [inv_le_iff_one_le_mul₀' hsp]
  rcases le_total 1 |s| with h | h
  · nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * κ + Cl) hμ]
  · have hs2 : κ * s ^ 2 ≤ κ * |s| := by
      have : s ^ 2 ≤ |s| := by rw [← sq_abs]; nlinarith
      exact mul_le_mul_of_nonneg_left this hκ.le
    have habs : |μ * s| = |μ| * |s| := abs_mul μ s
    have hq : 0 ≤ |μ * s| + κ * s ^ 2 := by positivity
    have : 1 ≤ 2 * (|μ| * |s| + κ * |s|) + Cl * |s| := by
      have h3 : (1 + ε₁) * (|μ * s| + κ * s ^ 2) ≤ 2 * (|μ * s| + κ * s ^ 2) := by nlinarith
      rw [habs] at h3; nlinarith
    nlinarith [mul_nonneg hμ hsp.le, mul_nonneg hκ.le hsp.le, mul_nonneg hCl hsp.le,
      mul_nonneg (mul_nonneg hμ hsp.le) (by positivity : (0 : ℝ) ≤ 2 * κ + Cl)]

/-- **A polynomial in `|μ|` is paid by the Gaussian in `μ`**:
`(1 + |μ|)^n e^{-t μ²} ≤ n! e^{1 + 1/(4t)}`. -/
theorem poly_gauss_le {t μ : ℝ} (ht : 0 < t) (n : ℕ) :
    (1 + |μ|) ^ n * exp (-t * μ ^ 2) ≤ n.factorial * exp (1 + 1 / (4 * t)) := by
  have hx : 0 ≤ 1 + |μ| := by positivity
  have h1 : (1 + |μ|) ^ n ≤ n.factorial * exp (1 + |μ|) := by
    have := Real.pow_div_factorial_le_exp (1 + |μ|) hx n
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    rwa [div_le_iff₀ hf, mul_comm] at this
  have h2 : |μ| ≤ t * μ ^ 2 + 1 / (4 * t) := by
    have : 0 ≤ (2 * t * |μ| - 1) ^ 2 / (4 * t) := by positivity
    have e : t * μ ^ 2 + 1 / (4 * t) - |μ| = (2 * t * |μ| - 1) ^ 2 / (4 * t) := by
      field_simp; rw [← sq_abs μ]; ring
    linarith
  calc (1 + |μ|) ^ n * exp (-t * μ ^ 2) ≤ n.factorial * exp (1 + |μ|) * exp (-t * μ ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    _ = n.factorial * exp (1 + |μ| + -t * μ ^ 2) := by rw [mul_assoc, ← exp_add]
    _ ≤ n.factorial * exp (1 + 1 / (4 * t)) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) (by positivity)

/-- **`s²` is paid by the Gaussian in `s`**: `(1 + s²) e^{-b s²} ≤ 1 + 1/b`. -/
theorem sq_gauss_le {b s : ℝ} (hb : 0 < b) : (1 + s ^ 2) * exp (-b * s ^ 2) ≤ 1 + 1 / b := by
  have he : exp (-b * s ^ 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg s])
  have hx : b * s ^ 2 ≤ exp (b * s ^ 2) := by linarith [add_one_le_exp (b * s ^ 2)]
  have h2 : s ^ 2 * exp (-b * s ^ 2) ≤ 1 / b := by
    rw [le_div_iff₀ hb, show -b * s ^ 2 = -(b * s ^ 2) by ring, exp_neg]
    rw [show s ^ 2 * (exp (b * s ^ 2))⁻¹ * b = b * s ^ 2 / exp (b * s ^ 2) by field_simp]
    rw [div_le_one (exp_pos _)]; exact hx
  nlinarith [exp_pos (-b * s ^ 2)]

/-- The constant of the polynomial sheet bound. -/
def derivConst (F S : ℝ) (χ : ℝ → ℝ) (κ M J₀ Cl : ℝ) (n k : ℕ) : ℝ :=
  M / J₀ * (launchMoment F S χ κ / (2 * κ)) * (2 * (1 + 2 * κ + Cl)) ^ k * exp (F * Cl ^ 2 / κ) *
    ((n + k).factorial * exp (1 + 1 / (4 * (F / (100 * κ))))) * (1 + 1 / (F * κ / 30))

/-- **K5c (derivative core), one sheet.** The `z`-derivative of a sheet brings polynomial factors
`(1 + |μ|)^n (1 + s²)` and a density `|s|^{-k}`. Under the hypotheses of `sheet_le` (with
`ε₁ ≤ 1`), `|a| / (|s|^k J) ≤ derivConst · e^{-(F/(6(1+ε₁))) dsc}`: the rate drop `F/5 → F/6` and
the kept `(F/100)(κ s² + μ²/κ)` pay for them (reviewer's D1: `μ²` is paid by the `μ`-Gaussian). -/
theorem poly_sheet_le {F S x κ μ s ε Δ M J₀ J ε₁ Cl dsc a : ℝ} {χ ζ : ℝ → ℝ} (n k : ℕ)
    (hF : 0 < F) (hS : 0 ≤ S) (hκ : 0 < κ) (hζ1 : ∀ t, ζ t ≤ 1) (hε : ε ≤ 1 / 20)
    (hΔ : μ * s + (1 - ε) * κ * s ^ 2 ≤ Δ) (hε₁0 : 0 ≤ ε₁) (hε₁ : ε₁ ≤ 1) (hCl : 0 ≤ Cl)
    (hdsc : dsc ≤ (1 + ε₁) * (|μ * s| + κ * s ^ 2) + Cl * |s|) (h1 : 1 ≤ dsc) (hM : 0 ≤ M)
    (hJ₀ : 0 < J₀) (hJ : J₀ ≤ J)
    (ha : |a| ≤ M * ((1 + |μ|) ^ n * (1 + s ^ 2)) *
      (ownBendWeightCut F S χ ζ x κ μ * exp (-F * Δ))) :
    |a| / (|s| ^ k * J) ≤ derivConst F S χ κ M J₀ Cl n k * exp (-(F / (6 * (1 + ε₁))) * dsc) := by
  have hs : s ≠ 0 := by rintro rfl; simp at hdsc; linarith
  set G := launchMoment F S χ κ / (2 * κ)
  set r := F / (6 * (1 + ε₁)) with hr
  set B := 2 * (1 + 2 * κ + Cl)
  set P := |μ * s| + κ * s ^ 2
  have hG : 0 ≤ G := by
    have : 0 ≤ launchMoment F S χ κ :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity
    positivity
  have hr0 : 0 ≤ r := by positivity
  have hrF : r ≤ F / 5 := by
    rw [hr]; exact div_le_div_of_nonneg_left hF.le (by norm_num) (by nlinarith)
  have hw := weight_conj_le (x := x) (μ := μ) (s := s) hF.le hS hκ hζ1 hε hΔ (χ := χ)
  have hinv := inv_abs_s_le hκ hε₁0 hε₁ hCl hdsc h1
  have hsp : 0 < |s| := abs_pos.2 hs
  have hsk : (|s| ^ k)⁻¹ ≤ B ^ k * (1 + |μ|) ^ k := by
    rw [← inv_pow, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hinv k
  -- the exponent
  have hlin := quad_absorb_linear (L := r * Cl) (s := s) hF hκ
  have hL : 25 * (r * Cl) ^ 2 / (F * κ) ≤ F * Cl ^ 2 / κ := by
    rw [div_le_div_iff₀ (by positivity) hκ]
    have : r ^ 2 ≤ (F / 5) ^ 2 := pow_le_pow_left₀ hr0 hrF 2
    nlinarith [sq_nonneg Cl, mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ Cl ^ 2 * κ)]
  have hd : r * dsc ≤ (F / 6) * P + r * Cl * |s| := by
    have h6 : r * (1 + ε₁) = F / 6 := by rw [hr]; field_simp
    have := mul_le_mul_of_nonneg_left hdsc hr0
    have e : r * ((1 + ε₁) * (|μ * s| + κ * s ^ 2) + Cl * |s|) =
        r * (1 + ε₁) * (|μ * s| + κ * s ^ 2) + r * Cl * |s| := by ring
    rw [e, h6] at this; exact this
  have hP : κ * s ^ 2 ≤ P := by simp only [P]; linarith [abs_nonneg (μ * s)]
  have hexp : -(F / 5) * P - (F / 100) * (κ * s ^ 2 + μ ^ 2 / κ) ≤
      (F * Cl ^ 2 / κ - r * dsc) + (-(F / (100 * κ)) * μ ^ 2) + (-(F * κ / 30) * s ^ 2) := by
    have : (F / 100) * (μ ^ 2 / κ) = (F / (100 * κ)) * μ ^ 2 := by field_simp
    have h30 : (F * κ / 30) * s ^ 2 ≤ (F / 30) * P := by
      have := mul_le_mul_of_nonneg_left hP (by positivity : (0 : ℝ) ≤ F / 30)
      linarith [show (F * κ / 30) * s ^ 2 = (F / 30) * (κ * s ^ 2) by ring]
    nlinarith
  have hμ := poly_gauss_le (t := F / (100 * κ)) (μ := μ) (by positivity) (n + k)
  have hsq := sq_gauss_le (b := F * κ / 30) (s := s) (by positivity)
  have hJpos : 0 < J := hJ₀.trans_le hJ
  have hpoly : 0 ≤ (1 + |μ|) ^ n * (1 + s ^ 2) := by positivity
  calc |a| / (|s| ^ k * J)
      ≤ M * ((1 + |μ|) ^ n * (1 + s ^ 2)) * (G * exp (-(F / 5) * P -
          (F / 100) * (κ * s ^ 2 + μ ^ 2 / κ))) / (|s| ^ k * J₀) := by
        gcongr
        exact ha.trans (mul_le_mul_of_nonneg_left hw (by positivity))
    _ ≤ M * ((1 + |μ|) ^ n * (1 + s ^ 2)) * (G * (exp (F * Cl ^ 2 / κ - r * dsc) *
          exp (-(F / (100 * κ)) * μ ^ 2) * exp (-(F * κ / 30) * s ^ 2))) / (|s| ^ k * J₀) := by
        rw [← exp_add, ← exp_add]; gcongr
    _ = M / J₀ * G * exp (F * Cl ^ 2 / κ) * (|s| ^ k)⁻¹ *
          ((1 + |μ|) ^ n * exp (-(F / (100 * κ)) * μ ^ 2)) *
          ((1 + s ^ 2) * exp (-(F * κ / 30) * s ^ 2)) * exp (-r * dsc) := by
        rw [sub_eq_add_neg, exp_add, show -(r * dsc) = -r * dsc by ring]
        field_simp
    _ ≤ M / J₀ * G * exp (F * Cl ^ 2 / κ) * (B ^ k * (1 + |μ|) ^ k) *
          ((1 + |μ|) ^ n * exp (-(F / (100 * κ)) * μ ^ 2)) *
          ((1 + s ^ 2) * exp (-(F * κ / 30) * s ^ 2)) * exp (-r * dsc) := by gcongr
    _ = M / J₀ * G * exp (F * Cl ^ 2 / κ) * B ^ k *
          ((1 + |μ|) ^ (n + k) * exp (-(F / (100 * κ)) * μ ^ 2)) *
          ((1 + s ^ 2) * exp (-(F * κ / 30) * s ^ 2)) * exp (-r * dsc) := by
        rw [pow_add]; ring
    _ ≤ M / J₀ * G * exp (F * Cl ^ 2 / κ) * B ^ k *
          ((n + k).factorial * exp (1 + 1 / (4 * (F / (100 * κ))))) *
          (1 + 1 / (F * κ / 30)) * exp (-r * dsc) := by gcongr
    _ = _ := by simp only [derivConst, G, B, r]; ring

/-- **K5c (size), both sheets of `launchKernel`.** If each sheet's amplitude, divided by the
launch density's `s² J` (`s = cylS(D⁻¹ ψ y)`, `J = |d₀ d₁ d₂| |det e′(ψ y)|`), is at most `B`, then
`|launchKernel d e ψ A y| ≤ 2B`. Feed each sheet from `sheet_le`. -/
theorem launchKernel_abs_le {d : Fin 3 → ℝ} {e ψz : E3 → E3} {A : ℝ × ℝ × ℝ → ℝ} {y : E3}
    {B : ℝ}
    (h₁ : |A (launchCoord d ψz y)| / (cylS (diagLin (dinv d) (ψz y)) ^ 2 *
      (|d 0 * d 1 * d 2| * |(fderiv ℝ e (ψz y)).det|)) ≤ B)
    (h₂ : |A (flipS (launchCoord d (fun y => -ψz y) y))| /
      (cylS (diagLin (dinv d) (ψz y)) ^ 2 * (|d 0 * d 1 * d 2| * |(fderiv ℝ e (ψz y)).det|)) ≤ B) :
    |launchKernel d e ψz A y| ≤ 2 * B := by
  set D := cylS (diagLin (dinv d) (ψz y)) ^ 2 * (|d 0 * d 1 * d 2| * |(fderiv ℝ e (ψz y)).det|)
  have hdens : launchDens d e ψz y = D⁻¹ := by
    simp only [launchDens, D, mul_assoc]
  have hD : 0 ≤ D := by positivity
  rw [launchKernel, hdens, abs_mul, abs_inv, abs_of_nonneg hD]
  calc D⁻¹ * |A (launchCoord d ψz y) + A (flipS (launchCoord d (fun y => -ψz y) y))|
      ≤ D⁻¹ * (|A (launchCoord d ψz y)| + |A (flipS (launchCoord d (fun y => -ψz y) y))|) := by
        gcongr; exact abs_add_le _ _
    _ = |A (launchCoord d ψz y)| / D + |A (flipS (launchCoord d (fun y => -ψz y) y))| / D := by
        rw [div_eq_inv_mul, div_eq_inv_mul, mul_add]
    _ ≤ B + B := add_le_add h₁ h₂
    _ = 2 * B := by ring

/-! ## K5c (derivative): the `z`-derivative of one sheet and of both sheets -/

/-- The ruled slack (plan owner 21:01Z): `0 ≤ ε₁ ≤ 1/20`, at the far-pair rate `F/52`. -/
def SlackRuled (ε₁ : ℝ) : Prop := 0 ≤ ε₁ ∧ ε₁ ≤ 1 / 20

/-- The constant of the derivative bound of one sheet. -/
def sheetDerivConst (F S : ℝ) (χ : ℝ → ℝ) (κ M J₀ Cl Cs CJ : ℝ) (n : ℕ) : ℝ :=
  derivConst F S χ κ M J₀ Cl n 2 + 2 * Cs * derivConst F S χ κ M J₀ Cl 0 3 +
    CJ / J₀ * derivConst F S χ κ M J₀ Cl 0 2

/-- **The derivative of a quotient `a / (s² J)`, in norm.** For `a, s, J : E → ℝ` differentiable at
`z` with `s z ≠ 0`, `J z > 0`, the quotient has a derivative `g'` with
`‖g'‖ ≤ ‖a'‖ / (|s|² J) + 2 ‖s'‖ |a| / (|s|³ J) + ‖J'‖ |a| / (|s|² J²)`. -/
theorem hasFDerivAt_sheet_quot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a s J : E → ℝ} {a' s' J' : E →L[ℝ] ℝ} {z : E} (ha : HasFDerivAt a a' z)
    (hs : HasFDerivAt s s' z) (hJ : HasFDerivAt J J' z) (hs0 : s z ≠ 0) (hJ0 : 0 < J z) :
    ∃ g' : E →L[ℝ] ℝ, HasFDerivAt (fun w => a w / (s w ^ 2 * J w)) g' z ∧
      ‖g'‖ ≤ ‖a'‖ / (|s z| ^ 2 * J z) + 2 * ‖s'‖ * (|a z| / (|s z| ^ 3 * J z)) +
        ‖J'‖ * |a z| / (|s z| ^ 2 * J z ^ 2) := by
  set D : E → ℝ := fun w => s w * s w * J w with hDdef
  have hD : HasFDerivAt D ((s z * s z) • J' + J z • (s z • s' + s z • s')) z :=
    (hs.mul hs).mul hJ
  have hsp : 0 < |s z| := abs_pos.2 hs0
  have hDz : D z = |s z| ^ 2 * J z := by simp only [D, sq_abs]; ring
  have hDpos : 0 < D z := by rw [hDz]; positivity
  have hinv : HasFDerivAt (fun w => (D w)⁻¹) ((-(D z ^ 2)⁻¹) • ((s z * s z) • J' +
      J z • (s z • s' + s z • s'))) z :=
    (hasDerivAt_inv hDpos.ne').comp_hasFDerivAt z hD
  refine ⟨a z • ((-(D z ^ 2)⁻¹) • ((s z * s z) • J' + J z • (s z • s' + s z • s'))) +
    (D z)⁻¹ • a', ?_, ?_⟩
  · have := ha.mul hinv
    convert this using 1
    funext w; simp only [D, Pi.mul_apply, div_eq_mul_inv, sq]
  · have hn1 : ‖(s z * s z) • J' + J z • (s z • s' + s z • s')‖ ≤
        |s z| ^ 2 * ‖J'‖ + J z * (2 * |s z| * ‖s'‖) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs, abs_mul, ← sq]
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hJ0]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hJ0.le
        rw [norm_smul, Real.norm_eq_abs]; linarith
    have hstep : ‖a z • ((-(D z ^ 2)⁻¹) • ((s z * s z) • J' + J z • (s z • s' + s z • s'))) +
        (D z)⁻¹ • a'‖ ≤ |a z| * ((D z ^ 2)⁻¹ * (|s z| ^ 2 * ‖J'‖ + J z * (2 * |s z| * ‖s'‖))) +
          (D z)⁻¹ * ‖a'‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
          abs_of_pos (by positivity : 0 < (D z ^ 2)⁻¹)]
        gcongr
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hDpos)]
    refine hstep.trans (le_of_eq ?_)
    rw [hDz]; field_simp; ring

/-- **K5c (derivative), one sheet.** A sheet `a / (s² J)` whose amplitude, scale and Jacobian
factor are differentiable in the base point `z`, with `|a z| ≤ M W′ e^{-F Δ}`,
`‖a'‖ ≤ M (1+|μ|)^n (1+s²) W′ e^{-F Δ}` (reviewer D1: `μ²` and `F`-factors go into `n` and `M`),
`‖s'‖ ≤ C_s`, `‖J'‖ ≤ C_J` and `J ≥ J₀ > 0`, on a launch with the curve-shape inputs of
`poly_sheet_le`, has a derivative of norm at most `sheetDerivConst · e^{-(F/(6(1+ε₁))) dsc}`. -/
theorem sheet_hasFDerivAt_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a s J : E → ℝ} {a' s' J' : E →L[ℝ] ℝ} {z : E}
    {F S x κ μ ε Δ M J₀ ε₁ Cl dsc Cs CJ : ℝ} {χ ζ : ℝ → ℝ} (n : ℕ)
    (ha : HasFDerivAt a a' z) (hs : HasFDerivAt s s' z) (hJd : HasFDerivAt J J' z)
    (hF : 0 < F) (hS : 0 ≤ S) (hκ : 0 < κ) (hζ1 : ∀ t, ζ t ≤ 1) (hε : ε ≤ 1 / 20)
    (hΔ : μ * s z + (1 - ε) * κ * s z ^ 2 ≤ Δ) (hε₁0 : 0 ≤ ε₁) (hε₁ : ε₁ ≤ 1) (hCl : 0 ≤ Cl)
    (hdsc : dsc ≤ (1 + ε₁) * (|μ * s z| + κ * s z ^ 2) + Cl * |s z|) (h1 : 1 ≤ dsc) (hM : 0 ≤ M)
    (hJ₀ : 0 < J₀) (hJ : J₀ ≤ J z) (hs' : ‖s'‖ ≤ Cs) (hJ' : ‖J'‖ ≤ CJ)
    (ha0 : |a z| ≤ M * (ownBendWeightCut F S χ ζ x κ μ * exp (-F * Δ)))
    (ha1 : ‖a'‖ ≤ M * ((1 + |μ|) ^ n * (1 + s z ^ 2)) *
      (ownBendWeightCut F S χ ζ x κ μ * exp (-F * Δ))) :
    ∃ g' : E →L[ℝ] ℝ, HasFDerivAt (fun w => a w / (s w ^ 2 * J w)) g' z ∧
      ‖g'‖ ≤ sheetDerivConst F S χ κ M J₀ Cl Cs CJ n * exp (-(F / (6 * (1 + ε₁))) * dsc) := by
  have hs0 : s z ≠ 0 := by
    rintro h; rw [h] at hdsc; simp at hdsc; linarith
  have hJpos : 0 < J z := hJ₀.trans_le hJ
  obtain ⟨g', hg, hgn⟩ := hasFDerivAt_sheet_quot ha hs hJd hs0 hJpos
  refine ⟨g', hg, hgn.trans ?_⟩
  set W := ownBendWeightCut F S χ ζ x κ μ * exp (-F * Δ)
  set r := exp (-(F / (6 * (1 + ε₁))) * dsc)
  have hMW : 0 ≤ M * W := (abs_nonneg _).trans ha0
  -- `|a|` in the polynomial shape with `n = 0`
  have ha0' : |a z| ≤ M * ((1 + |μ|) ^ 0 * (1 + s z ^ 2)) * W := by
    have : M * W ≤ M * ((1 + |μ|) ^ 0 * (1 + s z ^ 2)) * W := by
      have h : M * ((1 + |μ|) ^ 0 * (1 + s z ^ 2)) * W = (1 + s z ^ 2) * (M * W) := by ring
      rw [h]; nlinarith [sq_nonneg (s z)]
    exact ha0.trans this
  have hA := poly_sheet_le (a := ‖a'‖) (J := J z) n 2 hF hS hκ hζ1 hε hΔ hε₁0 hε₁ hCl hdsc h1
    hM hJ₀ hJ (by rw [abs_norm]; exact ha1)
  have hB := poly_sheet_le (a := a z) (J := J z) 0 3 hF hS hκ hζ1 hε hΔ hε₁0 hε₁ hCl hdsc h1
    hM hJ₀ hJ ha0'
  have hC := poly_sheet_le (a := a z) (J := J z) 0 2 hF hS hκ hζ1 hε hΔ hε₁0 hε₁ hCl hdsc h1
    hM hJ₀ hJ ha0'
  have hsp : 0 < |s z| := abs_pos.2 hs0
  have hCJ : 0 ≤ CJ := (norm_nonneg _).trans hJ'
  have hCs : 0 ≤ Cs := (norm_nonneg _).trans hs'
  have hJterm : ‖J'‖ * |a z| / (|s z| ^ 2 * J z ^ 2) ≤ CJ / J₀ * (|a z| / (|s z| ^ 2 * J z)) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : ‖J'‖ * J₀ ≤ CJ * J z := mul_le_mul hJ' hJ hJ₀.le hCJ
    have hp : 0 ≤ |a z| * (|s z| ^ 2 * J z) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h2 hp]
  calc ‖a'‖ / (|s z| ^ 2 * J z) + 2 * ‖s'‖ * (|a z| / (|s z| ^ 3 * J z)) +
        ‖J'‖ * |a z| / (|s z| ^ 2 * J z ^ 2)
      ≤ derivConst F S χ κ M J₀ Cl n 2 * r + 2 * Cs * (derivConst F S χ κ M J₀ Cl 0 3 * r) +
        CJ / J₀ * (derivConst F S χ κ M J₀ Cl 0 2 * r) := by
        rw [abs_norm] at hA
        refine add_le_add (add_le_add hA ?_) ?_
        · exact mul_le_mul (by linarith) hB (by positivity) (by positivity)
        · exact hJterm.trans (mul_le_mul_of_nonneg_left hC (by positivity))
    _ = _ := by simp only [sheetDerivConst]; ring

/-- **K5c (derivative) at the ruled slack**: with `SlackRuled ε₁` the rate is at least `2F/13`,
which is `8 · F/52` (`K5d` keeps `dsc ≥ dscB/4` and halves the rate for `e^{-c|Δ|}`). -/
theorem sheet_hasFDerivAt_le_ruled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a s J : E → ℝ} {a' s' J' : E →L[ℝ] ℝ} {z : E}
    {F S x κ μ ε Δ M J₀ ε₁ Cl dsc Cs CJ : ℝ} {χ ζ : ℝ → ℝ} (n : ℕ)
    (ha : HasFDerivAt a a' z) (hs : HasFDerivAt s s' z) (hJd : HasFDerivAt J J' z)
    (hF : 0 < F) (hS : 0 ≤ S) (hκ : 0 < κ) (hζ1 : ∀ t, ζ t ≤ 1) (hε : ε ≤ 1 / 20)
    (hΔ : μ * s z + (1 - ε) * κ * s z ^ 2 ≤ Δ) (hε₁ : SlackRuled ε₁) (hCl : 0 ≤ Cl)
    (hdsc : dsc ≤ (1 + ε₁) * (|μ * s z| + κ * s z ^ 2) + Cl * |s z|) (h1 : 1 ≤ dsc) (hM : 0 ≤ M)
    (hJ₀ : 0 < J₀) (hJ : J₀ ≤ J z) (hs' : ‖s'‖ ≤ Cs) (hJ' : ‖J'‖ ≤ CJ)
    (ha0 : |a z| ≤ M * (ownBendWeightCut F S χ ζ x κ μ * exp (-F * Δ)))
    (ha1 : ‖a'‖ ≤ M * ((1 + |μ|) ^ n * (1 + s z ^ 2)) *
      (ownBendWeightCut F S χ ζ x κ μ * exp (-F * Δ))) :
    ∃ g' : E →L[ℝ] ℝ, HasFDerivAt (fun w => a w / (s w ^ 2 * J w)) g' z ∧
      ‖g'‖ ≤ sheetDerivConst F S χ κ M J₀ Cl Cs CJ n * exp (-(2 * F / 13) * dsc) := by
  obtain ⟨g', hg, hgn⟩ := sheet_hasFDerivAt_le n ha hs hJd hF hS hκ hζ1 hε hΔ hε₁.1
    (hε₁.2.trans (by norm_num)) hCl hdsc h1 hM hJ₀ hJ hs' hJ' ha0 ha1
  refine ⟨g', hg, hgn.trans ?_⟩
  have hc : 0 ≤ sheetDerivConst F S χ κ M J₀ Cl Cs CJ n :=
    (mul_nonneg_iff_of_pos_right (exp_pos _)).1 ((norm_nonneg g').trans hgn)
  have hd : 0 ≤ dsc := by linarith
  have hr : 2 * F / 13 ≤ F / (6 * (1 + ε₁)) := by
    rw [le_div_iff₀ (by linarith [hε₁.1])]; nlinarith [hε₁.2]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hc
  nlinarith [mul_le_mul_of_nonneg_right hr hd]

/-- **K5c (derivative), both sheets.** The near kernel is the sum of its two sheets
`a₁/(s² J) + a₂/(s² J)` (`launchKernel` with `s² J` the inverse of `launchDens`); if each sheet has
a derivative bounded by `B`, the sum has one bounded by `2B`. -/
theorem twoSheet_hasFDerivAt_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g₁ g₂ : E → ℝ} {z : E} {B : ℝ}
    (h₁ : ∃ g' : E →L[ℝ] ℝ, HasFDerivAt g₁ g' z ∧ ‖g'‖ ≤ B)
    (h₂ : ∃ g' : E →L[ℝ] ℝ, HasFDerivAt g₂ g' z ∧ ‖g'‖ ≤ B) :
    ∃ g' : E →L[ℝ] ℝ, HasFDerivAt (fun w => g₁ w + g₂ w) g' z ∧ ‖g'‖ ≤ 2 * B := by
  obtain ⟨a, ha, han⟩ := h₁
  obtain ⟨b, hb, hbn⟩ := h₂
  exact ⟨a + b, ha.add hb, (norm_add_le _ _).trans (by linarith)⟩

/-- **Control: the Gaussian `e^{-F μ²/(4κ)}` gives no decay.** For `F > 0`, `κ > 0` there are no
`A` and `c > 0` with `e^{-F(μ s + κ s²)} e^{-F μ²/(4κ)} ≤ A e^{-c |μ s + κ s²|}` for all `μ, s`:
along `μ = -2κ s` the left side is `1` and `|μ s + κ s²| = κ s²`. -/
theorem quarter_gaussian_no_decay {F κ : ℝ} (hκ : 0 < κ) :
    ¬ ∃ A c : ℝ, 0 < c ∧ ∀ μ s : ℝ,
      exp (-F * (μ * s + κ * s ^ 2)) * exp (-F * μ ^ 2 / (4 * κ)) ≤
        A * exp (-c * |μ * s + κ * s ^ 2|) := by
  rintro ⟨A, c, hc, h⟩
  have hline : ∀ s : ℝ, 1 ≤ A * exp (-c * (κ * s ^ 2)) := by
    intro s
    have h1 := h (-2 * κ * s) s
    have e1 : (-2 * κ * s) * s + κ * s ^ 2 = -(κ * s ^ 2) := by ring
    have e2 : -F * (-(κ * s ^ 2)) + -F * (-2 * κ * s) ^ 2 / (4 * κ) = 0 := by
      field_simp; ring
    rw [e1, ← exp_add, e2, exp_zero, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ κ * s ^ 2)] at h1
    exact h1
  -- `A > 0` from `s = 0`, then the right side tends to `0`.
  have hA : 0 < A := by
    have := hline 0; simp at this; linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, log A < c * (κ * s ^ 2) := by
    refine ⟨Real.sqrt ((|log A| + 1) / (c * κ)), ?_⟩
    have hcκ : 0 < c * κ := mul_pos hc hκ
    rw [sq_sqrt (by positivity)]
    have : c * (κ * ((|log A| + 1) / (c * κ))) = |log A| + 1 := by field_simp
    rw [this]; linarith [le_abs_self (log A)]
  have h2 := hline s
  have : A * exp (-c * (κ * s ^ 2)) < 1 := by
    rw [← exp_log hA, ← exp_add, ← exp_zero]; exact exp_lt_exp.2 (by linarith)
  linarith

end MathlibExt.Analysis.Scattering.NormalKernelFarDecay3D
