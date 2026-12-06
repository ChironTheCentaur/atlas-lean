/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cohen's bet-hedging germination: dormancy is favored if and only if `s E[1/Y] > 1`

In Cohen's (1966) seed-bank model, the long-run growth rate as a function of the germination
fraction `H ∈ [0, 1]` is `ρ(H) = E[log(H Y + (1 - H) s)]`, where `0 < s < 1` is dormant seed
survival and `Y > 0` is random yield. This module proves:

* `full_germination_optimal_iff`: full germination `H = 1` maximizes `ρ` on `[0, 1]` iff
  `s E[1/Y] ≤ 1`.
* `growthRate_strictConcaveOn`: `ρ` is strictly concave on `[0, 1]` unless `Y = s` a.s.

Sources: D. Cohen, "Optimizing reproduction in a randomly varying environment", Journal of
Theoretical Biology 12 (1966) 119–129, doi:10.1016/0022-5193(66)90188-3.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.CohenBetHedgingWanted

open MeasureTheory Filter Topology

/-- **Long-run growth rate.** The long-run growth rate `ρ(H) = E[log(H Y + (1 - H) s)]` of the seed
bank with germination fraction `H`, dormant survival `s` and random yield `Y`. -/
noncomputable def growthRate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ)
    (s H : ℝ) : ℝ :=
  ∫ ω, Real.log (H * Y ω + (1 - H) * s) ∂μ

private lemma convexComb_pos {s H y : ℝ} (hs₀ : 0 < s) (hy : 0 < y) (hH₀ : 0 ≤ H) (hH₁ : H ≤ 1) :
    0 < H * y + (1 - H) * s := by
  by_cases hH : H = 0
  · subst hH; simpa using hs₀
  · have hHpos : 0 < H := lt_of_le_of_ne hH₀ (Ne.symm hH)
    have h1 : 0 < H * y := mul_pos hHpos hy
    have h2 : 0 ≤ (1 - H) * s := mul_nonneg (sub_nonneg.mpr hH₁) hs₀.le
    linarith

private lemma integrable_log_convexComb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {s H : ℝ} (hs₀ : 0 < s) (hH₀ : 0 ≤ H) (hH₁ : H ≤ 1)
    {Y : Ω → ℝ} (hY : Measurable Y) (hpos : ∀ ω, 0 < Y ω)
    (hlog : Integrable (fun ω => Real.log (Y ω)) μ) :
    Integrable (fun ω => Real.log (H * Y ω + (1 - H) * s)) μ := by
  have hmeas : AEStronglyMeasurable (fun ω => Real.log (H * Y ω + (1 - H) * s)) μ :=
    (((measurable_const.mul hY).add measurable_const).log).aestronglyMeasurable
  have hbound_int : Integrable (fun ω => |Real.log (Y ω)| + |Real.log s|) μ :=
    hlog.abs.add (integrable_const |Real.log s|)
  refine hbound_int.mono' hmeas (Filter.Eventually.of_forall fun ω => ?_)
  have hZpos : 0 < H * Y ω + (1 - H) * s := convexComb_pos hs₀ (hpos ω) hH₀ hH₁
  have hmin_pos : 0 < min (Y ω) s := lt_min (hpos ω) hs₀
  have hmin_le : min (Y ω) s ≤ H * Y ω + (1 - H) * s := by
    have h1 : H * min (Y ω) s ≤ H * Y ω := mul_le_mul_of_nonneg_left (min_le_left _ _) hH₀
    have h2 : (1 - H) * min (Y ω) s ≤ (1 - H) * s :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hH₁)
    linarith
  have hle_max : H * Y ω + (1 - H) * s ≤ max (Y ω) s := by
    have h1 : H * Y ω ≤ H * max (Y ω) s := mul_le_mul_of_nonneg_left (le_max_left _ _) hH₀
    have h2 : (1 - H) * s ≤ (1 - H) * max (Y ω) s :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr hH₁)
    linarith
  have hlog_lo : min (Real.log (Y ω)) (Real.log s) ≤ Real.log (H * Y ω + (1 - H) * s) := by
    rcases le_total (Y ω) s with hYs | hsY
    · calc min (Real.log (Y ω)) (Real.log s) ≤ Real.log (Y ω) := min_le_left _ _
        _ = Real.log (min (Y ω) s) := by rw [min_eq_left hYs]
        _ ≤ Real.log (H * Y ω + (1 - H) * s) := Real.log_le_log hmin_pos hmin_le
    · calc min (Real.log (Y ω)) (Real.log s) ≤ Real.log s := min_le_right _ _
        _ = Real.log (min (Y ω) s) := by rw [min_eq_right hsY]
        _ ≤ Real.log (H * Y ω + (1 - H) * s) := Real.log_le_log hmin_pos hmin_le
  have hlog_hi : Real.log (H * Y ω + (1 - H) * s) ≤ max (Real.log (Y ω)) (Real.log s) := by
    rcases le_total (Y ω) s with hYs | hsY
    · calc Real.log (H * Y ω + (1 - H) * s)
          ≤ Real.log (max (Y ω) s) := Real.log_le_log hZpos hle_max
        _ = Real.log s := by rw [max_eq_right hYs]
        _ ≤ max (Real.log (Y ω)) (Real.log s) := le_max_right _ _
    · calc Real.log (H * Y ω + (1 - H) * s)
          ≤ Real.log (max (Y ω) s) := Real.log_le_log hZpos hle_max
        _ = Real.log (Y ω) := by rw [max_eq_left hsY]
        _ ≤ max (Real.log (Y ω)) (Real.log s) := le_max_left _ _
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have : -(|Real.log (Y ω)| + |Real.log s|) ≤ min (Real.log (Y ω)) (Real.log s) :=
      le_min (by linarith [neg_abs_le (Real.log (Y ω)), abs_nonneg (Real.log s)])
        (by linarith [neg_abs_le (Real.log s), abs_nonneg (Real.log (Y ω))])
    linarith
  · have : max (Real.log (Y ω)) (Real.log s) ≤ |Real.log (Y ω)| + |Real.log s| :=
      max_le (by linarith [le_abs_self (Real.log (Y ω)), abs_nonneg (Real.log s)])
        (by linarith [le_abs_self (Real.log s), abs_nonneg (Real.log (Y ω))])
    linarith

/-- **Germination optimality criterion.** Let `μ` be a probability measure, `0 < s < 1`, and `Y` a
measurable yield with `Y > 0` everywhere such that `log Y` and `1 / Y` are integrable. Then full
germination maximizes the long-run growth rate, i.e. `ρ(H) ≤ ρ(1)` for every `H ∈ [0, 1]`, if and
only if `s E[1/Y] ≤ 1`. Equivalently, some germination fraction `H < 1` does strictly better than
`H = 1` if and only if `s E[1/Y] > 1`. This exact criterion is derived directly from the left
derivative `1 - s E[1/Y]` of the concave function `ρ(H) = E[log(H Y + (1 - H) s)]` at `H = 1` in
Cohen's seed-bank model.

Source: Model provenance — D. Cohen, "Optimizing reproduction in a randomly varying environment",
J. Theor. Biol. 12 (1966) 119–129, doi:10.1016/0022-5193(66)90188-3; criterion derived from the
left derivative at `H = 1`. -/
public theorem full_germination_optimal_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : ℝ) (hs₀ : 0 < s) (hs₁ : s < 1) (Y : Ω → ℝ)
    (hY : Measurable Y) (hpos : ∀ ω, 0 < Y ω) (hlog : Integrable (fun ω => Real.log (Y ω)) μ)
    (hinv : Integrable (fun ω => (Y ω)⁻¹) μ) :
    (∀ H : ℝ, 0 ≤ H → H ≤ 1 → growthRate μ Y s H ≤ growthRate μ Y s 1) ↔
      s * ∫ ω, (Y ω)⁻¹ ∂μ ≤ 1 := by
  have _ := hs₁
  have hrho1 : growthRate μ Y s 1 = ∫ ω, Real.log (Y ω) ∂μ := by
    simp only [growthRate, one_mul, sub_self, zero_mul, add_zero]
  constructor
  · intro hopt
    let ε : ℕ → ℝ := fun n => ((n : ℝ) + 2)⁻¹
    have hε_pos : ∀ n, 0 < ε n := fun n => inv_pos.mpr (by positivity)
    have hε_le : ∀ n, ε n ≤ 1 / 2 := fun n => by
      dsimp only [ε]
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hε_lim : Tendsto ε atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    let F : ℕ → Ω → ℝ := fun n ω => Real.log (1 + ε n * (s * (Y ω)⁻¹ - 1)) / ε n
    have hF_eq : ∀ n ω,
        F n ω = (Real.log ((1 - ε n) * Y ω + (1 - (1 - ε n)) * s) - Real.log (Y ω)) / ε n := by
      intro n ω
      dsimp only [F]
      congr 1
      have hratio :
          1 + ε n * (s * (Y ω)⁻¹ - 1) =
            ((1 - ε n) * Y ω + (1 - (1 - ε n)) * s) / Y ω := by
        rw [eq_div_iff (hpos ω).ne']
        have hYinv : (Y ω)⁻¹ * Y ω = 1 := inv_mul_cancel₀ (hpos ω).ne'
        calc (1 + ε n * (s * (Y ω)⁻¹ - 1)) * Y ω
            = (1 - ε n) * Y ω + ε n * s * ((Y ω)⁻¹ * Y ω) := by ring
          _ = (1 - ε n) * Y ω + ε n * s * 1 := by rw [hYinv]
          _ = (1 - ε n) * Y ω + (1 - (1 - ε n)) * s := by ring
      have hZpos : 0 < (1 - ε n) * Y ω + (1 - (1 - ε n)) * s :=
        convexComb_pos hs₀ (hpos ω) (by linarith [hε_le n]) (by linarith [hε_pos n])
      rw [hratio, Real.log_div hZpos.ne' (hpos ω).ne']
    have hF_int_le : ∀ n, ∫ ω, F n ω ∂μ ≤ 0 := fun n => by
      have hH0 : 0 ≤ 1 - ε n := by linarith [hε_le n]
      have hH1 : 1 - ε n ≤ 1 := by linarith [hε_pos n]
      have hZ_int := integrable_log_convexComb μ hs₀ hH0 hH1 hY hpos hlog
      have hsub : ∫ ω, F n ω ∂μ = (growthRate μ Y s (1 - ε n) - growthRate μ Y s 1) / ε n := by
        simp_rw [hF_eq n]
        rw [integral_div, integral_sub hZ_int hlog, growthRate, hrho1]
      rw [hsub]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hopt (1 - ε n) hH0 hH1)) (hε_pos n).le
    have hF_meas : ∀ n, AEStronglyMeasurable (F n) μ := fun n =>
      ((measurable_const.add
        (measurable_const.mul ((measurable_const.mul hY.inv).sub measurable_const))).log.div_const
          (ε n)).aestronglyMeasurable
    let bound : Ω → ℝ := fun ω => s * (Y ω)⁻¹ + 2
    have hbound_int : Integrable bound μ := (hinv.const_mul s).add (integrable_const 2)
    have hF_bound : ∀ n, ∀ᵐ ω ∂μ, ‖F n ω‖ ≤ bound ω := fun n =>
      Filter.Eventually.of_forall fun ω => by
        let a : ℝ := s * (Y ω)⁻¹ - 1
        have ha_gt : -1 < a := by
          have : 0 < s * (Y ω)⁻¹ := mul_pos hs₀ (inv_pos.mpr (hpos ω))
          dsimp only [a]; linarith
        have hu_ge : 1 / 2 ≤ 1 + ε n * a := by
          have h1 : 1 + ε n * a = (1 - ε n) + ε n * (s * (Y ω)⁻¹) := by dsimp only [a]; ring
          have h2 : 0 < ε n * (s * (Y ω)⁻¹) :=
            mul_pos (hε_pos n) (mul_pos hs₀ (inv_pos.mpr (hpos ω)))
          linarith [hε_le n]
        have hu_pos : 0 < 1 + ε n * a := by linarith
        have hhi : F n ω ≤ a := by
          dsimp only [F]
          have hlog_le : Real.log (1 + ε n * a) ≤ ε n * a := by
            simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos hu_pos
          calc Real.log (1 + ε n * a) / ε n ≤ (ε n * a) / ε n :=
                div_le_div_of_nonneg_right hlog_le (hε_pos n).le
            _ = a := mul_div_cancel_left₀ a (hε_pos n).ne'
        have hlo : -2 ≤ F n ω := by
          dsimp only [F]
          have hinv_le : -Real.log (1 + ε n * a) ≤ (1 + ε n * a)⁻¹ - 1 := by
            rw [← Real.log_inv]
            exact Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
          have hrew : 1 - (1 + ε n * a)⁻¹ = ε n * a / (1 + ε n * a) := by
            rw [eq_div_iff hu_pos.ne', sub_mul, inv_mul_cancel₀ hu_pos.ne']
            ring
          have hge_div : a / (1 + ε n * a) ≤ Real.log (1 + ε n * a) / ε n := by
            have hlog_ge : ε n * a / (1 + ε n * a) ≤ Real.log (1 + ε n * a) := by linarith
            calc a / (1 + ε n * a) = (ε n * a / (1 + ε n * a)) / ε n := by
                  rw [div_div, mul_comm (1 + ε n * a) (ε n), ← div_div,
                    mul_div_cancel_left₀ a (hε_pos n).ne']
              _ ≤ Real.log (1 + ε n * a) / ε n :=
                  div_le_div_of_nonneg_right hlog_ge (hε_pos n).le
          by_cases ha0 : 0 ≤ a
          · have : 0 ≤ a / (1 + ε n * a) := div_nonneg ha0 hu_pos.le
            linarith
          · push Not at ha0
            have hneg_ge : -2 ≤ a / (1 + ε n * a) := by
              rw [le_div_iff₀ hu_pos]
              nlinarith
            linarith
        rw [Real.norm_eq_abs, abs_le]
        have hsY : 0 ≤ s * (Y ω)⁻¹ := (mul_pos hs₀ (inv_pos.mpr (hpos ω))).le
        dsimp only [bound, a] at hhi ⊢
        constructor <;> linarith
    have hF_lim : ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 (s * (Y ω)⁻¹ - 1)) :=
      Filter.Eventually.of_forall fun ω => by
        let a : ℝ := s * (Y ω)⁻¹ - 1
        have hderiv : HasDerivAt (fun t => Real.log (1 + t * a)) a 0 := by
          have h1 : HasDerivAt (fun t => 1 + t * a) a 0 := by
            simpa only [one_mul] using ((hasDerivAt_id' 0).mul_const a).const_add 1
          have h2 := h1.log (by norm_num : (1 : ℝ) + 0 * a ≠ 0)
          simpa only [zero_mul, add_zero, div_one] using h2
        have hsl : Tendsto (slope (fun t => Real.log (1 + t * a)) 0) (𝓝[≠] 0) (𝓝 a) :=
          hderiv.tendsto_slope
        have hε_ne : Tendsto ε atTop (𝓝[≠] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ε hε_lim
            (Filter.Eventually.of_forall fun n => (hε_pos n).ne')
        have hcomp := hsl.comp hε_ne
        refine hcomp.congr fun n => ?_
        simp only [Function.comp_def, slope_def_field, zero_mul, add_zero, Real.log_one, sub_zero,
          F, a]
    have htend := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim
    have hlim_le : ∫ ω, (s * (Y ω)⁻¹ - 1) ∂μ ≤ 0 :=
      le_of_tendsto htend (Filter.Eventually.of_forall hF_int_le)
    rw [integral_sub (hinv.const_mul s) (integrable_const 1), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hlim_le
    linarith
  · intro hcrit H hH0 hH1
    rw [growthRate, hrho1]
    have hZ_int := integrable_log_convexComb μ hs₀ hH0 hH1 hY hpos hlog
    have hsub_int : Integrable (fun ω => s * (Y ω)⁻¹ - 1) μ :=
      (hinv.const_mul s).sub (integrable_const 1)
    have hterm_int : Integrable (fun ω => (1 - H) * (s * (Y ω)⁻¹ - 1)) μ :=
      hsub_int.const_mul (1 - H)
    have hrhs_int : Integrable (fun ω => Real.log (Y ω) + (1 - H) * (s * (Y ω)⁻¹ - 1)) μ :=
      hlog.add hterm_int
    have hpt : ∀ ω,
        Real.log (H * Y ω + (1 - H) * s) ≤ Real.log (Y ω) + (1 - H) * (s * (Y ω)⁻¹ - 1) := by
      intro ω
      have hZpos : 0 < H * Y ω + (1 - H) * s := convexComb_pos hs₀ (hpos ω) hH0 hH1
      have hle : Real.log ((H * Y ω + (1 - H) * s) / Y ω) ≤
          (H * Y ω + (1 - H) * s) / Y ω - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hZpos (hpos ω))
      rw [Real.log_div hZpos.ne' (hpos ω).ne'] at hle
      have hrew : (H * Y ω + (1 - H) * s) / Y ω - 1 = (1 - H) * (s * (Y ω)⁻¹ - 1) := by
        rw [add_div, mul_div_cancel_right₀ H (hpos ω).ne', div_eq_mul_inv]
        ring
      linarith
    have hint_le : ∫ ω, Real.log (H * Y ω + (1 - H) * s) ∂μ ≤
        ∫ ω, (Real.log (Y ω) + (1 - H) * (s * (Y ω)⁻¹ - 1)) ∂μ :=
      integral_mono hZ_int hrhs_int hpt
    rw [integral_add hlog hterm_int, integral_const_mul,
      integral_sub (hinv.const_mul s) (integrable_const 1), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hint_le
    have hprod : (1 - H) * (s * ∫ ω, (Y ω)⁻¹ ∂μ - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hH1) (sub_nonpos.mpr hcrit)
    linarith

/-- **Strict concavity of the long-run growth rate.** In Cohen's 1966 seed-bank model (a derived
property), under the hypotheses of the criterion (`μ` a probability measure, `0 < s < 1`, `Y`
measurable with `Y > 0` and `log Y`, `1 / Y` integrable), if moreover `Y` is not almost surely equal
to the dormant survival `s` (it is not the case that `Y = s` almost everywhere), then
`ρ(H) = E[log(H Y + (1 - H) s)]` is strictly concave on `[0, 1]`. (If `Y = s` almost surely, `ρ` is
the constant `log s`.)

Source: Model provenance — D. Cohen, "Optimizing reproduction in a randomly varying environment",
J. Theor. Biol. 12 (1966) 119–129, doi:10.1016/0022-5193(66)90188-3; strict concavity derived
from strict concavity of `log`. -/
public theorem growthRate_strictConcaveOn {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : ℝ) (hs₀ : 0 < s) (hs₁ : s < 1) (Y : Ω → ℝ)
    (hY : Measurable Y) (hpos : ∀ ω, 0 < Y ω) (hlog : Integrable (fun ω => Real.log (Y ω)) μ)
    (hinv : Integrable (fun ω => (Y ω)⁻¹) μ) (hns : ¬ Y =ᵐ[μ] fun _ => s) :
    StrictConcaveOn ℝ (Set.Icc 0 1) (growthRate μ Y s) := by
  have _ := hs₁
  have _ := hinv
  refine ⟨convex_Icc 0 1, fun H₁ hH₁ H₂ hH₂ hne a b ha hb hab => ?_⟩
  let H : ℝ := a * H₁ + b * H₂
  have hH_mem : H ∈ Set.Icc (0 : ℝ) 1 :=
    convex_Icc (0 : ℝ) 1 hH₁ hH₂ ha.le hb.le hab
  let Z : ℝ → Ω → ℝ := fun h ω => h * Y ω + (1 - h) * s
  have hZ_comb : ∀ ω, Z H ω = a * Z H₁ ω + b * Z H₂ ω := fun ω => by
    dsimp only [Z, H]
    calc (a * H₁ + b * H₂) * Y ω + (1 - (a * H₁ + b * H₂)) * s
        = a * (H₁ * Y ω + (1 - H₁) * s) + b * (H₂ * Y ω + (1 - H₂) * s) +
            (1 - (a + b)) * s := by ring
      _ = a * (H₁ * Y ω + (1 - H₁) * s) + b * (H₂ * Y ω + (1 - H₂) * s) := by rw [hab]; ring
  let D : Ω → ℝ := fun ω =>
    Real.log (Z H ω) - (a * Real.log (Z H₁ ω) + b * Real.log (Z H₂ ω))
  have hZ₁_int := integrable_log_convexComb μ hs₀ hH₁.1 hH₁.2 hY hpos hlog
  have hZ₂_int := integrable_log_convexComb μ hs₀ hH₂.1 hH₂.2 hY hpos hlog
  have hZH_int := integrable_log_convexComb μ hs₀ hH_mem.1 hH_mem.2 hY hpos hlog
  have hab_int : Integrable (fun ω => a * Real.log (Z H₁ ω) + b * Real.log (Z H₂ ω)) μ :=
    (hZ₁_int.const_mul a).add (hZ₂_int.const_mul b)
  have hD_int : Integrable D μ := hZH_int.sub hab_int
  have hD_nn : 0 ≤ D := fun ω => by
    change (0 : ℝ) ≤ D ω
    dsimp only [D]
    rw [hZ_comb ω]
    have h1 : 0 < Z H₁ ω := convexComb_pos hs₀ (hpos ω) hH₁.1 hH₁.2
    have h2 : 0 < Z H₂ ω := convexComb_pos hs₀ (hpos ω) hH₂.1 hH₂.2
    have hc := strictConcaveOn_log_Ioi.concaveOn.2 h1 h2 ha.le hb.le hab
    simp only [smul_eq_mul] at hc
    linarith
  have hD_pos_of_ne : ∀ ω, Y ω ≠ s → 0 < D ω := fun ω hYs => by
    dsimp only [D]
    rw [hZ_comb ω]
    have h1 : 0 < Z H₁ ω := convexComb_pos hs₀ (hpos ω) hH₁.1 hH₁.2
    have h2 : 0 < Z H₂ ω := convexComb_pos hs₀ (hpos ω) hH₂.1 hH₂.2
    have hZne : Z H₁ ω ≠ Z H₂ ω := by
      intro heq
      have hfac : (H₁ - H₂) * (Y ω - s) = 0 := by dsimp only [Z] at heq; linarith
      rcases mul_eq_zero.mp hfac with hH | hY'
      · exact hne (sub_eq_zero.mp hH)
      · exact hYs (sub_eq_zero.mp hY')
    have hc := strictConcaveOn_log_Ioi.2 h1 h2 hZne ha hb hab
    simp only [smul_eq_mul] at hc
    linarith
  have hsupp_pos : 0 < μ (Function.support D) := by
    have hsub : {ω | Y ω ≠ s} ⊆ Function.support D := fun ω hω => (hD_pos_of_ne ω hω).ne'
    have hne_zero : μ {ω | Y ω ≠ s} ≠ 0 := by
      intro hzero
      apply hns
      exact ae_iff.mpr hzero
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hne_zero) (measure_mono hsub)
  have hD_int_pos : 0 < ∫ ω, D ω ∂μ :=
    (integral_pos_iff_support_of_nonneg hD_nn hD_int).mpr hsupp_pos
  have hD_int_eq : ∫ ω, D ω ∂μ =
      growthRate μ Y s H - (a * growthRate μ Y s H₁ + b * growthRate μ Y s H₂) := by
    dsimp only [D, growthRate, Z]
    rw [integral_sub hZH_int hab_int,
      integral_add (hZ₁_int.const_mul a) (hZ₂_int.const_mul b),
      integral_const_mul, integral_const_mul]
  simp only [smul_eq_mul]
  change a * growthRate μ Y s H₁ + b * growthRate μ Y s H₂ < growthRate μ Y s H
  linarith

end WantedExt.Biology.Ecology.CohenBetHedgingWanted
