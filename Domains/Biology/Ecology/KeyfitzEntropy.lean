/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Keyfitz's life-table entropy: `d e₀ / dδ = -H e₀` for a proportional change in mortality

For a mortality rate `μ ≥ 0` on `[0, ∞)`, survival is `l(x) = exp(-∫_0^x μ)` and life expectancy
at birth is `e₀ = ∫_0^∞ l`. Under a proportional mortality perturbation `(1 + δ) μ`, this module
proves Keyfitz's (1977) exact derivative formula `d e₀(δ) / dδ |_{δ=0} = -H e₀ = ∫_0^∞ l ln l`.

## Main result

* `hasDerivAt_lifeExpectancy_proportional`: differentiability at `δ = 0` with derivative
  `-(keyfitzEntropy (survival μ) * lifeExpectancy (survival μ))`.

Sources: N. Keyfitz, "What difference would it make if cancer were eradicated? An examination
of the Taeuber paradox", Demography 14 (1977) 411–418, pp. 412–413; O. E. Fernandez and
H. Beltrán-Sánchez, "The entropy of the life table: A reappraisal", Theor. Popul. Biol. 104
(2015) 26–45, §2.1, eqs. (2.1)–(2.4), and §2.5, eq. (2.13).
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.KeyfitzEntropyWanted

open MeasureTheory Real Filter Topology

/-- **Survival** under the mortality rate `μ`: `l(x) = exp(-∫_0^x μ)`. -/
noncomputable def survival (μ : ℝ → ℝ) (x : ℝ) : ℝ :=
  exp (-∫ a in (0 : ℝ)..x, μ a)

/-- **Life expectancy at birth** for survival `l`: `e₀ = ∫_0^∞ l`. -/
noncomputable def lifeExpectancy (l : ℝ → ℝ) : ℝ :=
  ∫ x in Set.Ioi 0, l x

/-- **Keyfitz's life-table entropy** `H = -∫_0^∞ l ln l / ∫_0^∞ l`. -/
noncomputable def keyfitzEntropy (l : ℝ → ℝ) : ℝ :=
  -(∫ x in Set.Ioi 0, l x * log (l x)) / lifeExpectancy l

/-- **Keyfitz's entropy formula** (Keyfitz 1977; Fernandez and Beltrán-Sánchez 2015, §2.1). Let
`μ ≥ 0` be integrable on every interval `[0, x]` and bounded below by a constant `c > 0` beyond
some age. Then the life expectancy `∫_0^∞ l^{1+δ}` under the proportionally changed rates
`(1 + δ) μ` is differentiable in `δ` at `δ = 0`, with derivative `-H e₀`, where `e₀` and `H`
are the life expectancy and the life-table entropy of the original survival curve, integrals
running over `[0, ∞)`. Hence `e₀(δ)/e₀ = 1 - δ H + o(δ)`.

Sources: Fernandez and Beltrán-Sánchez (2015), §2.1, eqs. (2.3)–(2.4), and §2.5, eq. (2.13);
Keyfitz (1977), pp. 412–413. -/
public theorem hasDerivAt_lifeExpectancy_proportional {μ : ℝ → ℝ}
    (hμ : ∀ x, 0 ≤ x → IntervalIntegrable μ volume 0 x) (hμ0 : ∀ x, 0 ≤ x → 0 ≤ μ x)
    (hμc : ∃ c > 0, ∃ A, ∀ x, A ≤ x → c ≤ μ x) :
    HasDerivAt (fun δ => lifeExpectancy (survival (fun a => (1 + δ) * μ a)))
      (-(keyfitzEntropy (survival μ) * lifeExpectancy (survival μ))) 0 := by
  obtain ⟨c, hc, A, hA⟩ := hμc
  let A₀ : ℝ := max A 0
  have hA₀_nn : 0 ≤ A₀ := le_max_right A 0
  have hA₀_ge : ∀ x, A₀ ≤ x → c ≤ μ x := fun x hx => hA x ((le_max_left A 0).trans hx)
  let M : ℝ → ℝ := fun x => ∫ a in (0 : ℝ)..x, μ a
  have hM_nn : ∀ x, 0 ≤ x → 0 ≤ M x := fun x hx =>
    intervalIntegral.integral_nonneg hx fun a ha => hμ0 a ha.1
  have hM_cont : ContinuousOn M (Set.Ioi 0) := by
    intro x hx
    have hx' : 0 < x := hx
    have hμ_icc : IntegrableOn μ (Set.uIcc 0 (x + 1)) volume := by
      rw [Set.uIcc_of_le (by linarith)]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp
        (hμ (x + 1) (by linarith))
    have hcont_u : ContinuousOn M (Set.uIcc 0 (x + 1)) :=
      intervalIntegral.continuousOn_primitive_interval hμ_icc
    have hmem : Set.uIcc 0 (x + 1) ∈ 𝓝 x := by
      rw [Set.uIcc_of_le (by linarith)]
      exact Icc_mem_nhds hx' (by linarith)
    exact (hcont_u.continuousAt hmem).continuousWithinAt
  have hM_linear : ∀ x, 0 ≤ x → c * (x - A₀) ≤ M x := fun x hx => by
    by_cases hxA : x ≤ A₀
    · have h1 : c * (x - A₀) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr hxA)
      exact h1.trans (hM_nn x hx)
    · push Not at hxA
      have hint1 : IntervalIntegrable μ volume 0 A₀ := hμ A₀ hA₀_nn
      have hint2 : IntervalIntegrable μ volume A₀ x :=
        (hμ x hx).mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hA₀_nn hxA.le))
      have hsplit : M A₀ + ∫ a in A₀..x, μ a = M x :=
        intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      have hge : ∫ _ in A₀..x, c ≤ ∫ a in A₀..x, μ a :=
        intervalIntegral.integral_mono_on hxA.le intervalIntegrable_const hint2 fun a ha =>
          hA₀_ge a ha.1
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hge
      linarith [hM_nn A₀ hA₀_nn]
  let F : ℝ → ℝ → ℝ := fun δ x => exp (-(1 + δ) * M x)
  let F' : ℝ → ℝ → ℝ := fun δ x => -M x * exp (-(1 + δ) * M x)
  have hF_eq : ∀ δ x, survival (fun a => (1 + δ) * μ a) x = F δ x := fun δ x => by
    simp only [survival, F, M, intervalIntegral.integral_const_mul]
    congr 1
    ring
  let C : ℝ := 4 * exp ((c / 4) * A₀)
  let bound : ℝ → ℝ := fun x => C * exp (-(c / 4) * x)
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi 0)) := by
    have hbase : IntegrableOn (fun x => exp (-(c / 4) * x)) (Set.Ioi 0) :=
      integrableOn_exp_mul_Ioi (show -(c / 4) < 0 by linarith) 0
    exact hbase.const_mul C
  have hF0_int : Integrable (F 0) (volume.restrict (Set.Ioi 0)) := by
    have hF0_meas : AEStronglyMeasurable (F 0) (volume.restrict (Set.Ioi 0)) := by
      have hcont : ContinuousOn (F 0) (Set.Ioi 0) :=
        Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hM_cont)
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    refine hbound_int.mono' hF0_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := hx
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    have h1 : -(1 + (0 : ℝ)) * M x ≤ -(c / 4) * (x - A₀) := by
      have hMx := hM_linear x hx'.le
      have hMnn := hM_nn x hx'.le
      nlinarith
    have h2 : exp (-(1 + (0 : ℝ)) * M x) ≤ exp ((c / 4) * A₀) * exp (-(c / 4) * x) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      linarith
    dsimp only [F, bound, C]
    nlinarith [exp_pos ((c / 4) * A₀), exp_pos (-(c / 4) * x)]
  have hF_meas : ∀ᶠ δ in 𝓝 (0 : ℝ), AEStronglyMeasurable (F δ) (volume.restrict (Set.Ioi 0)) :=
    Filter.Eventually.of_forall fun δ => by
      have hcont : ContinuousOn (F δ) (Set.Ioi 0) :=
        Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hM_cont)
      exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hF'_meas : AEStronglyMeasurable (F' 0) (volume.restrict (Set.Ioi 0)) := by
    have hcont : ContinuousOn (F' 0) (Set.Ioi 0) :=
      hM_cont.neg.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hM_cont))
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have h_bound : ∀ᵐ x ∂(volume.restrict (Set.Ioi 0)), ∀ δ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      ‖F' δ x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx δ hδ
    have hx' : 0 < x := hx
    have hMnn : 0 ≤ M x := hM_nn x hx'.le
    have h1 : ‖F' δ x‖ = M x * exp (-(1 + δ) * M x) := by
      dsimp only [F']
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hMnn, abs_of_pos (exp_pos _)]
    rw [h1]
    have hδ_gt : (1 / 2 : ℝ) < 1 + δ := by linarith [hδ.1]
    have h2 : exp (-(1 + δ) * M x) ≤ exp (-(1 / 2) * M x) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h3 : M x * exp (-(1 / 4) * M x) ≤ 4 := by
      have hexp : 1 + (1 / 4) * M x ≤ exp ((1 / 4) * M x) := by
        linarith [Real.add_one_le_exp ((1 / 4) * M x)]
      have hmul : M x ≤ 4 * exp ((1 / 4) * M x) := by linarith
      calc M x * exp (-(1 / 4) * M x)
          ≤ (4 * exp ((1 / 4) * M x)) * exp (-(1 / 4) * M x) :=
            mul_le_mul_of_nonneg_right hmul (exp_pos _).le
        _ = 4 * (exp ((1 / 4) * M x) * exp (-(1 / 4) * M x)) := by ring
        _ = 4 * exp ((1 / 4) * M x + -(1 / 4) * M x) := by rw [Real.exp_add]
        _ = 4 := by norm_num
    have h4 : exp (-(1 / 4) * M x) ≤ exp ((c / 4) * A₀) * exp (-(c / 4) * x) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hMx := hM_linear x hx'.le
      linarith
    have hsplit_exp : exp (-(1 / 2) * M x) = exp (-(1 / 4) * M x) * exp (-(1 / 4) * M x) := by
      rw [← Real.exp_add]; congr 1; ring
    calc M x * exp (-(1 + δ) * M x)
        ≤ M x * exp (-(1 / 2) * M x) := mul_le_mul_of_nonneg_left h2 hMnn
      _ = (M x * exp (-(1 / 4) * M x)) * exp (-(1 / 4) * M x) := by rw [hsplit_exp]; ring
      _ ≤ 4 * (exp ((c / 4) * A₀) * exp (-(c / 4) * x)) :=
          mul_le_mul h3 h4 (exp_pos _).le (by norm_num)
      _ = bound x := by dsimp only [bound, C]; ring
  have h_diff : ∀ᵐ x ∂(volume.restrict (Set.Ioi 0)), ∀ δ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt (fun t => F t x) (F' δ x) δ :=
    Filter.Eventually.of_forall fun x δ _ => by
      have h1 : HasDerivAt (fun t => -(1 + t) * M x) (-M x) δ := by
        have ha : HasDerivAt (fun t => -(1 + t)) (-1) δ := ((hasDerivAt_id' δ).const_add 1).fun_neg
        simpa only [neg_one_mul] using ha.mul_const (M x)
      convert h1.exp using 1
      dsimp only [F']
      ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2))
    hF_meas hF0_int hF'_meas h_bound hbound_int h_diff).2
  have he0_pos : 0 < lifeExpectancy (survival μ) := by
    unfold lifeExpectancy
    have hF0_surv : F 0 = survival μ := by
      ext x; simp only [F, survival, M, add_zero, neg_mul, one_mul]
    have hsurv_int : Integrable (survival μ) (volume.restrict (Set.Ioi 0)) := hF0_surv ▸ hF0_int
    have hnn : 0 ≤ survival μ := fun x => (exp_pos _).le
    rw [integral_pos_iff_support_of_nonneg hnn hsurv_int]
    have hsupp : Function.support (survival μ) = Set.univ := by
      ext x; simp [Function.mem_support, survival, (exp_pos _).ne']
    rw [hsupp, Measure.restrict_apply_univ, Real.volume_Ioi]
    simp
  have hrhs_eq :
      -(keyfitzEntropy (survival μ) * lifeExpectancy (survival μ)) =
        ∫ x in Set.Ioi 0, F' 0 x := by
    unfold keyfitzEntropy
    rw [div_mul_cancel₀ _ he0_pos.ne', neg_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [survival, F', M, Real.log_exp, add_zero, neg_mul, one_mul]
    ring
  rw [hrhs_eq]
  have hlhs_eq :
      (fun δ => lifeExpectancy (survival (fun a => (1 + δ) * μ a))) =
        (fun δ => ∫ x in Set.Ioi 0, F δ x) := by
    ext δ
    unfold lifeExpectancy
    simp_rw [hF_eq δ]
  rw [hlhs_eq]
  exact hmain

end WantedExt.Biology.Ecology.KeyfitzEntropyWanted
