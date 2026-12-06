/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The war of attrition: no pure ESS, and the exponential persistence strategy

In Maynard Smith's war of attrition (1974, §3) over a resource of value `v > 0`, each contestant
chooses the cost `m ≥ 0` it is prepared to pay. This module proves:

* `no_pure_ess`: no pure strategy `m ≥ 0` is an ESS.
* `payoffAgainst_exponential`: every pure strategy `m ≥ 0` earns `0` against the exponential
  strategy with rate `v⁻¹`.
* `stable_against_pure`: the exponential strategy strictly beats every pure mutant `m > 0`
  against `m`.

Sources: J. Maynard Smith, "The theory of games and the evolution of animal conflicts", J. Theor.
Biol. 47 (1974) 209–221, doi:10.1016/0022-5193(74)90110-6, §3.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.WarOfAttritionWanted

open MeasureTheory

/-- **War of attrition payoff.** The payoff to a contestant prepared to pay `m` against one prepared
to pay `m'`, for a resource of value `v`: `v - m'` if `m > m'`, `-m` if `m < m'`, and `v / 2 - m` if
`m = m'`. -/
noncomputable def payoff (v m m' : ℝ) : ℝ :=
  if m' < m then v - m' else if m < m' then -m else v / 2 - m

/-- **Exponential persistence strategy.** The persistence strategy `I`: Mathlib's exponential law
`ProbabilityTheory.expMeasure` with rate `v⁻¹`. For `v > 0` it is a probability law
(`ProbabilityTheory.isProbabilityMeasure_expMeasure`) with density `(1/v) e^{-x/v}` for `x ≥ 0`
and `0` for `x < 0`, and mean `v`. -/
noncomputable def exponentialStrategy (v : ℝ) : Measure ℝ :=
  ProbabilityTheory.expMeasure v⁻¹

/-- **Payoff against a mixed strategy.** The expected payoff of the pure strategy `m` against the
mixed strategy `I`. -/
noncomputable def payoffAgainst (v m : ℝ) (μ : Measure ℝ) : ℝ := ∫ x, payoff v m x ∂μ

/-- **Payoff of a mixed strategy.** The expected payoff of the mixed strategy `I` against the pure
strategy `m`. -/
noncomputable def payoffOf (v : ℝ) (μ : Measure ℝ) (m : ℝ) : ℝ := ∫ x, payoff v x m ∂μ

private lemma exponentialPDFReal_eq (r x : ℝ) :
    ProbabilityTheory.exponentialPDFReal r x = if 0 ≤ x then r * Real.exp (-(r * x)) else 0 := by
  rw [ProbabilityTheory.exponentialPDFReal, ProbabilityTheory.gammaPDFReal]
  simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]

private lemma integral_expMeasure_split {v m : ℝ} (hv : 0 < v) (hm : 0 ≤ m) (g : ℝ → ℝ)
    (hg_Ioo : IntegrableOn (fun x => v⁻¹ * Real.exp (-(v⁻¹ * x)) * g x) (Set.Ioo 0 m))
    (hg_Ioi : IntegrableOn (fun x => v⁻¹ * Real.exp (-(v⁻¹ * x)) * g x) (Set.Ioi m)) :
    ∫ x, g x ∂(exponentialStrategy v) =
      (∫ x in Set.Ioo 0 m, v⁻¹ * Real.exp (-(v⁻¹ * x)) * g x) +
        (∫ x in Set.Ioi m, v⁻¹ * Real.exp (-(v⁻¹ * x)) * g x) := by
  let h : ℝ → ℝ := fun x => ProbabilityTheory.exponentialPDFReal v⁻¹ x * g x
  have hmeas : Measurable (ProbabilityTheory.gammaPDF 1 v⁻¹) :=
    ENNReal.measurable_ofReal.comp (ProbabilityTheory.measurable_gammaPDFReal 1 v⁻¹)
  have hlt : ∀ᵐ x ∂volume, ProbabilityTheory.gammaPDF 1 v⁻¹ x < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hwd : ∫ x, g x ∂(exponentialStrategy v) = ∫ x, h x := by
    rw [exponentialStrategy, ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure,
      integral_withDensity_eq_integral_toReal_smul hmeas hlt]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change (ENNReal.ofReal (ProbabilityTheory.gammaPDFReal 1 v⁻¹ x)).toReal • g x = h x
    have hnn := ProbabilityTheory.gammaPDFReal_nonneg zero_lt_one (inv_pos.mpr hv) x
    rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]
    rfl
  have h_eq_nonneg : ∀ x, 0 ≤ x → h x = v⁻¹ * Real.exp (-(v⁻¹ * x)) * g x := fun x hx => by
    simp only [h, exponentialPDFReal_eq, hx, ↓reduceIte]
  have hh_Ioc : IntegrableOn h (Set.Ioc 0 m) := by
    have h1 : IntegrableOn (fun x => v⁻¹ * Real.exp (-(v⁻¹ * x)) * g x) (Set.Ioc 0 m) :=
      (integrableOn_Ioc_iff_integrableOn_Ioo (by finiteness)).mpr hg_Ioo
    exact h1.congr_fun (fun x hx => (h_eq_nonneg x hx.1.le).symm) measurableSet_Ioc
  have hh_Ioi : IntegrableOn h (Set.Ioi m) :=
    hg_Ioi.congr_fun (fun x hx => (h_eq_nonneg x (hm.trans hx.le)).symm) measurableSet_Ioi
  have hh_Ioi0 : IntegrableOn h (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hm]
    exact hh_Ioc.union hh_Ioi
  have hh_Ici0 : IntegrableOn h (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hh_Ioi0
  have hh_compl : IntegrableOn h (Set.Ici 0)ᶜ := by
    refine (integrableOn_zero (μ := volume) (s := (Set.Ici 0)ᶜ)).congr_fun (fun x hx => ?_)
      measurableSet_Ici.compl
    have hx' : ¬ 0 ≤ x := hx
    simp only [h, exponentialPDFReal_eq, hx', ↓reduceIte, zero_mul]
  have hh_int : Integrable h := by
    rw [← integrableOn_univ, ← Set.union_compl_self (Set.Ici (0 : ℝ))]
    exact hh_Ici0.union hh_compl
  have hzero : ∫ x in (Set.Ici 0)ᶜ, h x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
      have hx' : ¬ 0 ≤ x := hx
      simp only [h, exponentialPDFReal_eq, hx', ↓reduceIte, zero_mul]
  rw [hwd, ← integral_add_compl measurableSet_Ici hh_int, hzero, add_zero,
    integral_Ici_eq_integral_Ioi, ← Set.Ioc_union_Ioi_eq_Ioi hm,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hh_Ioc hh_Ioi,
    integral_Ioc_eq_integral_Ioo]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioo fun x hx => h_eq_nonneg x hx.1.le
  · exact setIntegral_congr_fun measurableSet_Ioi fun x hx => h_eq_nonneg x (hm.trans hx.le)

private lemma integral_Ioi_expPDF {r : ℝ} (hr : 0 < r) (m : ℝ) :
    ∫ x in Set.Ioi m, r * Real.exp (-(r * x)) = Real.exp (-(r * m)) := by
  have hderiv : ∀ x ∈ Set.Ici m,
      HasDerivAt (fun a => -Real.exp (-(r * a))) (r * Real.exp (-(r * x))) x :=
    fun _ _ => ProbabilityTheory.hasDerivAt_neg_exp_mul_exp
  have hint : IntegrableOn (fun x => r * Real.exp (-(r * x))) (Set.Ioi m) := by
    have heq : (fun x => r * Real.exp (-(r * x))) = (fun x => r * Real.exp (-r * x)) := by
      ext x; rw [neg_mul]
    rw [heq]
    exact (exp_neg_integrableOn_Ioi m hr).const_mul r
  have htend : Filter.Tendsto (fun a => -Real.exp (-(r * a))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun a => -(r * a)) Filter.atTop Filter.atBot := by
      simpa only [neg_mul, id_eq] using
        Filter.tendsto_id.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr hr)
    simpa only [neg_zero, Function.comp_def] using (Real.tendsto_exp_atBot.comp h1).neg
  simpa only [sub_neg_eq_add, zero_add] using
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend

/-- **No pure ESS.** Let `v > 0`. For every pure strategy `m ≥ 0` there
is a pure mutant `m' ≥ 0`, `m' ≠ m`, that earns strictly more against `m` than `m` earns against
itself: `E(m', m) > E(m, m)`.

Source: Maynard Smith (1974), §3. -/
public theorem no_pure_ess (v : ℝ) (hv : 0 < v) (m : ℝ) (hm : 0 ≤ m) :
    ∃ m' : ℝ, 0 ≤ m' ∧ m' ≠ m ∧ payoff v m m < payoff v m' m := by
  refine ⟨m + 1, by linarith, by linarith, ?_⟩
  unfold payoff
  have hlt : m < m + 1 := by linarith
  simp only [lt_irrefl, ↓reduceIte, hlt]
  linarith

/-- **The exponential strategy equalizes payoffs.** Let `v > 0`, so that the exponential law `I`
with rate `v⁻¹` (mean `v`) is a probability measure. Every pure strategy `m ≥ 0` earns exactly `0`
against it: `E(m, I) = 0`.

Source: Maynard Smith (1974), §3. -/
public theorem payoffAgainst_exponential (v : ℝ) (hv : 0 < v) :
    ∀ m : ℝ, 0 ≤ m → payoffAgainst v m (exponentialStrategy v) = 0 := by
  intro m hm
  unfold payoffAgainst
  have hIoo_eq : ∀ x ∈ Set.Ioo 0 m,
      v⁻¹ * Real.exp (-(v⁻¹ * x)) * payoff v m x = v⁻¹ * Real.exp (-(v⁻¹ * x)) * (v - x) := by
    intro x hx
    simp only [payoff, hx.2, ↓reduceIte]
  have hIoi_eq : ∀ x ∈ Set.Ioi m,
      v⁻¹ * Real.exp (-(v⁻¹ * x)) * payoff v m x = (-m) * (v⁻¹ * Real.exp (-(v⁻¹ * x))) := by
    intro x hx
    have hnot : ¬ x < m := not_lt.mpr (le_of_lt hx)
    have hgt : m < x := hx
    simp only [payoff, hnot, hgt, ↓reduceIte]
    ring
  have hcont : Continuous (fun x => v⁻¹ * Real.exp (-(v⁻¹ * x)) * (v - x)) := by fun_prop
  have hint_Ioo :
      IntegrableOn (fun x => v⁻¹ * Real.exp (-(v⁻¹ * x)) * payoff v m x) (Set.Ioo 0 m) :=
    (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
      (fun x hx => (hIoo_eq x hx).symm) measurableSet_Ioo
  have hint_Ioi :
      IntegrableOn (fun x => v⁻¹ * Real.exp (-(v⁻¹ * x)) * payoff v m x) (Set.Ioi m) := by
    have h1 : IntegrableOn (fun x => (-m) * (v⁻¹ * Real.exp (-(v⁻¹ * x)))) (Set.Ioi m) := by
      have heq : (fun x => (-m) * (v⁻¹ * Real.exp (-(v⁻¹ * x)))) =
          (fun x => (-m) * (v⁻¹ * Real.exp (-v⁻¹ * x))) := by ext x; rw [neg_mul v⁻¹ x]
      rw [heq]
      exact ((exp_neg_integrableOn_Ioi m (inv_pos.mpr hv)).const_mul v⁻¹).const_mul (-m)
    exact h1.congr_fun (fun x hx => (hIoi_eq x hx).symm) measurableSet_Ioi
  rw [integral_expMeasure_split hv hm (payoff v m) hint_Ioo hint_Ioi,
    setIntegral_congr_fun measurableSet_Ioo hIoo_eq,
    setIntegral_congr_fun measurableSet_Ioi hIoi_eq,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hm]
  have hF_deriv : ∀ x ∈ Set.uIcc 0 m,
      HasDerivAt (fun t => t * Real.exp (-(v⁻¹ * t)))
        (v⁻¹ * Real.exp (-(v⁻¹ * x)) * (v - x)) x := fun x _ => by
    have h1 : HasDerivAt (fun t => -(v⁻¹ * t)) (-v⁻¹) x := by
      simpa only [mul_one] using ((hasDerivAt_id' x).const_mul v⁻¹).fun_neg
    have h2 := (hasDerivAt_id' x).fun_mul h1.exp
    convert h2 using 1
    have hvv : v⁻¹ * v = 1 := inv_mul_cancel₀ hv.ne'
    calc v⁻¹ * Real.exp (-(v⁻¹ * x)) * (v - x)
        = (v⁻¹ * v) * Real.exp (-(v⁻¹ * x)) + x * (Real.exp (-(v⁻¹ * x)) * -v⁻¹) := by ring
      _ = 1 * Real.exp (-(v⁻¹ * x)) + x * (Real.exp (-(v⁻¹ * x)) * -v⁻¹) := by rw [hvv]
  have hpart1 :
      ∫ x in (0 : ℝ)..m, v⁻¹ * Real.exp (-(v⁻¹ * x)) * (v - x) =
        m * Real.exp (-(v⁻¹ * m)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hcont.intervalIntegrable 0 m)]
    simp
  have hpart2 :
      ∫ x in Set.Ioi m, (-m) * (v⁻¹ * Real.exp (-(v⁻¹ * x))) =
        (-m) * Real.exp (-(v⁻¹ * m)) := by
    rw [integral_const_mul, integral_Ioi_expPDF (inv_pos.mpr hv) m]
  rw [hpart1, hpart2]
  ring

/-- **Stability against pure mutants.** Let `v > 0`. For every pure
mutant `m > 0`, the exponential strategy `I` earns more against `m` than `m` earns against
itself: `E(m, m) < E(I, m)`.

Source: Maynard Smith (1974), §3. -/
public theorem stable_against_pure (v : ℝ) (hv : 0 < v) (m : ℝ) (hm : 0 < m) :
    payoff v m m < payoffOf v (exponentialStrategy v) m := by
  unfold payoffOf
  have hIoo_eq : ∀ x ∈ Set.Ioo 0 m,
      v⁻¹ * Real.exp (-(v⁻¹ * x)) * payoff v x m = v⁻¹ * Real.exp (-(v⁻¹ * x)) * (-x) := by
    intro x hx
    have hnot : ¬ m < x := not_lt.mpr (le_of_lt hx.2)
    simp only [payoff, hnot, hx.2, ↓reduceIte]
  have hIoi_eq : ∀ x ∈ Set.Ioi m,
      v⁻¹ * Real.exp (-(v⁻¹ * x)) * payoff v x m = (v - m) * (v⁻¹ * Real.exp (-(v⁻¹ * x))) := by
    intro x hx
    have hgt : m < x := hx
    simp only [payoff, hgt, ↓reduceIte]
    ring
  have hcont : Continuous (fun x => v⁻¹ * Real.exp (-(v⁻¹ * x)) * (-x)) := by fun_prop
  have hint_Ioo :
      IntegrableOn (fun x => v⁻¹ * Real.exp (-(v⁻¹ * x)) * payoff v x m) (Set.Ioo 0 m) :=
    (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
      (fun x hx => (hIoo_eq x hx).symm) measurableSet_Ioo
  have hint_Ioi :
      IntegrableOn (fun x => v⁻¹ * Real.exp (-(v⁻¹ * x)) * payoff v x m) (Set.Ioi m) := by
    have h1 : IntegrableOn (fun x => (v - m) * (v⁻¹ * Real.exp (-(v⁻¹ * x)))) (Set.Ioi m) := by
      have heq : (fun x => (v - m) * (v⁻¹ * Real.exp (-(v⁻¹ * x)))) =
          (fun x => (v - m) * (v⁻¹ * Real.exp (-v⁻¹ * x))) := by ext x; rw [neg_mul]
      rw [heq]
      exact ((exp_neg_integrableOn_Ioi m (inv_pos.mpr hv)).const_mul v⁻¹).const_mul (v - m)
    exact h1.congr_fun (fun x hx => (hIoi_eq x hx).symm) measurableSet_Ioi
  rw [integral_expMeasure_split hv hm.le (fun x => payoff v x m) hint_Ioo hint_Ioi,
    setIntegral_congr_fun measurableSet_Ioo hIoo_eq,
    setIntegral_congr_fun measurableSet_Ioi hIoi_eq,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hm.le]
  have hH_deriv : ∀ x ∈ Set.uIcc 0 m,
      HasDerivAt (fun t => (t + v) * Real.exp (-(v⁻¹ * t)))
        (v⁻¹ * Real.exp (-(v⁻¹ * x)) * (-x)) x := fun x _ => by
    have h1 : HasDerivAt (fun t => -(v⁻¹ * t)) (-v⁻¹) x := by
      simpa only [mul_one] using ((hasDerivAt_id' x).const_mul v⁻¹).fun_neg
    have h2 := ((hasDerivAt_id' x).add_const v).fun_mul h1.exp
    convert h2 using 1
    have hvv : v⁻¹ * v = 1 := inv_mul_cancel₀ hv.ne'
    calc v⁻¹ * Real.exp (-(v⁻¹ * x)) * (-x)
        = (v⁻¹ * v) * Real.exp (-(v⁻¹ * x)) +
            (x + v) * (Real.exp (-(v⁻¹ * x)) * -v⁻¹) := by ring
      _ = 1 * Real.exp (-(v⁻¹ * x)) + (x + v) * (Real.exp (-(v⁻¹ * x)) * -v⁻¹) := by rw [hvv]
  have hpart1 :
      ∫ x in (0 : ℝ)..m, v⁻¹ * Real.exp (-(v⁻¹ * x)) * (-x) =
        (m + v) * Real.exp (-(v⁻¹ * m)) - v := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv (hcont.intervalIntegrable 0 m)]
    simp
  have hpart2 :
      ∫ x in Set.Ioi m, (v - m) * (v⁻¹ * Real.exp (-(v⁻¹ * x))) =
        (v - m) * Real.exp (-(v⁻¹ * m)) := by
    rw [integral_const_mul, integral_Ioi_expPDF (inv_pos.mpr hv) m]
  rw [hpart1, hpart2]
  have hpay_mm : payoff v m m = v / 2 - m := by simp [payoff]
  rw [hpay_mm]
  have hlog : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hexp : Real.log 2 - v⁻¹ * m + 1 ≤ 2 * Real.exp (-(v⁻¹ * m)) := by
    have h := Real.add_one_le_exp (Real.log 2 - v⁻¹ * m)
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv,
      ← Real.exp_neg] at h
    exact h
  have hscaled : v * (3 / 2) < v * (2 * Real.exp (-(v⁻¹ * m)) + v⁻¹ * m) :=
    mul_lt_mul_of_pos_left (by linarith) hv
  have hmul_rhs :
      v * (2 * Real.exp (-(v⁻¹ * m)) + v⁻¹ * m) = 2 * v * Real.exp (-(v⁻¹ * m)) + m := by
    rw [mul_add, ← mul_assoc v v⁻¹ m, mul_inv_cancel₀ hv.ne', one_mul]
    ring
  linarith

end WantedExt.Biology.Ecology.WarOfAttritionWanted
