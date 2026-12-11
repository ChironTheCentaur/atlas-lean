/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.GameTheory.MFGUniqueness.ColeHopf

/-!
# Consequences of the Gaussian bound: sup bound and uniform second moments of `m`

Rung V1b of the unconditional route (U4_SCOPE Step A, consequences). From
`colePsi_le_initTerm` (rung V1), `e^{-C₀t/2} m e^{u/2} ≤ Γ_t * (m₀ e^{u(·,0)/2})`, and `|u| ≤ B`:

* `sol_m_le_initTerm`: `m(x, t) ≤ e^{B + C₀ t/2} (Γ_t * m₀)(x)` for `0 < t < T`;
* `sol_m_le_sup`: `m(x, t) ≤ e^{B + C₀ T/2} M₀` when `m₀ ≤ M₀`;
* `lintegral_sq_initTerm_le`: `∫ ‖x‖² (Γ_t * m₀)(x) dx ≤ 2 ∫ ‖y‖² m₀ + 4 d t`;
* `lintegral_sq_sol_m_le_Icc`: `∫ ‖x‖² m(x, t) dx ≤ e^{B + C₀ T/2} (2 ∫ ‖y‖² m₀ + 4 d T)`
  uniformly for `t ∈ [0, T]` (`t = T` by Fatou);
* `lintegral_tail_sol_m_le_Icc`: `∫_{‖x‖ ≥ R} ‖x‖ m(x, t) dx ≤ K / R`, uniformly in `t ∈ [0, T]`;
* `stepA_of_wanted`: all three from the hypotheses of the Wanted statement verbatim.

The norm on `Fin d → ℝ` is the sup norm, so `‖v‖² ≤ ∑ⱼ vⱼ²`; the one-dimensional moments of the
heat kernel come from Mathlib's real Gaussian (`gaussianReal 0 (2t)`).
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory ProbabilityTheory
open MathlibExt.Probability.FokkerPlanck MathlibExt.GameTheory.MeanFieldGameSystem
open scoped ENNReal NNReal

namespace MathlibExt.GameTheory.MFGUniqueness

variable {d : ℕ}

/-! ### One-dimensional moments of the heat kernel -/

/-- The variance `2t` as an `ℝ≥0`. -/
noncomputable def twoT (t : ℝ) : ℝ≥0 := ⟨2 * max t 0, by positivity⟩

lemma twoT_coe {t : ℝ} (ht : 0 < t) : (twoT t : ℝ) = 2 * t := by
  change 2 * max t 0 = 2 * t
  rw [max_eq_left ht.le]

lemma twoT_ne_zero {t : ℝ} (ht : 0 < t) : twoT t ≠ 0 := by
  intro h
  have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
  simp only [twoT_coe ht, NNReal.coe_zero] at this
  linarith

theorem heat1_eq_gaussianPDFReal {t : ℝ} (ht : 0 < t) (a : ℝ) :
    heat1 a t = gaussianPDFReal 0 (twoT t) a := by
  rw [heat1, gaussianPDFReal, twoT_coe ht, sub_zero]
  have hs : √(2 * π * (2 * t)) = 2 * √π * √t := by
    rw [show 2 * π * (2 * t) = 2 ^ 2 * (π * t) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num), Real.sqrt_mul pi_pos.le]
    ring
  rw [hs, show 2 * (2 * t) = 4 * t by ring]
  ring

theorem heat1_nonneg' {t : ℝ} (ht : 0 < t) (a : ℝ) : 0 ≤ heat1 a t := by
  rw [heat1_eq_gaussianPDFReal ht]; exact gaussianPDFReal_nonneg _ _ _

theorem continuous_heat1 (t : ℝ) : Continuous (fun a => heat1 a t) := by
  unfold heat1; fun_prop

theorem integrable_heat1 {t : ℝ} (ht : 0 < t) : Integrable (fun a => heat1 a t) := by
  simp_rw [heat1_eq_gaussianPDFReal ht]; exact integrable_gaussianPDFReal _ _

theorem integral_heat1 {t : ℝ} (ht : 0 < t) : ∫ a, heat1 a t = 1 := by
  simp_rw [heat1_eq_gaussianPDFReal ht]
  exact integral_gaussianPDFReal_eq_one _ (twoT_ne_zero ht)

theorem integrable_sq_mul_heat1 {t : ℝ} (ht : 0 < t) :
    Integrable (fun a => heat1 a t * a ^ 2) := by
  have hb : 0 < (4 * t)⁻¹ := by positivity
  have h := (integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)).const_mul
    ((2 * √π)⁻¹ * (√t)⁻¹)
  refine h.congr (ae_of_all _ fun a => ?_)
  simp only [heat1]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [show -(4 * t)⁻¹ * a ^ (2 : ℕ) = -a ^ 2 / (4 * t) by ring]
  ring

theorem integral_sq_mul_heat1 {t : ℝ} (ht : 0 < t) : ∫ a, heat1 a t * a ^ 2 = 2 * t := by
  have h1 := integral_gaussianReal_eq_integral_smul (μ := 0) (f := fun a : ℝ => a ^ 2)
    (twoT_ne_zero ht)
  have h2 : Var[id; gaussianReal 0 (twoT t)] = ∫ a, (id a) ^ 2 ∂gaussianReal 0 (twoT t) :=
    variance_of_integral_eq_zero measurable_id.aemeasurable integral_id_gaussianReal
  rw [variance_id_gaussianReal, twoT_coe ht] at h2
  simp only [id, smul_eq_mul] at h2 h1
  rw [h2, h1]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  simp only [heat1_eq_gaussianPDFReal ht]

/-! ### Moments of the product kernel `Γ_d` -/

theorem heatD_nonneg' {t : ℝ} (ht : 0 < t) (v : Fin d → ℝ) : 0 ≤ heatD v t :=
  Finset.prod_nonneg fun _ _ => heat1_nonneg' ht _

theorem measurable_heatD (t : ℝ) : Measurable (fun v : Fin d → ℝ => heatD v t) := by
  unfold heatD
  exact Finset.measurable_prod _ fun j _ =>
    (continuous_heat1 t).measurable.comp (measurable_pi_apply j)

theorem integral_heatD {t : ℝ} (ht : 0 < t) : ∫ v : Fin d → ℝ, heatD v t = 1 := by
  unfold heatD
  rw [integral_fintype_prod_volume_eq_prod (fun _ a => heat1 a t)]
  simp [integral_heat1 ht]

theorem integrable_heatD' {t : ℝ} (ht : 0 < t) : Integrable (fun v : Fin d → ℝ => heatD v t) :=
  Integrable.fintype_prod (f := fun _ a => heat1 a t) fun _ => integrable_heat1 ht

lemma heatD_mul_sq (t : ℝ) (v : Fin d → ℝ) (j : Fin d) :
    heatD v t * v j ^ 2 = ∏ k, heat1 (v k) t * (if k = j then v k ^ 2 else 1) := by
  unfold heatD
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_ite_eq' Finset.univ j (fun k => v k ^ 2)]
  simp

theorem integrable_heatD_mul_sq {t : ℝ} (ht : 0 < t) (j : Fin d) :
    Integrable (fun v : Fin d → ℝ => heatD v t * v j ^ 2) := by
  simp_rw [heatD_mul_sq]
  refine Integrable.fintype_prod
    (f := fun k a => heat1 a t * (if k = j then a ^ 2 else 1)) fun k => ?_
  by_cases hk : k = j
  · simpa [hk] using integrable_sq_mul_heat1 ht
  · simpa [hk] using integrable_heat1 ht

theorem integral_heatD_mul_sq {t : ℝ} (ht : 0 < t) (j : Fin d) :
    ∫ v : Fin d → ℝ, heatD v t * v j ^ 2 = 2 * t := by
  simp_rw [heatD_mul_sq]
  rw [integral_fintype_prod_volume_eq_prod
    (fun k a => heat1 a t * (if k = j then a ^ 2 else 1))]
  have : ∀ k : Fin d, (∫ a, heat1 a t * (if k = j then a ^ 2 else 1)) =
      if k = j then 2 * t else 1 := by
    intro k
    by_cases hk : k = j
    · simp [hk, integral_sq_mul_heat1 ht]
    · simp [hk, integral_heat1 ht]
  simp_rw [this]
  rw [Finset.prod_ite_eq' Finset.univ j (fun _ => 2 * t)]
  simp

lemma norm_sq_le_sum_sq (v : Fin d → ℝ) : ‖v‖ ^ 2 ≤ ∑ j, v j ^ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Subsingleton.elim v 0]
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    obtain ⟨j, hj⟩ := Finite.exists_max fun j => |v j|
    have hn : ‖v‖ = |v j| := by
      apply le_antisymm
      · exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun k => by
          rw [Real.norm_eq_abs]; exact hj k
      · rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v j
    rw [hn, sq_abs]
    exact Finset.single_le_sum (f := fun k => v k ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ j)

/-- Second moment of `Γ_d` in the sup norm: `∫ ‖v‖² Γ_d(v, t) dv ≤ 2 d t`. -/
theorem lintegral_norm_sq_heatD_le {t : ℝ} (ht : 0 < t) :
    ∫⁻ v : Fin d → ℝ, ENNReal.ofReal (‖v‖ ^ 2 * heatD v t) ≤ ENNReal.ofReal (2 * d * t) := by
  have hint : Integrable (fun v : Fin d → ℝ => ∑ j, heatD v t * v j ^ 2) :=
    integrable_finsetSum _ fun j _ => integrable_heatD_mul_sq ht j
  have heq : ∫ v : Fin d → ℝ, ∑ j, heatD v t * v j ^ 2 = 2 * d * t := by
    rw [integral_finsetSum _ fun j _ => integrable_heatD_mul_sq ht j]
    simp [integral_heatD_mul_sq ht]; ring
  calc ∫⁻ v : Fin d → ℝ, ENNReal.ofReal (‖v‖ ^ 2 * heatD v t)
      ≤ ∫⁻ v : Fin d → ℝ, ENNReal.ofReal (∑ j, heatD v t * v j ^ 2) := by
        refine lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.mul_sum, mul_comm]
        exact mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq v) (heatD_nonneg' ht v)
    _ = ENNReal.ofReal (2 * d * t) := by
        rw [← heq, ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun v => Finset.sum_nonneg fun j _ =>
            mul_nonneg (heatD_nonneg' ht v) (sq_nonneg _))]

theorem lintegral_heatD {t : ℝ} (ht : 0 < t) :
    ∫⁻ v : Fin d → ℝ, ENNReal.ofReal (heatD v t) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_heatD' ht)
    (ae_of_all _ (heatD_nonneg' ht)), integral_heatD ht, ENNReal.ofReal_one]


theorem integrable_norm_sq_heatD {t : ℝ} (ht : 0 < t) :
    Integrable (fun v : Fin d → ℝ => ‖v‖ ^ 2 * heatD v t) := by
  have hint : Integrable (fun v : Fin d → ℝ => ∑ j, heatD v t * v j ^ 2) :=
    integrable_finsetSum _ fun j _ => integrable_heatD_mul_sq ht j
  refine hint.mono' ((continuous_norm.pow 2).measurable.mul
    (measurable_heatD t)).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (heatD_nonneg' ht v)), ← Finset.mul_sum,
    mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq v) (heatD_nonneg' ht v)

theorem integral_norm_sq_heatD_le {t : ℝ} (ht : 0 < t) :
    ∫ v : Fin d → ℝ, ‖v‖ ^ 2 * heatD v t ≤ 2 * d * t := by
  have h := lintegral_norm_sq_heatD_le (d := d) ht
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_heatD ht)
    (ae_of_all _ fun v => mul_nonneg (sq_nonneg _) (heatD_nonneg' ht v))] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

/-! ### Comparison properties of the initial term -/

theorem integrable_mul_heatD_sub {m0 : (Fin d → ℝ) → ℝ} (hm : Measurable m0) {M : ℝ}
    (hM : ∀ y, |m0 y| ≤ M) {t : ℝ} (ht : 0 < t) (x : Fin d → ℝ) :
    Integrable (fun y => m0 y * heatD (x - y) t) :=
  (integrable_heatD ht x).bdd_mul hm.aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hM y)

/-- `Γ_t * z₀ ≤ c (Γ_t * m₀)` when `0 ≤ z₀ ≤ c m₀`, `m₀` bounded and measurable. -/
theorem initTerm_le_const_mul {z0 m0 : (Fin d → ℝ) → ℝ} (hz0 : ∀ y, 0 ≤ z0 y) {c : ℝ}
    (hle : ∀ y, z0 y ≤ c * m0 y) (hm : Measurable m0) {M : ℝ} (hM : ∀ y, |m0 y| ≤ M)
    {t : ℝ} (ht : 0 < t) (x : Fin d → ℝ) : initTerm z0 x t ≤ c * initTerm m0 x t := by
  rw [initTerm_eq_integral_heatD _ ht, initTerm_eq_integral_heatD _ ht, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun y => mul_nonneg (hz0 y) (heatD_nonneg' ht _))
    ((integrable_mul_heatD_sub hm hM ht x).const_mul c) (ae_of_all _ fun y => ?_)
  change z0 y * heatD (x - y) t ≤ c * (m0 y * heatD (x - y) t)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hle y) (heatD_nonneg' ht _)

/-- `Γ_t * z₀ ≤ M` when `0 ≤ z₀ ≤ M` (Gaussian mass `1`). -/
theorem initTerm_le_of_le {z0 : (Fin d → ℝ) → ℝ} (hz0 : ∀ y, 0 ≤ z0 y) {M : ℝ}
    (hM : ∀ y, z0 y ≤ M) {t : ℝ} (ht : 0 < t) (x : Fin d → ℝ) : initTerm z0 x t ≤ M := by
  rw [initTerm_eq_integral_heatD _ ht]
  have hK : ∫ y : Fin d → ℝ, heatD (x - y) t = 1 := by
    rw [integral_sub_left_eq_self (fun v => heatD v t) volume x, integral_heatD ht]
  calc ∫ y, z0 y * heatD (x - y) t ≤ ∫ y, M * heatD (x - y) t :=
        integral_mono_of_nonneg (ae_of_all _ fun y => mul_nonneg (hz0 y) (heatD_nonneg' ht _))
          ((integrable_heatD ht x).const_mul M)
          (ae_of_all _ fun y => mul_le_mul_of_nonneg_right (hM y) (heatD_nonneg' ht _))
    _ = M := by rw [integral_const_mul, hK, mul_one]

/-- **Second moment of the initial term**: for a probability density `m₀ ≥ 0`, bounded and
measurable, with finite second moment, `∫ ‖x‖² (Γ_t * m₀)(x) dx ≤ 2 ∫ ‖y‖² m₀ + 4 d t`. -/
theorem lintegral_sq_initTerm_le {m0 : (Fin d → ℝ) → ℝ} (h0 : ∀ y, 0 ≤ m0 y)
    (hm : Measurable m0) {M : ℝ} (hM : ∀ y, |m0 y| ≤ M) (hint : ∫ y, m0 y = 1)
    (h2 : Integrable (fun y => ‖y‖ ^ 2 * m0 y)) {t : ℝ} (ht : 0 < t) :
    ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2 * initTerm m0 x t) ≤
      ENNReal.ofReal (2 * (∫ y, ‖y‖ ^ 2 * m0 y) + 4 * d * t) := by
  have hI1 : Integrable m0 := Integrable.of_integral_ne_zero (by rw [hint]; norm_num)
  have hKm := measurable_heatD (d := d) t
  -- Step 1: write `‖x‖² (Γ_t * m₀)(x)` as a lintegral in `y`.
  have step1 : ∀ x, ENNReal.ofReal (‖x‖ ^ 2 * initTerm m0 x t) =
      ∫⁻ y, ENNReal.ofReal (‖x‖ ^ 2 * (m0 y * heatD (x - y) t)) := by
    intro x
    rw [initTerm_eq_integral_heatD _ ht, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal ((integrable_mul_heatD_sub hm hM ht x).const_mul _)
        (ae_of_all _ fun y => mul_nonneg (sq_nonneg _) (mul_nonneg (h0 y) (heatD_nonneg' ht _)))]
  -- Step 3: the inner integral for fixed `y`.
  have step3 : ∀ y, ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2 * (m0 y * heatD (x - y) t)) ≤
      ENNReal.ofReal (m0 y * (2 * ‖y‖ ^ 2 + 4 * d * t)) := by
    intro y
    have hg : Integrable (fun x => m0 y * (2 * ‖y‖ ^ 2 * heatD (x - y) t +
        2 * (‖x - y‖ ^ 2 * heatD (x - y) t))) :=
      ((((integrable_heatD' (d := d) ht).comp_sub_right y).const_mul _).add
        (((integrable_norm_sq_heatD (d := d) ht).comp_sub_right y).const_mul 2)).const_mul _
    calc ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2 * (m0 y * heatD (x - y) t))
        ≤ ∫⁻ x, ENNReal.ofReal (m0 y * (2 * ‖y‖ ^ 2 * heatD (x - y) t +
            2 * (‖x - y‖ ^ 2 * heatD (x - y) t))) := by
          refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
          have hK := heatD_nonneg' ht (x - y)
          have hn : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
            calc ‖x‖ = ‖y + (x - y)‖ := by rw [add_sub_cancel]
              _ ≤ ‖y‖ + ‖x - y‖ := norm_add_le _ _
          have hsq : ‖x‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * ‖x - y‖ ^ 2 := by
            nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg (x - y),
              sq_nonneg (‖y‖ - ‖x - y‖)]
          have := mul_le_mul_of_nonneg_right hsq (mul_nonneg (h0 y) hK)
          nlinarith [this]
      _ = ENNReal.ofReal (m0 y * (2 * ‖y‖ ^ 2 + 2 * ∫ v : Fin d → ℝ, ‖v‖ ^ 2 * heatD v t)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ fun x => mul_nonneg (h0 y)
            (add_nonneg (mul_nonneg (by positivity) (heatD_nonneg' ht _))
              (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (heatD_nonneg' ht _)))))]
          congr 1
          rw [integral_const_mul, integral_add
            (((integrable_heatD' (d := d) ht).comp_sub_right y).const_mul _)
            (((integrable_norm_sq_heatD (d := d) ht).comp_sub_right y).const_mul 2),
            integral_const_mul, integral_const_mul,
            integral_sub_right_eq_self (fun v => heatD v t) y, integral_heatD ht,
            integral_sub_right_eq_self (fun v => ‖v‖ ^ 2 * heatD v t) y, mul_one]
      _ ≤ ENNReal.ofReal (m0 y * (2 * ‖y‖ ^ 2 + 4 * d * t)) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (h0 y))
          linarith [integral_norm_sq_heatD_le (d := d) ht]
  have hmeas : AEMeasurable (Function.uncurry fun x y : Fin d → ℝ =>
      ENNReal.ofReal (‖x‖ ^ 2 * (m0 y * heatD (x - y) t))) (volume.prod volume) := by
    refine (ENNReal.measurable_ofReal.comp ?_).aemeasurable
    exact ((continuous_norm.pow 2).measurable.comp measurable_fst).mul
      ((hm.comp measurable_snd).mul (hKm.comp (measurable_fst.sub measurable_snd)))
  have hout : Integrable (fun y => m0 y * (2 * ‖y‖ ^ 2 + 4 * d * t)) := by
    have := (h2.const_mul 2).add (hI1.const_mul (4 * d * t))
    refine this.congr (ae_of_all _ fun y => ?_)
    simp only [Pi.add_apply]; ring
  calc ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2 * initTerm m0 x t)
      = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖x‖ ^ 2 * (m0 y * heatD (x - y) t)) := by
        simp_rw [step1]
    _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2 * (m0 y * heatD (x - y) t)) :=
        lintegral_lintegral_swap hmeas
    _ ≤ ∫⁻ y, ENNReal.ofReal (m0 y * (2 * ‖y‖ ^ 2 + 4 * d * t)) := lintegral_mono step3
    _ = ENNReal.ofReal (2 * (∫ y, ‖y‖ ^ 2 * m0 y) + 4 * d * t) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hout
          (ae_of_all _ fun y => mul_nonneg (h0 y) (by positivity))]
        congr 1
        have e : (fun y => m0 y * (2 * ‖y‖ ^ 2 + 4 * d * t)) =
            fun y => 2 * (‖y‖ ^ 2 * m0 y) + 4 * d * t * m0 y := by
          funext y; ring
        rw [e, integral_add (h2.const_mul 2) (hI1.const_mul _), integral_const_mul,
          integral_const_mul, hint, mul_one]


/-! ### Consequences for a classical solution -/

section Sol

variable {n : ℕ} {F G : (Fin (n + 1) → ℝ) → ProbabilityMeasure (Fin (n + 1) → ℝ) → ℝ}
  {m₀ : (Fin (n + 1) → ℝ) → ℝ} {T : ℝ} {u m : (Fin (n + 1) → ℝ) → ℝ → ℝ}
  {μ : ℝ → ProbabilityMeasure (Fin (n + 1) → ℝ)}

theorem continuous_sol_m₀ (h : IsMFGClassicalSolution F G m₀ T u m μ) (hT : 0 ≤ T) :
    Continuous m₀ := by
  have hc : Continuous fun y : Fin (n + 1) → ℝ => m y 0 :=
    h.2.1.comp_continuous (continuous_id.prodMk continuous_const)
      fun y => ⟨mem_univ _, le_rfl, hT⟩
  simpa only [h.2.2.2.2.2.2.2.1] using hc

theorem sol_m₀_nonneg (h : IsMFGClassicalSolution F G m₀ T u m μ) (hT : 0 ≤ T) (y) :
    0 ≤ m₀ y := by
  rw [← h.2.2.2.2.2.2.2.1 y]; exact (h.2.2.2.2.1 0 ⟨le_rfl, hT⟩).1 y

/-- **Gaussian domination of the density**: `m(x, t) ≤ e^{B + C₀ t/2} (Γ_t * m₀)(x)` on
`ℝᵈ × (0, T)`, when `F ≥ -C₀`, `|u| ≤ B` and `m₀ ≤ M₀`. -/
theorem sol_m_le_initTerm (h : IsMFGClassicalSolution F G m₀ T u m μ) (hT : 0 < T) {C₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (hF : ∀ x, ∀ t ∈ Ioo 0 T, -C₀ ≤ F x (μ t)) {B : ℝ}
    (hB : ∀ x, ∀ t ∈ Icc 0 T, |u x t| ≤ B) {M₀ : ℝ} (hm₀ : ∀ y, m₀ y ≤ M₀) :
    ∀ x, ∀ t ∈ Ioo 0 T, m x t ≤ Real.exp (B + C₀ / 2 * t) * initTerm m₀ x t := by
  intro x t ht
  have key := colePsi_le_initTerm h hT hC₀ hF hB hm₀ x t ht
  have h0 := sol_m₀_nonneg h hT.le
  have hψ0 : ∀ y, colePsi u m y 0 ≤ Real.exp (B / 2) * m₀ y := by
    intro y
    rw [colePsi, h.2.2.2.2.2.2.2.1 y, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (by linarith [(abs_le.1 (hB y 0 ⟨le_rfl, hT.le⟩)).2])) (h0 y)
  have hψ0nn : ∀ y, 0 ≤ colePsi u m y 0 := fun y => by
    rw [colePsi, h.2.2.2.2.2.2.2.1 y]; exact mul_nonneg (h0 y) (Real.exp_pos _).le
  have hM' : ∀ y, |m₀ y| ≤ M₀ := fun y => by rw [abs_of_nonneg (h0 y)]; exact hm₀ y
  have hI := initTerm_le_const_mul hψ0nn hψ0 (continuous_sol_m₀ h hT.le).measurable hM' ht.1 x
  have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hmx := (h.2.2.2.2.1 t htI).1 x
  have hut := abs_le.1 (hB x t htI)
  set P := m x t * Real.exp (u x t / 2) with hP
  set I := initTerm m₀ x t
  have hP0 : 0 ≤ P := mul_nonneg hmx (Real.exp_pos _).le
  have hmP : m x t ≤ Real.exp (B / 2) * P := by
    have e : m x t = P * Real.exp (-(u x t / 2)) := by
      rw [hP, mul_assoc, ← Real.exp_add]; simp
    rw [e, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hP0
  have hPI : P ≤ Real.exp (C₀ / 2 * t) * (Real.exp (B / 2) * I) := by
    have e : P = Real.exp (C₀ / 2 * t) * (Real.exp (-(C₀ / 2) * t) * P) := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (key.trans hI) (Real.exp_pos _).le
  calc m x t ≤ Real.exp (B / 2) * P := hmP
    _ ≤ Real.exp (B / 2) * (Real.exp (C₀ / 2 * t) * (Real.exp (B / 2) * I)) :=
        mul_le_mul_of_nonneg_left hPI (Real.exp_pos _).le
    _ = Real.exp (B + C₀ / 2 * t) * I := by
        rw [show B + C₀ / 2 * t = B / 2 + C₀ / 2 * t + B / 2 by ring, Real.exp_add,
          Real.exp_add]; ring

/-- **Sup bound**: `m(x, t) ≤ e^{B + C₀ T/2} M₀` on `ℝᵈ × (0, T)`. -/
theorem sol_m_le_sup (h : IsMFGClassicalSolution F G m₀ T u m μ) (hT : 0 < T) {C₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (hF : ∀ x, ∀ t ∈ Ioo 0 T, -C₀ ≤ F x (μ t)) {B : ℝ}
    (hB : ∀ x, ∀ t ∈ Icc 0 T, |u x t| ≤ B) {M₀ : ℝ} (hm₀ : ∀ y, m₀ y ≤ M₀) :
    ∀ x, ∀ t ∈ Ioo 0 T, m x t ≤ Real.exp (B + C₀ / 2 * T) * M₀ := by
  intro x t ht
  have h0 := sol_m₀_nonneg h hT.le
  have hI := initTerm_le_of_le h0 hm₀ ht.1 x
  have hI0 := initTerm_nonneg h0 ht.1 x
  calc m x t ≤ Real.exp (B + C₀ / 2 * t) * initTerm m₀ x t :=
        sol_m_le_initTerm h hT hC₀ hF hB hm₀ x t ht
    _ ≤ Real.exp (B + C₀ / 2 * T) * M₀ :=
        mul_le_mul (Real.exp_le_exp.2 (by nlinarith [ht.2])) hI hI0 (Real.exp_pos _).le

/-- The constant of the uniform second-moment bound. -/
noncomputable def momentK (n : ℕ) (B C₀ T M₂ : ℝ) : ℝ :=
  Real.exp (B + C₀ / 2 * T) * (2 * M₂ + 4 * (n + 1 : ℕ) * T)

/-- **Uniform second moments**: `∫ ‖x‖² m(x, t) dx ≤ e^{B + C₀ T/2} (2 ∫ ‖y‖² m₀ + 4 d T)` for every
`t ∈ [0, T)`. -/
theorem lintegral_sq_sol_m_le (h : IsMFGClassicalSolution F G m₀ T u m μ) (hT : 0 < T) {C₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (hF : ∀ x, ∀ t ∈ Ioo 0 T, -C₀ ≤ F x (μ t)) {B : ℝ}
    (hB : ∀ x, ∀ t ∈ Icc 0 T, |u x t| ≤ B) {M₀ : ℝ} (hm₀ : ∀ y, m₀ y ≤ M₀)
    (hint : ∫ y, m₀ y = 1) (h2 : Integrable (fun y => ‖y‖ ^ 2 * m₀ y)) :
    ∀ t ∈ Ico 0 T, ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2 * m x t) ≤
      ENNReal.ofReal (momentK n B C₀ T (∫ y, ‖y‖ ^ 2 * m₀ y)) := by
  intro t ht
  have h0 := sol_m₀_nonneg h hT.le
  have hM2 : 0 ≤ ∫ y, ‖y‖ ^ 2 * m₀ y :=
    integral_nonneg fun y => mul_nonneg (sq_nonneg _) (h0 y)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0 ⟨le_rfl, hT.le⟩)
  have hE : 1 ≤ Real.exp (B + C₀ / 2 * T) := Real.one_le_exp (by positivity)
  rcases eq_or_lt_of_le ht.1 with h00 | hpos
  · -- `t = 0`: the moment of `m₀` itself.
    subst h00
    have hI2 : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2 * m x 0) =
        ENNReal.ofReal (∫ y, ‖y‖ ^ 2 * m₀ y) := by
      simp_rw [h.2.2.2.2.2.2.2.1]
      rw [ofReal_integral_eq_lintegral_ofReal h2
        (ae_of_all _ fun y => mul_nonneg (sq_nonneg _) (h0 y))]
    rw [hI2]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold momentK
    have : (∫ y, ‖y‖ ^ 2 * m₀ y) ≤ 2 * (∫ y, ‖y‖ ^ 2 * m₀ y) + 4 * ((n + 1 : ℕ) : ℝ) * T := by
      have : (0 : ℝ) ≤ 4 * ((n + 1 : ℕ) : ℝ) * T := by positivity
      linarith
    calc (∫ y, ‖y‖ ^ 2 * m₀ y) ≤ 1 * (2 * (∫ y, ‖y‖ ^ 2 * m₀ y) + 4 * ((n + 1 : ℕ) : ℝ) * T) := by
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hE (by positivity)
  · have htI : t ∈ Ioo 0 T := ⟨hpos, ht.2⟩
    have hM' : ∀ y, |m₀ y| ≤ M₀ := fun y => by rw [abs_of_nonneg (h0 y)]; exact hm₀ y
    have hmom := lintegral_sq_initTerm_le h0 (continuous_sol_m₀ h hT.le).measurable hM' hint h2
      hpos
    have hE' : Real.exp (B + C₀ / 2 * t) ≤ Real.exp (B + C₀ / 2 * T) :=
      Real.exp_le_exp.2 (by nlinarith [ht.2])
    calc ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2 * m x t)
        ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (B + C₀ / 2 * T)) *
            ENNReal.ofReal (‖x‖ ^ 2 * initTerm m₀ x t) := by
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          refine ENNReal.ofReal_le_ofReal ?_
          have hm := sol_m_le_initTerm h hT hC₀ hF hB hm₀ x t htI
          have hI0 := initTerm_nonneg h0 hpos x
          have : m x t ≤ Real.exp (B + C₀ / 2 * T) * initTerm m₀ x t :=
            hm.trans (mul_le_mul_of_nonneg_right hE' hI0)
          nlinarith [sq_nonneg ‖x‖]
      _ = ENNReal.ofReal (Real.exp (B + C₀ / 2 * T)) *
            ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2 * initTerm m₀ x t) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.exp (B + C₀ / 2 * T)) *
            ENNReal.ofReal (2 * (∫ y, ‖y‖ ^ 2 * m₀ y) + 4 * ((n + 1 : ℕ) : ℝ) * T) := by
          gcongr
          refine hmom.trans (ENNReal.ofReal_le_ofReal ?_)
          have : (4 : ℝ) * ((n + 1 : ℕ) : ℝ) * t ≤ 4 * ((n + 1 : ℕ) : ℝ) * T := by
            have : (0 : ℝ) ≤ 4 * ((n + 1 : ℕ) : ℝ) := by positivity
            nlinarith [ht.2]
          linarith
      _ = ENNReal.ofReal (momentK n B C₀ T (∫ y, ‖y‖ ^ 2 * m₀ y)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; rfl

/-- **Uniform first-moment tails**: `∫_{‖x‖ ≥ R} ‖x‖ m(x, t) dx ≤ K / R` for every `t ∈ [0, T)`
and `R > 0`, with `K = momentK …` independent of `t` and `R`. -/
theorem lintegral_tail_sol_m_le (h : IsMFGClassicalSolution F G m₀ T u m μ) (hT : 0 < T)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hF : ∀ x, ∀ t ∈ Ioo 0 T, -C₀ ≤ F x (μ t)) {B : ℝ}
    (hB : ∀ x, ∀ t ∈ Icc 0 T, |u x t| ≤ B) {M₀ : ℝ} (hm₀ : ∀ y, m₀ y ≤ M₀)
    (hint : ∫ y, m₀ y = 1) (h2 : Integrable (fun y => ‖y‖ ^ 2 * m₀ y)) :
    ∀ t ∈ Ico 0 T, ∀ R > 0, ∫⁻ x in {x | R ≤ ‖x‖}, ENNReal.ofReal (‖x‖ * m x t) ≤
      ENNReal.ofReal (momentK n B C₀ T (∫ y, ‖y‖ ^ 2 * m₀ y) / R) := by
  intro t ht R hR
  have hS : MeasurableSet {x : Fin (n + 1) → ℝ | R ≤ ‖x‖} :=
    measurableSet_le measurable_const measurable_norm
  have hmt : ∀ x, 0 ≤ m x t := (h.2.2.2.2.1 t (Ico_subset_Icc_self ht)).1
  calc ∫⁻ x in {x | R ≤ ‖x‖}, ENNReal.ofReal (‖x‖ * m x t)
      ≤ ∫⁻ x in {x | R ≤ ‖x‖}, ENNReal.ofReal R⁻¹ * ENNReal.ofReal (‖x‖ ^ 2 * m x t) := by
        refine setLIntegral_mono' hS fun x hx => ?_
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hR.le)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hx' : R ≤ ‖x‖ := hx
        have : ‖x‖ ≤ R⁻¹ * ‖x‖ ^ 2 := by
          rw [sq, ← mul_assoc]
          calc ‖x‖ = 1 * ‖x‖ := (one_mul _).symm
            _ ≤ R⁻¹ * ‖x‖ * ‖x‖ := by
              gcongr
              rw [inv_mul_eq_div, one_le_div hR]; exact hx'
        nlinarith [hmt x]
    _ ≤ ∫⁻ x, ENNReal.ofReal R⁻¹ * ENNReal.ofReal (‖x‖ ^ 2 * m x t) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal R⁻¹ * ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2 * m x t) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal R⁻¹ * ENNReal.ofReal (momentK n B C₀ T (∫ y, ‖y‖ ^ 2 * m₀ y)) := by
        gcongr; exact lintegral_sq_sol_m_le h hT hC₀ hF hB hm₀ hint h2 t ht
    _ = _ := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hR.le), div_eq_inv_mul]


theorem continuous_sol_m_slice (h : IsMFGClassicalSolution F G m₀ T u m μ) {s : ℝ}
    (hs : s ∈ Icc 0 T) : Continuous fun y : Fin (n + 1) → ℝ => m y s :=
  h.2.1.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨mem_univ _, hs⟩

/-- The uniform second-moment bound holds on the closed interval `[0, T]` (at `t = T` by Fatou
and the joint continuity of `m`). -/
theorem lintegral_sq_sol_m_le_Icc (h : IsMFGClassicalSolution F G m₀ T u m μ) (hT : 0 < T)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hF : ∀ x, ∀ t ∈ Ioo 0 T, -C₀ ≤ F x (μ t)) {B : ℝ}
    (hB : ∀ x, ∀ t ∈ Icc 0 T, |u x t| ≤ B) {M₀ : ℝ} (hm₀ : ∀ y, m₀ y ≤ M₀)
    (hint : ∫ y, m₀ y = 1) (h2 : Integrable (fun y => ‖y‖ ^ 2 * m₀ y)) :
    ∀ t ∈ Icc 0 T, ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2 * m x t) ≤
      ENNReal.ofReal (momentK n B C₀ T (∫ y, ‖y‖ ^ 2 * m₀ y)) := by
  intro t ht
  rcases eq_or_lt_of_le ht.2 with htT | htT
  swap
  · exact lintegral_sq_sol_m_le h hT hC₀ hF hB hm₀ hint h2 t ⟨ht.1, htT⟩
  subst htT
  set s : ℕ → ℝ := fun k => t - t / (k + 2) with hs
  have hsI : ∀ k, s k ∈ Ico 0 t := by
    intro k
    have hk : (0 : ℝ) < k + 2 := by positivity
    have h1 : t / (k + 2) ≤ t := div_le_self hT.le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    exact ⟨by rw [hs]; linarith, by rw [hs]; linarith [div_pos hT hk]⟩
  have hs_t : Tendsto s atTop (𝓝 t) := by
    have : Tendsto (fun k : ℕ => t / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub this
  have hpt : ∀ x, Tendsto (fun k => ENNReal.ofReal (‖x‖ ^ 2 * m x (s k))) atTop
      (𝓝 (ENNReal.ofReal (‖x‖ ^ 2 * m x t))) := by
    intro x
    have hc := h.2.1 (x, t) ⟨mem_univ _, ht⟩
    have hq : Tendsto (fun k => ((x, s k) : (Fin (n + 1) → ℝ) × ℝ)) atTop
        (𝓝[univ ×ˢ Icc 0 t] (x, t)) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds hs_t,
        Eventually.of_forall fun k => ⟨mem_univ _, Ico_subset_Icc_self (hsI k)⟩⟩
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      ((tendsto_const_nhds.mul (hc.tendsto.comp hq)))
  have hmeas : ∀ k, Measurable fun x : Fin (n + 1) → ℝ => ENNReal.ofReal (‖x‖ ^ 2 * m x (s k)) :=
    fun k => ENNReal.measurable_ofReal.comp ((continuous_norm.pow 2).measurable.mul
      (continuous_sol_m_slice h (Ico_subset_Icc_self (hsI k))).measurable)
  calc ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2 * m x t)
      = ∫⁻ x, liminf (fun k => ENNReal.ofReal (‖x‖ ^ 2 * m x (s k))) atTop := by
        refine lintegral_congr fun x => ?_
        exact ((hpt x).liminf_eq).symm
    _ ≤ liminf (fun k => ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2 * m x (s k))) atTop :=
        lintegral_liminf_le hmeas
    _ ≤ ENNReal.ofReal (momentK n B C₀ t (∫ y, ‖y‖ ^ 2 * m₀ y)) :=
        liminf_le_of_frequently_le' (Frequently.of_forall fun k =>
          lintegral_sq_sol_m_le h hT hC₀ hF hB hm₀ hint h2 (s k) (hsI k))

/-- Uniform first-moment tails on the closed interval:
`∫_{‖x‖ ≥ R} ‖x‖ m(x, t) dx ≤ K / R` for every `t ∈ [0, T]`
and `R > 0`, with `K = momentK …` independent of `t` and `R`. -/
theorem lintegral_tail_sol_m_le_Icc (h : IsMFGClassicalSolution F G m₀ T u m μ) (hT : 0 < T)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hF : ∀ x, ∀ t ∈ Ioo 0 T, -C₀ ≤ F x (μ t)) {B : ℝ}
    (hB : ∀ x, ∀ t ∈ Icc 0 T, |u x t| ≤ B) {M₀ : ℝ} (hm₀ : ∀ y, m₀ y ≤ M₀)
    (hint : ∫ y, m₀ y = 1) (h2 : Integrable (fun y => ‖y‖ ^ 2 * m₀ y)) :
    ∀ t ∈ Icc 0 T, ∀ R > 0, ∫⁻ x in {x | R ≤ ‖x‖}, ENNReal.ofReal (‖x‖ * m x t) ≤
      ENNReal.ofReal (momentK n B C₀ T (∫ y, ‖y‖ ^ 2 * m₀ y) / R) := by
  intro t ht R hR
  have hS : MeasurableSet {x : Fin (n + 1) → ℝ | R ≤ ‖x‖} :=
    measurableSet_le measurable_const measurable_norm
  have hmt : ∀ x, 0 ≤ m x t := (h.2.2.2.2.1 t (ht)).1
  calc ∫⁻ x in {x | R ≤ ‖x‖}, ENNReal.ofReal (‖x‖ * m x t)
      ≤ ∫⁻ x in {x | R ≤ ‖x‖}, ENNReal.ofReal R⁻¹ * ENNReal.ofReal (‖x‖ ^ 2 * m x t) := by
        refine setLIntegral_mono' hS fun x hx => ?_
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hR.le)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hx' : R ≤ ‖x‖ := hx
        have : ‖x‖ ≤ R⁻¹ * ‖x‖ ^ 2 := by
          rw [sq, ← mul_assoc]
          calc ‖x‖ = 1 * ‖x‖ := (one_mul _).symm
            _ ≤ R⁻¹ * ‖x‖ * ‖x‖ := by
              gcongr
              rw [inv_mul_eq_div, one_le_div hR]; exact hx'
        nlinarith [hmt x]
    _ ≤ ∫⁻ x, ENNReal.ofReal R⁻¹ * ENNReal.ofReal (‖x‖ ^ 2 * m x t) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal R⁻¹ * ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2 * m x t) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal R⁻¹ * ENNReal.ofReal (momentK n B C₀ T (∫ y, ‖y‖ ^ 2 * m₀ y)) := by
        gcongr; exact lintegral_sq_sol_m_le_Icc h hT hC₀ hF hB hm₀ hint h2 t ht
    _ = _ := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hR.le), div_eq_inv_mul]

/-- **Step A consequences from the Wanted hypotheses** (`hFb`, `hm₀`, `hbd` of
`MeanFieldGameSystemWanted.isMFGClassicalSolution_unique`, verbatim): the density of a classical
solution is bounded on `ℝᵈ × (0, T)`, has second moments bounded uniformly in `t ∈ [0, T]`, and
first-moment tails `∫_{‖x‖ ≥ R} ‖x‖ m(x, t) dx ≤ K / R` uniformly in `t ∈ [0, T]`. -/
theorem stepA_of_wanted (h : IsMFGClassicalSolution F G m₀ T u m μ) (hT : 0 < T) (C₀ : ℝ)
    (hFb : ∀ x (μ : ProbabilityMeasure (Fin (n + 1) → ℝ)),
      Integrable (fun y => ‖y‖) (μ : Measure (Fin (n + 1) → ℝ)) → |F x μ| ≤ C₀)
    (hm₀ : (∀ x, 0 ≤ m₀ x) ∧ ∫ x, m₀ x = 1 ∧
      (∃ α ∈ Ioc (0 : ℝ) 1, ∃ C, ∀ x y, |m₀ x - m₀ y| ≤ C * ‖x - y‖ ^ α) ∧
      Integrable (fun x => ‖x‖ ^ 2 * m₀ x))
    (hbd : ∃ B, ∀ x, (∀ t ∈ Icc 0 T, |u x t| ≤ B) ∧
      ∀ t ∈ Ioo 0 T, ‖grad (fun y => u y t) x‖ ≤ B) :
    (∃ M, ∀ x, ∀ t ∈ Ioo 0 T, m x t ≤ M) ∧
    (∃ K, ∀ t ∈ Icc 0 T, ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2 * m x t) ≤ ENNReal.ofReal K) ∧
    (∃ K, ∀ t ∈ Icc 0 T, ∀ R > 0,
      ∫⁻ x in {x | R ≤ ‖x‖}, ENNReal.ofReal (‖x‖ * m x t) ≤ ENNReal.ofReal (K / R)) := by
  obtain ⟨B, hB⟩ := hbd
  obtain ⟨h0, hint, ⟨α, hα, C, hC⟩, h2⟩ := hm₀
  have hFt : ∀ x, ∀ t ∈ Ioo 0 T, |F x (μ t)| ≤ C₀ := fun x t ht =>
    hFb x (μ t) (h.2.2.2.2.1 t (Ioo_subset_Icc_self ht)).2.2
  have hC₀ : 0 ≤ C₀ :=
    (abs_nonneg _).trans (hFt 0 (T / 2) ⟨by linarith, by linarith⟩)
  have hF : ∀ x, ∀ t ∈ Ioo 0 T, -C₀ ≤ F x (μ t) := fun x t ht => (abs_le.1 (hFt x t ht)).1
  have hB' : ∀ x, ∀ t ∈ Icc 0 T, |u x t| ≤ B := fun x t ht => (hB x).1 t ht
  have hM := le_of_holder_integral h0 hint hα.1 hC
  exact ⟨⟨_, sol_m_le_sup h hT hC₀ hF hB' hM⟩,
    ⟨_, lintegral_sq_sol_m_le_Icc h hT hC₀ hF hB' hM hint h2⟩,
    ⟨_, lintegral_tail_sol_m_le_Icc h hT hC₀ hF hB' hM hint h2⟩⟩

end Sol

end MathlibExt.GameTheory.MFGUniqueness
