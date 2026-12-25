/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12ConvolutionTorus3D

/-!
# RC1 rung 2: the circle factor of the (3.10) convolution bound (Steps 4-6 of the paper proof)

`circK ζ = ∫_{σ ∈ (-π,π)} ∫_0^{1/2} (max(r, β_ζ(σ)/2))⁻¹ dr dσ`, with
`β_ζ(σ) = dist(e^{iσ}, S + ζ)`, is bounded by `2π(1 + 3 log(2 + s) + log⁺(1/s))`,
`s = max(|ζ₁|, ‖ζ₂‖)`, for every `ζ ≠ 0` (`circK_le`).

Route: `∫_0^{1/2} (max(r,a))⁻¹ ≤ 1 + log⁺(1/(2a))`; `β ≥ |ζ₁|`; and
`β ≥ ‖q(e^{iσ})‖/(2 + ‖ζ₂‖)` with `q(w) = conj z w² - |z|² w + z` (`z = ζ₂`), whose circle average
of `log⁺ ‖q‖⁻¹` is at most `log max(1, 2|z| + |z|²) - log |z|` by Jensen's formula.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12ConvolutionBound3D

open MeasureTheory Real Set
open scoped ENNReal

/-- `∫_0^{1/2} (max(r, a))⁻¹ dr ≤ 1 + log⁺(1/(2a))` for `a > 0`. -/
theorem lintegral_Ioo_inv_max_le {a : ℝ} (ha : 0 < a) :
    ∫⁻ r in Ioo (0 : ℝ) (1 / 2), (ENNReal.ofReal (max r a))⁻¹
      ≤ ENNReal.ofReal (1 + log⁺ (1 / (2 * a))) := by
  have hpt : ∀ r, (ENNReal.ofReal (max r a))⁻¹ ≤ (ENNReal.ofReal a)⁻¹ := fun r =>
    ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  rcases le_or_gt (1 / 2) a with h | h
  · calc ∫⁻ r in Ioo (0 : ℝ) (1 / 2), (ENNReal.ofReal (max r a))⁻¹
        ≤ ∫⁻ r in Ioo (0 : ℝ) (1 / 2), (ENNReal.ofReal a)⁻¹ := lintegral_mono hpt
      _ = (ENNReal.ofReal a)⁻¹ * ENNReal.ofReal (1 / 2) := by
          rw [setLIntegral_const, Real.volume_Ioo]; norm_num
      _ ≤ ENNReal.ofReal 1 := by
          rw [← ENNReal.ofReal_inv_of_pos ha, ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          rw [inv_mul_le_iff₀ ha]; linarith
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith [Real.posLog_nonneg (x := 1 / (2 * a))])
  · have hsub : Ioo (0 : ℝ) (1 / 2) ⊆ Ioc 0 a ∪ Ioo a (1 / 2) := by
      intro r hr
      rcases le_or_gt r a with h' | h'
      · exact Or.inl ⟨hr.1, h'⟩
      · exact Or.inr ⟨h', hr.2⟩
    have h1 : ∫⁻ r in Ioc 0 a, (ENNReal.ofReal (max r a))⁻¹ ≤ ENNReal.ofReal 1 := by
      calc ∫⁻ r in Ioc 0 a, (ENNReal.ofReal (max r a))⁻¹
          ≤ ∫⁻ r in Ioc 0 a, (ENNReal.ofReal a)⁻¹ := lintegral_mono hpt
        _ = ENNReal.ofReal 1 := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_inv_of_pos ha,
            ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ ha.ne']
    have h2 : ∫⁻ r in Ioo a (1 / 2), (ENNReal.ofReal (max r a))⁻¹
        = ENNReal.ofReal (log (1 / (2 * a))) := by
      have hc : ∀ r ∈ Ioo a (1 / 2), (ENNReal.ofReal (max r a))⁻¹ = ENNReal.ofReal r⁻¹ := by
        intro r hr
        rw [max_eq_left hr.1.le, ENNReal.ofReal_inv_of_pos (ha.trans hr.1)]
      rw [setLIntegral_congr_fun measurableSet_Ioo hc, ← ofReal_integral_eq_lintegral_ofReal]
      · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h.le, integral_inv_of_pos ha (by norm_num)]
        congr 1; field_simp
      · exact (continuousOn_inv₀.mono (fun x (hx : x ∈ Icc a (1 / 2)) =>
          (ha.trans_le hx.1).ne')).integrableOn_Icc
          |>.mono_set Ioo_subset_Icc_self
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        exact inv_nonneg.2 (ha.trans hr.1).le
    calc ∫⁻ r in Ioo (0 : ℝ) (1 / 2), (ENNReal.ofReal (max r a))⁻¹
        ≤ ∫⁻ r in Ioc 0 a ∪ Ioo a (1 / 2), (ENNReal.ofReal (max r a))⁻¹ := lintegral_mono_set hsub
      _ ≤ _ := lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal (log (1 / (2 * a))) := add_le_add h1 h2.le
      _ = ENNReal.ofReal (1 + log (1 / (2 * a))) := by
          rw [ENNReal.ofReal_add (by norm_num) (Real.log_nonneg (by
            rw [le_div_iff₀ (by positivity)]; linarith))]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          have : log (1 / (2 * a)) ≤ log⁺ (1 / (2 * a)) := by
            rw [Real.posLog_apply]; exact le_max_right _ _
          linarith)

/-! ## The polynomial `q_z(w) = conj z · w² - |z|² w + z` -/

/-- `q_z(w) = conj z · w² - |z|² w + z`; on the unit circle `‖q_z(e)‖ = |‖e - z‖² - 1|`. -/
def qz (z w : ℂ) : ℂ := (starRingEnd ℂ) z * w ^ 2 - (Complex.normSq z : ℂ) * w + z

theorem qz_differentiable (z : ℂ) : Differentiable ℂ (qz z) := by
  unfold qz; fun_prop

theorem cyl_one_eq_circleMap (σ : ℝ) : cyl 1 σ = circleMap 0 1 σ := by
  simp [cyl, circleMap, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

theorem norm_qz {z e : ℂ} (he : ‖e‖ = 1) : ‖qz z e‖ = |‖e - z‖ ^ 2 - 1| := by
  have hee : e * (starRingEnd ℂ) e = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he]; simp
  have hzz : z * (starRingEnd ℂ) z = (Complex.normSq z : ℂ) := Complex.mul_conj z
  have key : qz z e = -e * ((e - z) * (starRingEnd ℂ) (e - z) - 1) := by
    unfold qz
    rw [map_sub]
    linear_combination e * hzz + (e - z) * hee
  rw [key, Complex.mul_conj, norm_mul, norm_neg, he, one_mul, Complex.normSq_eq_norm_sq]
  rw [show ((‖e - z‖ ^ 2 : ℝ) : ℂ) - 1 = ((‖e - z‖ ^ 2 - 1 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs]

theorem norm_qz_le {z e : ℂ} (he : ‖e‖ = 1) : ‖qz z e‖ ≤ 2 * ‖z‖ + ‖z‖ ^ 2 := by
  unfold qz
  calc ‖(starRingEnd ℂ) z * e ^ 2 - (Complex.normSq z : ℂ) * e + z‖
      ≤ ‖(starRingEnd ℂ) z * e ^ 2‖ + ‖(Complex.normSq z : ℂ) * e‖ + ‖z‖ := by
        refine (norm_add_le _ _).trans ?_; gcongr; exact norm_sub_le _ _
    _ = 2 * ‖z‖ + ‖z‖ ^ 2 := by
        rw [norm_mul, norm_mul, norm_pow, he, Complex.norm_conj, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (Complex.normSq_nonneg z), Complex.normSq_eq_norm_sq]
        ring

/-- Lower bounds for `β_ζ(σ) = dist(e^{iσ}, S + ζ)`. -/
theorem βc_ge_fst (ζ : ℝ × ℂ) (σ : ℝ) : |ζ.1| ≤ βc ζ σ := by
  rw [βc, tδ, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  simp [γc]; nlinarith [sq_nonneg (‖cyl 1 σ - ζ.2‖ - 1)]

theorem βc_ge_qz (ζ : ℝ × ℂ) (σ : ℝ) : ‖qz ζ.2 (cyl 1 σ)‖ / (2 + ‖ζ.2‖) ≤ βc ζ σ := by
  have he : ‖cyl 1 σ‖ = 1 := by rw [norm_cyl_any]; simp
  have h1 : |‖cyl 1 σ - ζ.2‖ - 1| ≤ βc ζ σ := by
    rw [βc, tδ, ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    simp [γc]; nlinarith [sq_nonneg ζ.1]
  have hd : ‖cyl 1 σ - ζ.2‖ ≤ 1 + ‖ζ.2‖ := by
    refine (norm_sub_le _ _).trans ?_; rw [he]
  have hpos : 0 < 2 + ‖ζ.2‖ := by positivity
  rw [div_le_iff₀ hpos, norm_qz he]
  have : |‖cyl 1 σ - ζ.2‖ ^ 2 - 1| = |‖cyl 1 σ - ζ.2‖ - 1| * (‖cyl 1 σ - ζ.2‖ + 1) := by
    rw [show ‖cyl 1 σ - ζ.2‖ ^ 2 - 1 = (‖cyl 1 σ - ζ.2‖ - 1) * (‖cyl 1 σ - ζ.2‖ + 1) by ring,
      abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖cyl 1 σ - ζ.2‖ + 1)]
  rw [this]
  calc |‖cyl 1 σ - ζ.2‖ - 1| * (‖cyl 1 σ - ζ.2‖ + 1)
      ≤ βc ζ σ * (2 + ‖ζ.2‖) := by
        apply mul_le_mul h1 (by linarith) (by positivity) ((abs_nonneg _).trans h1)

/-- Jensen's formula for `q_z`: `log ‖z‖ ≤ ⨍ log ‖q_z‖`. -/
theorem circleAverage_log_norm_qz_ge {z : ℂ} (hz : z ≠ 0) :
    Real.log ‖z‖ ≤ circleAverage (fun w => Real.log ‖qz z w‖) 0 1 := by
  have h0 : qz z 0 = z := by simp [qz]
  rw [AnalyticOnNhd.circleAverage_log_norm (fun w _ => (qz_differentiable z).analyticAt w)
    (by rw [h0]; exact hz), h0]
  refine le_add_of_nonneg_left (finsum_nonneg fun u => ?_)
  by_cases hu : u ∈ Metric.closedBall (0 : ℂ) |(1 : ℝ)|
  · apply mul_nonneg
    · exact_mod_cast
        (MeromorphicOn.AnalyticOnNhd.divisor_nonneg
          (fun w _ => (qz_differentiable z).analyticAt w)) u
    · rw [Metric.mem_closedBall, dist_zero_right, abs_one] at hu
      rw [one_mul, zero_sub, norm_neg]
      rcases eq_or_lt_of_le (norm_nonneg u) with h | h
      · rw [← h, inv_zero, Real.log_zero]
      · exact Real.log_nonneg (one_le_inv_iff₀.mpr ⟨h, hu⟩)
  · have : MeromorphicOn.divisor (qz z) (Metric.closedBall (0 : ℂ) |(1 : ℝ)|) u = 0 :=
      Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu
    simp [this]

theorem circleAverage_posLog_inv_qz_le {z : ℂ} (hz : z ≠ 0) :
    circleAverage (fun w => log⁺ ‖qz z w‖⁻¹) 0 1
      ≤ Real.log (max 1 (2 * ‖z‖ + ‖z‖ ^ 2)) - Real.log ‖z‖ := by
  have hi1 : CircleIntegrable (fun w => log⁺ ‖qz z w‖) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one
      (continuous_posLog.comp (qz_differentiable z).continuous.norm).continuousOn
  have hi2 : CircleIntegrable (fun w => Real.log ‖qz z w‖) 0 1 :=
    MeromorphicOn.circleIntegrable_log_norm
      (fun w _ => ((qz_differentiable z).analyticAt w).meromorphicAt)
  have hfun : (fun w => log⁺ ‖qz z w‖⁻¹)
      = (fun w => log⁺ ‖qz z w‖) - (fun w => Real.log ‖qz z w‖) := by
    funext w; simp only [Pi.sub_apply]; linarith [Real.posLog_sub_posLog_inv (x := ‖qz z w‖)]
  rw [hfun, circleAverage_sub hi1 hi2]
  have h1 : circleAverage (fun w => log⁺ ‖qz z w‖) 0 1 ≤ Real.log (max 1 (2 * ‖z‖ + ‖z‖ ^ 2)) := by
    apply circleAverage_mono_on_of_le_circle hi1
    intro w hw
    rw [mem_sphere_iff_norm, sub_zero, abs_one] at hw
    rw [Real.posLog_eq_log_max_one (norm_nonneg _)]
    exact Real.log_le_log (by positivity) (max_le_max le_rfl (norm_qz_le hw))
  linarith [circleAverage_log_norm_qz_ge hz]

/-- The `σ`-integral over `(-π, π)` of a nonnegative circle-integrable function is `2π` times its
circle average. -/
theorem lintegral_Ioo_cyl_eq (F : ℂ → ℝ) (hF : CircleIntegrable F 0 1) (h0 : ∀ w, 0 ≤ F w) :
    ∫⁻ σ in Ioo (-π) π, ENNReal.ofReal (F (cyl 1 σ))
      = ENNReal.ofReal (2 * π * circleAverage F 0 1) := by
  have t₀ : (fun θ ↦ F (circleMap 0 1 θ)).Periodic (2 * π) :=
    fun x ↦ by simp [periodic_circleMap 0 1 x]
  have hii : IntervalIntegrable (fun θ ↦ F (circleMap 0 1 θ)) volume (-π) π :=
    t₀.intervalIntegrable₀ (by positivity) hF (-π) π
  simp_rw [cyl_one_eq_circleMap]
  rw [← ofReal_integral_eq_lintegral_ofReal ((hii.1).mono_set Ioo_subset_Ioc_self)
    (Filter.Eventually.of_forall fun _ => h0 _)]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos]),
    circleAverage_def, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have := t₀.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at this
  exact this

/-- `q_z ∘ e^{iσ}` vanishes only on a null set of `σ ∈ (-π, π)` when `z ≠ 0`. -/
theorem ae_qz_ne_zero {z : ℂ} (hz : z ≠ 0) :
    ∀ᵐ σ ∂(volume.restrict (Ioo (-π) π)), qz z (cyl 1 σ) ≠ 0 := by
  classical
  let P : Polynomial ℂ := Polynomial.C ((starRingEnd ℂ) z) * Polynomial.X ^ 2
    - Polynomial.C (Complex.normSq z : ℂ) * Polynomial.X + Polynomial.C z
  have hP : ∀ w, P.eval w = qz z w := by intro w; simp [P, qz]
  have hP0 : P ≠ 0 := by
    intro h
    have : P.coeff 0 = z := by simp [P, Polynomial.coeff_X, Polynomial.coeff_C]
    rw [h, Polynomial.coeff_zero] at this; exact hz this.symm
  let T : Set ℝ := {σ | σ ∈ Ioo (-π) π ∧ qz z (cyl 1 σ) = 0}
  have hfin : T.Finite := by
    apply Set.Finite.of_finite_image (f := fun σ => cyl 1 σ)
    · apply (P.roots.toFinset.finite_toSet).subset
      rintro _ ⟨σ, hσ, rfl⟩
      simp only [Finset.mem_coe, Multiset.mem_toFinset]
      rw [Polynomial.mem_roots hP0, Polynomial.IsRoot, hP]; exact hσ.2
    · intro σ₁ h₁ σ₂ h₂ h
      have := congrArg Complex.arg h
      simp only at this
      rwa [arg_cyl one_pos h₁.1, arg_cyl one_pos h₂.1] at this
  have h0 : volume T = 0 := hfin.measure_zero _
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with σ hσ hσI
  exact fun hq => hσ ⟨hσI, hq⟩

theorem inner_le_posLog {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ r in Ioo (0 : ℝ) (1 / 2), (ENNReal.ofReal (max r (b / 2)))⁻¹
      ≤ ENNReal.ofReal (1 + log⁺ (1 / a)) := by
  have hb : 0 < b := ha.trans_le hab
  refine (lintegral_Ioo_inv_max_le (by linarith : 0 < b / 2)).trans (ENNReal.ofReal_le_ofReal ?_)
  have e : 1 / (2 * (b / 2)) = 1 / b := by congr 1; ring
  rw [e]
  have := Real.posLog_le_posLog (x := 1 / b) (y := 1 / a)
    (by have := one_div_pos.2 hb; linarith) (one_div_le_one_div_of_le ha hab)
  linarith

/-- **Steps 4-6.** The circle factor: `K_ζ ≤ 2π(1 + 3 log(2 + s) + log⁺(1/s))`, `s = max(|ζ₁|, ‖ζ₂‖)`. -/
theorem circK_le (ζ : ℝ × ℂ) (hζ : ζ ≠ 0) :
    circK ζ ≤ ENNReal.ofReal (2 * π * (1 + 3 * Real.log (2 + max |ζ.1| ‖ζ.2‖)
      + log⁺ (1 / max |ζ.1| ‖ζ.2‖))) := by
  set s := max |ζ.1| ‖ζ.2‖ with hs
  have hs0 : 0 < s := by
    rcases lt_or_eq_of_le (le_max_left |ζ.1| ‖ζ.2‖) with h | h
    · exact lt_of_le_of_lt (abs_nonneg _) h
    · by_contra hn
      have h1 : ζ.1 = 0 := abs_eq_zero.1 (le_antisymm (by rw [h]; linarith) (abs_nonneg _))
      have h2 : ζ.2 = 0 := norm_eq_zero.1 (le_antisymm (by linarith [le_max_right |ζ.1| ‖ζ.2‖])
        (norm_nonneg _))
      exact hζ (Prod.ext h1 h2)
  have hlog2 : 0 ≤ Real.log (2 + s) := Real.log_nonneg (by linarith)
  have hvol : volume (Ioo (-π) π) = ENNReal.ofReal (2 * π) := by
    rw [Real.volume_Ioo]; congr 1; ring
  rcases le_or_gt ‖ζ.2‖ |ζ.1| with hA | hB
  · -- the circle `S + ζ` is far in the normal direction: `β ≥ |ζ₁| = s`
    have hsA : s = |ζ.1| := max_eq_left hA
    calc circK ζ ≤ ∫⁻ σ in Ioo (-π) π, ENNReal.ofReal (1 + log⁺ (1 / s)) := by
          apply lintegral_mono; intro σ
          exact inner_le_posLog hs0 (hsA ▸ βc_ge_fst ζ σ)
      _ = ENNReal.ofReal (2 * π * (1 + log⁺ (1 / s))) := by
          rw [setLIntegral_const, hvol, ← ENNReal.ofReal_mul
            (by linarith [Real.posLog_nonneg (x := 1 / s)]), mul_comm]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [pi_pos])
  · -- otherwise use `β ≥ ‖q‖/(2 + ‖z‖)` and Jensen
    have hsB : s = ‖ζ.2‖ := max_eq_right hB.le
    have hz : ζ.2 ≠ 0 := norm_pos_iff.1 (by linarith [abs_nonneg ζ.1])
    set z := ζ.2
    have hpt : ∀ᵐ σ ∂(volume.restrict (Ioo (-π) π)),
        ∫⁻ r in Ioo (0 : ℝ) (1 / 2), (ENNReal.ofReal (max r (βc ζ σ / 2)))⁻¹
          ≤ ENNReal.ofReal (1 + Real.log (2 + s)) + ENNReal.ofReal (log⁺ ‖qz z (cyl 1 σ)‖⁻¹) := by
      filter_upwards [ae_qz_ne_zero hz] with σ hq
      have hqpos : 0 < ‖qz z (cyl 1 σ)‖ := norm_pos_iff.2 hq
      have hA : 0 < ‖qz z (cyl 1 σ)‖ / (2 + s) := by positivity
      refine (inner_le_posLog hA (hsB ▸ βc_ge_qz ζ σ)).trans ?_
      rw [← ENNReal.ofReal_add (by linarith) Real.posLog_nonneg]
      apply ENNReal.ofReal_le_ofReal
      have h1 : 1 / (‖qz z (cyl 1 σ)‖ / (2 + s)) = (2 + s) * ‖qz z (cyl 1 σ)‖⁻¹ := by
        field_simp
      have h2 := Real.posLog_mul (x := 2 + s) (y := ‖qz z (cyl 1 σ)‖⁻¹)
      rw [Real.posLog_eq_log (x := 2 + s) (by rw [abs_of_pos (by linarith)]; linarith)] at h2
      rw [h1]; linarith
    have hF : CircleIntegrable (fun w => log⁺ ‖qz z w‖⁻¹) 0 1 := by
      have hi1 : CircleIntegrable (fun w => log⁺ ‖qz z w‖) 0 1 :=
        ContinuousOn.circleIntegrable zero_le_one
          (continuous_posLog.comp (qz_differentiable z).continuous.norm).continuousOn
      have hi2 : CircleIntegrable (fun w => Real.log ‖qz z w‖) 0 1 :=
        MeromorphicOn.circleIntegrable_log_norm
          (fun w _ => ((qz_differentiable z).analyticAt w).meromorphicAt)
      have hfun : (fun w => log⁺ ‖qz z w‖⁻¹)
          = (fun w => log⁺ ‖qz z w‖) - (fun w => Real.log ‖qz z w‖) := by
        funext w; simp only [Pi.sub_apply]; linarith [Real.posLog_sub_posLog_inv (x := ‖qz z w‖)]
      rw [hfun]; exact hi1.sub hi2
    have hcA := circleAverage_posLog_inv_qz_le hz
    have hmax : max 1 (2 * ‖z‖ + ‖z‖ ^ 2) ≤ (2 + s) ^ 2 := by
      rw [← hsB]; exact max_le (by nlinarith) (by nlinarith)
    have hlogmax : Real.log (max 1 (2 * ‖z‖ + ‖z‖ ^ 2)) ≤ 2 * Real.log (2 + s) :=
      calc Real.log (max 1 (2 * ‖z‖ + ‖z‖ ^ 2)) ≤ Real.log ((2 + s) ^ 2) :=
            Real.log_le_log (by positivity) hmax
        _ = 2 * Real.log (2 + s) := by rw [Real.log_pow]; norm_num
    have hlogs : -Real.log ‖z‖ ≤ log⁺ (1 / s) := by
      have e : Real.log (1 / s) = -Real.log s := by rw [one_div, Real.log_inv]
      have : Real.log (1 / s) ≤ log⁺ (1 / s) := by rw [Real.posLog_apply]; exact le_max_right _ _
      rw [← hsB]; linarith
    have hcA0 : 0 ≤ circleAverage (fun w => log⁺ ‖qz z w‖⁻¹) 0 1 :=
      circleAverage_nonneg_of_nonneg (fun w _ => Real.posLog_nonneg)
    calc circK ζ ≤ ∫⁻ σ in Ioo (-π) π, (ENNReal.ofReal (1 + Real.log (2 + s))
          + ENNReal.ofReal (log⁺ ‖qz z (cyl 1 σ)‖⁻¹)) := lintegral_mono_ae hpt
      _ = ENNReal.ofReal (1 + Real.log (2 + s)) * ENNReal.ofReal (2 * π)
          + ENNReal.ofReal (2 * π * circleAverage (fun w => log⁺ ‖qz z w‖⁻¹) 0 1) := by
          rw [lintegral_add_left measurable_const, setLIntegral_const, hvol,
            lintegral_Ioo_cyl_eq _ hF (fun w => Real.posLog_nonneg)]
      _ = ENNReal.ofReal (2 * π * (1 + Real.log (2 + s))
          + 2 * π * circleAverage (fun w => log⁺ ‖qz z w‖⁻¹) 0 1) := by
          rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add
            (by nlinarith [pi_pos]) (by nlinarith [pi_pos])]
          congr 1; ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [pi_pos])

end MathlibExt.Analysis.Scattering.W12ConvolutionBound3D

end
