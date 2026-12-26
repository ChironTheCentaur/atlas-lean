/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugePot3D

/-!
# MS8a-G3a: `W^{σ,3}` bounds for the finite gauge, uniform in the scales

For `H` vanishing off `closedBall 0 R` and `0 < σ < 1`, with constants independent of the finite
scale set `S`:

* `eLpNorm_habPsiC_le`: `‖ψ_S‖₃ ≤ Σ_l rzMinC 1 (1+σ) (Q₁ + Q₂)(H_l)`; the `k`-th piece is
  `2^{-k} ‖dil 2^k ℓ ∗ H‖₃ ≤ 2^{-k} min(2^{2k}, 2^{-kσ}) (Q₁ + Q₂)` (mean-zero `ℓ`);
* `slobD_le_of_contDiff`: `slobD σ g ≤ (‖Dg‖₃³ + 8‖g‖₃³) · rzI σ` for `g ∈ C¹`;
* `exists_slobNorm_habPsiC_le`, `exists_slobNorm_pd_habPsiC_le`: `slobNorm σ ψ_S` and
  `slobNorm σ (∂_j ψ_S)` are `≤ C Σ_l slobNorm σ H_l`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

open MeasureTheory Set Filter Real Topology
open scoped ENNReal LineDeriv SchwartzMap FourierTransform ContDiff
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D

/-! ## 1. The gauge kernels have mean zero -/

theorem integral_lpEll (l : Fin 3) : ∫ z, lpEll l z = 0 := by
  have h := fourier_lpEll l 0
  have h0 : 𝓕 (⇑(lpEll l)) 0 = ∫ z, lpEll l z := by
    simp [Real.fourier_eq]
  rw [← h0, h]
  simp [lpSymF, lpPhi_eq_zero (show ‖(0 : R3)‖ ≤ 1 / 2 by simp)]

/-! ## 2. `L³` of `ψ_S` -/

theorem inv_mul_rzMin {x : ℝ} (hx : 0 < x) (σ : ℝ) :
    x⁻¹ * rzMin 2 σ x = rzMin 1 (1 + σ) x := by
  unfold rzMin
  rw [mul_min_of_nonneg _ _ (inv_nonneg.2 hx.le)]
  congr 1
  · rw [← Real.rpow_neg_one, ← Real.rpow_add hx]; norm_num
  · rw [← Real.rpow_neg_one, ← Real.rpow_add hx]; congr 1; ring

theorem eLpNorm_habPsiC_le {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (S : Finset ℤ)
    {H : Fin 3 → R3 → ℂ} (hH : ∀ l, Integrable (H l)) (hHm : ∀ l, Measurable (H l)) :
    eLpNorm (habPsiC S H) 3 volume ≤
      rzMinC 1 (1 + σ) * ∑ l, (rzQ1 (lpEll l) σ (H l) + rzQ2 (lpEll l) (H l)) := by
  have hm : ∀ (k : ℤ) (l : Fin 3), AEStronglyMeasurable
      (fun x => ((((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * convK (dil ((2 : ℝ) ^ k) (lpEll l)) (H l) x) volume :=
    fun k l => (continuous_const.mul
      (continuous_convK_dil (lpEll l) (zpow_pos two_pos k) (hH l))).aestronglyMeasurable
  have he : habPsiC S H = ∑ k ∈ S, ∑ l, fun x =>
      ((((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * convK (dil ((2 : ℝ) ^ k) (lpEll l)) (H l) x := by
    funext x; simp [habPsiC, Finset.sum_apply]
  rw [he]
  have hpiece : ∀ (k : ℤ) (l : Fin 3),
      eLpNorm (fun x => ((((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * convK (dil ((2 : ℝ) ^ k) (lpEll l)) (H l) x)
        3 volume ≤ ENNReal.ofReal (rzMin 1 (1 + σ) ((2 : ℝ) ^ k * 1)) *
          (rzQ1 (lpEll l) σ (H l) + rzQ2 (lpEll l) (H l)) := by
    intro k l
    have hN : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
    rw [show (fun x => ((((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * convK (dil ((2 : ℝ) ^ k) (lpEll l)) (H l) x) =
      ((((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) • convK (dil ((2 : ℝ) ^ k) (lpEll l)) (H l) from rfl,
      eLpNorm_const_smul]
    refine (mul_le_mul_right (eLpNorm_convK_dil_le (lpEll l) (integral_lpEll l) hσ0 hσ1 k (hH l)
      (hHm l)) _).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.2 hN.le),
      ← ENNReal.ofReal_mul (inv_nonneg.2 hN.le), mul_one, inv_mul_rzMin hN]
  calc eLpNorm (∑ k ∈ S, ∑ l, fun x =>
        ((((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * convK (dil ((2 : ℝ) ^ k) (lpEll l)) (H l) x) 3 volume
      ≤ ∑ k ∈ S, ∑ l, eLpNorm (fun x =>
        ((((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * convK (dil ((2 : ℝ) ^ k) (lpEll l)) (H l) x) 3 volume := by
        exact (eLpNorm_sum_le (by norm_num)).trans
          (Finset.sum_le_sum fun k _ => eLpNorm_sum_le (by norm_num))
    _ ≤ ∑ k ∈ S, ∑ l, ENNReal.ofReal (rzMin 1 (1 + σ) ((2 : ℝ) ^ k * 1)) *
          (rzQ1 (lpEll l) σ (H l) + rzQ2 (lpEll l) (H l)) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hpiece k l
    _ = (∑ k ∈ S, ENNReal.ofReal (rzMin 1 (1 + σ) ((2 : ℝ) ^ k * 1))) *
          ∑ l, (rzQ1 (lpEll l) σ (H l) + rzQ2 (lpEll l) (H l)) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
        gcongr
        exact sum_rzMin_le (by norm_num) (by linarith) one_pos S

/-! ## 3. `slobD` of a `C¹` function -/

theorem real_min_cube_le {σ t : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (ht : 0 < t) :
    min (t ^ 3) 1 * t ^ (-(3 + 3 * σ)) ≤ t ^ (-3 : ℝ) * rzMin (1 - σ) σ t := by
  unfold rzMin
  rcases le_total t 1 with h1 | h1
  · rw [min_eq_left (pow_le_one₀ ht.le h1),
      min_eq_left (Real.rpow_le_rpow_of_exponent_ge ht h1 (by linarith)),
      ← Real.rpow_natCast, ← Real.rpow_add ht, ← Real.rpow_add ht]
    exact Real.rpow_le_rpow_of_exponent_ge ht h1 (by push_cast; linarith)
  · rw [min_eq_right (one_le_pow₀ h1),
      min_eq_right (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)), one_mul,
      ← Real.rpow_add ht]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)

theorem slobD_le_of_contDiff {g : R3 → ℂ} (hg : ContDiff ℝ 1 g) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) :
    slobD σ g ≤ ((∫⁻ a, ‖fderiv ℝ g a‖ₑ ^ (3 : ℝ)) + 8 * ∫⁻ a, ‖g a‖ₑ ^ (3 : ℝ)) * rzI σ := by
  set A := ∫⁻ a, ‖fderiv ℝ g a‖ₑ ^ (3 : ℝ)
  set B := ∫⁻ a, ‖g a‖ₑ ^ (3 : ℝ)
  rw [slobD_eq_lintegral_trD hg.continuous.measurable, rzI, ← lintegral_const_mul _ (measurable_rzI_integrand σ)]
  refine lintegral_mono fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · simp [trD_self_zero]
  have ht : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 : trD g z ≤ (A + 8 * B) * ENNReal.ofReal (min (‖z‖ ^ 3) 1) := by
    rcases le_total (‖z‖ ^ 3) 1 with h | h
    · rw [min_eq_left h]
      refine (trD_le_of_contDiff hg z).trans ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg ht.le (by norm_num), mul_comm]
      gcongr
      · exact le_self_add
      · norm_num
    · rw [min_eq_right h, ENNReal.ofReal_one, mul_one]
      exact (trD_le_eight hg.continuous.measurable z).trans le_add_self
  calc trD g z / ‖z‖ₑ ^ (3 + 3 * σ)
      ≤ (A + 8 * B) * ENNReal.ofReal (min (‖z‖ ^ 3) 1) / ‖z‖ₑ ^ (3 + 3 * σ) := by gcongr
    _ = (A + 8 * B) * ENNReal.ofReal (min (‖z‖ ^ 3) 1 * ‖z‖ ^ (-(3 + 3 * σ))) := by
        rw [mul_div_assoc, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos ht,
          ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos ht _), div_eq_mul_inv,
          ← Real.rpow_neg ht.le]
    _ ≤ _ := by
        gcongr (A + 8 * B) * ?_
        exact ENNReal.ofReal_le_ofReal (real_min_cube_le hσ0 hσ1 ht)

/-! ## 4. Sums of three -/

theorem rpow_three_sum3_le (x : Fin 3 → ℝ≥0∞) :
    (∑ l, x l) ^ (3 : ℝ) ≤ 9 * ∑ l, x l ^ (3 : ℝ) := by
  have := ENNReal.rpow_sum_le_const_mul_sum_rpow (s := Finset.univ) (f := x)
    (show (1 : ℝ) ≤ 3 by norm_num)
  refine this.trans (le_of_eq ?_)
  congr 1
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
  rw [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, ENNReal.rpow_natCast]
  norm_num

theorem rpow_third_sum3_le (x : Fin 3 → ℝ≥0∞) :
    (∑ l, x l) ^ (1 / 3 : ℝ) ≤ ∑ l, x l ^ (1 / 3 : ℝ) := by
  simp only [Fin.sum_univ_three]
  refine (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)).trans ?_
  gcongr
  exact ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)

theorem slobD_sum3_le {g : Fin 3 → R3 → ℂ} (hg : ∀ l, Measurable (g l)) (σ : ℝ) :
    slobD σ (fun a => ∑ l, g l a) ≤ 9 * ∑ l, slobD σ (g l) := by
  have hm : ∀ l, Measurable fun q : R3 × R3 =>
      ‖g l q.1 - g l q.2‖ₑ ^ (3 : ℝ) / ‖q.1 - q.2‖ₑ ^ (3 + 3 * σ) := fun l =>
    (((hg l).comp measurable_fst).sub ((hg l).comp measurable_snd)).eNorm.pow_const _ |>.div
      ((measurable_fst.sub measurable_snd).eNorm.pow_const _)
  unfold slobD
  calc ∫⁻ a, ∫⁻ b, ‖(∑ l, g l a) - ∑ l, g l b‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ (3 + 3 * σ)
      ≤ ∫⁻ a, ∫⁻ b, 9 * ∑ l, ‖g l a - g l b‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ (3 + 3 * σ) := by
        refine lintegral_mono fun a => lintegral_mono fun b => ?_
        simp only [div_eq_mul_inv]
        rw [← Finset.sum_mul, ← mul_assoc]
        gcongr
        rw [← Finset.sum_sub_distrib]
        exact (ENNReal.rpow_le_rpow (eNorm_sum_le _ _) (by norm_num)).trans
          (rpow_three_sum3_le _)
    _ = 9 * ∑ l, ∫⁻ a, ∫⁻ b, ‖g l a - g l b‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ (3 + 3 * σ) := by
        have hin : ∀ a, ∫⁻ b, 9 * ∑ l, ‖g l a - g l b‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ (3 + 3 * σ) =
            9 * ∑ l, ∫⁻ b, ‖g l a - g l b‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ (3 + 3 * σ) := by
          intro a
          rw [lintegral_const_mul' _ _ (by norm_num), lintegral_finsetSum]
          exact fun l _ => (hm l).comp (measurable_const.prodMk measurable_id)
        simp_rw [hin]
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_finsetSum]
        exact fun l _ => (hm l).lintegral_prod_right'

/-- Triangle inequality (up to `1 + 9^{1/3}`) for three summands. -/
theorem slobNorm_sum3_le {g : Fin 3 → R3 → ℂ} (hg : ∀ l, Measurable (g l)) (σ : ℝ) :
    slobNorm σ (fun a => ∑ l, g l a) ≤ (1 + 9 ^ (1 / 3 : ℝ)) * ∑ l, slobNorm σ (g l) := by
  rw [slobNorm_eq, add_mul, one_mul]
  have hsum : (fun a => ∑ l, g l a) = ∑ l, g l := by funext a; simp [Finset.sum_apply]
  gcongr ?_ + ?_
  · rw [hsum]
    refine (eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [slobNorm_eq]; exact le_self_add
  · calc slobD σ (fun a => ∑ l, g l a) ^ (1 / 3 : ℝ)
        ≤ (9 * ∑ l, slobD σ (g l)) ^ (1 / 3 : ℝ) :=
          ENNReal.rpow_le_rpow (slobD_sum3_le hg σ) (by norm_num)
      _ = 9 ^ (1 / 3 : ℝ) * (∑ l, slobD σ (g l)) ^ (1 / 3 : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ ≤ 9 ^ (1 / 3 : ℝ) * ∑ l, slobD σ (g l) ^ (1 / 3 : ℝ) := by
          gcongr; exact rpow_third_sum3_le _
      _ ≤ _ := by
          gcongr with l
          rw [slobNorm_eq]; exact le_add_self

/-! ## 5. Uniform bounds -/

/-- `Q₁ + Q₂ ≤ qC · slobNorm` for data vanishing off `closedBall 0 R`. -/
def rzQC (K : 𝓢(R3, ℂ)) (R : ℝ) : ℝ≥0∞ :=
  (rzM K ^ 2 * ENNReal.ofReal (2 ^ 7 * rzB K)) ^ (1 / 3 : ℝ) +
    (ENNReal.ofReal (2 ^ 7 * rzB K) ^ 2 * rzM K) ^ (1 / 3 : ℝ) *
      volume (Metric.closedBall (0 : R3) R) ^ (2 / 3 : ℝ)

theorem rzQC_ne_top (K : 𝓢(R3, ℂ)) (R : ℝ) : rzQC K R ≠ ⊤ := by
  have h2 := rzM_ne_top K
  have hV : volume (Metric.closedBall (0 : R3) R) ≠ ⊤ := measure_closedBall_lt_top.ne
  unfold rzQC
  refine ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_,
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hV)⟩
  · exact ENNReal.mul_ne_top (ENNReal.pow_ne_top h2) ENNReal.ofReal_ne_top
  · exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) h2

theorem rzQ_le (K : 𝓢(R3, ℂ)) (σ : ℝ) {f : R3 → ℂ} (hfm : Measurable f) {R : ℝ}
    (hsupp : ∀ x, R < ‖x‖ → f x = 0) :
    rzQ1 K σ f + rzQ2 K f ≤ rzQC K R * slobNorm σ f := by
  set b := ENNReal.ofReal (2 ^ 7 * rzB K)
  set V := volume (Metric.closedBall (0 : R3) R)
  have hD : slobD σ f ^ (1 / 3 : ℝ) ≤ slobNorm σ f := by rw [slobNorm_eq]; exact le_add_self
  have hQ1 : rzQ1 K σ f ≤ (rzM K ^ 2 * b) ^ (1 / 3 : ℝ) * slobNorm σ f := by
    rw [rzQ1, ← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    gcongr
  have hf1 : ∫⁻ a, ‖f a‖ₑ ≤ V ^ (2 / 3 : ℝ) * slobNorm σ f :=
    (lintegral_enorm_le_of_support hfm.aestronglyMeasurable hsupp).trans
      (by rw [mul_comm]; gcongr; rw [slobNorm_eq]; exact le_self_add)
  have hQ2 : rzQ2 K f ≤ (b ^ 2 * rzM K) ^ (1 / 3 : ℝ) * V ^ (2 / 3 : ℝ) * slobNorm σ f := by
    rw [rzQ2, mul_assoc]
    gcongr
  calc rzQ1 K σ f + rzQ2 K f ≤ (rzM K ^ 2 * b) ^ (1 / 3 : ℝ) * slobNorm σ f +
        (b ^ 2 * rzM K) ^ (1 / 3 : ℝ) * V ^ (2 / 3 : ℝ) * slobNorm σ f := add_le_add hQ1 hQ2
    _ = rzQC K R * slobNorm σ f := by rw [rzQC]; ring

theorem continuous_pd_habPsiC (S : Finset ℤ) {H : Fin 3 → R3 → ℂ} (hH : ∀ l, Integrable (H l))
    (j : Fin 3) : Continuous (pd j (habPsiC S H)) :=
  ((contDiff_habPsiC S hH).continuous_fderiv (by simp)).clm_apply continuous_const

/-- **`∂_j ψ_S` in `W^{σ,3}`**, uniformly in `S`. -/
theorem exists_slobNorm_pd_habPsiC_le {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (R : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (S : Finset ℤ) (H : Fin 3 → R3 → ℂ), (∀ l, Integrable (H l)) →
      (∀ l, Measurable (H l)) → (∀ l x, R < ‖x‖ → H l x = 0) →
        ∀ j, slobNorm σ (pd j (habPsiC S H)) ≤ C * ∑ l, slobNorm σ (H l) := by
  set c := ∑ j : Fin 3, ∑ l : Fin 3, rzLC (lpK j l) σ R
  have hc : c ≠ ⊤ := ENNReal.sum_ne_top.2 fun j _ => ENNReal.sum_ne_top.2 fun l _ =>
    rzLC_ne_top _ hσ0 hσ1 R
  refine ⟨(1 + 9 ^ (1 / 3 : ℝ)) * c, ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨by norm_num,
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by norm_num)⟩) hc, ?_⟩
  intro S H hH hHm hs j
  have he : pd j (habPsiC S H) = fun x => ∑ l, rzT (lpK j l) S (H l) x := by
    funext x; exact pd_habPsiC S hH j x
  rw [he]
  refine (slobNorm_sum3_le (fun l => measurable_rzT _ S (hH l)) σ).trans ?_
  rw [mul_assoc]
  gcongr
  calc ∑ l, slobNorm σ (rzT (lpK j l) S (H l)) ≤ ∑ l, rzLC (lpK j l) σ R * slobNorm σ (H l) :=
        Finset.sum_le_sum fun l _ =>
          slobNorm_rzT_le _ (integral_lpK j l) hσ0 hσ1 S (hH l) (hHm l) (hs l)
    _ ≤ ∑ l, c * slobNorm σ (H l) := by
        gcongr with l
        exact (Finset.single_le_sum (f := fun l => rzLC (lpK j l) σ R)
          (fun _ _ => zero_le) (Finset.mem_univ l)).trans
          (Finset.single_le_sum (f := fun j => ∑ l, rzLC (lpK j l) σ R)
            (fun _ _ => zero_le) (Finset.mem_univ j))
    _ = c * ∑ l, slobNorm σ (H l) := (Finset.mul_sum _ _ _).symm

theorem lintegral_rpow_three_eq {f : R3 → ℂ} (hf : AEStronglyMeasurable f volume) :
    ∫⁻ a, ‖f a‖ₑ ^ (3 : ℝ) = eLpNorm f 3 volume ^ 3 := by
  rw [eLpNorm_three_eq hf, cube_rpow_third]

theorem cube_mul_rpow_third (X K : ℝ≥0∞) : (X ^ 3 * K) ^ (1 / 3 : ℝ) = X * K ^ (1 / 3 : ℝ) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- **`ψ_S` in `W^{σ,3}`**, uniformly in `S`. -/
theorem exists_slobNorm_habPsiC_le {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (R : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (S : Finset ℤ) (H : Fin 3 → R3 → ℂ), (∀ l, Integrable (H l)) →
      (∀ l, Measurable (H l)) → (∀ l x, R < ‖x‖ → H l x = 0) →
        slobNorm σ (habPsiC S H) ≤ C * ∑ l, slobNorm σ (H l) := by
  obtain ⟨C1, hC1, h1⟩ := exists_slobNorm_pd_habPsiC_le hσ0 hσ1 R
  set C0 := rzMinC 1 (1 + σ) * ∑ l : Fin 3, rzQC (lpEll l) R
  have hC0 : C0 ≠ ⊤ := ENNReal.mul_ne_top (rzMinC_ne_top one_pos (by linarith))
    (ENNReal.sum_ne_top.2 fun l _ => rzQC_ne_top _ R)
  set K := (27 * C1 ^ 3 + 8 * C0 ^ 3) * rzI σ
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hC1),
      ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hC0)⟩) (rzI_ne_top hσ0 hσ1)
  refine ⟨C0 + K ^ (1 / 3 : ℝ), ENNReal.add_ne_top.2 ⟨hC0,
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK⟩, ?_⟩
  intro S H hH hHm hs
  set X := ∑ l, slobNorm σ (H l)
  have hψ := contDiff_habPsiC S hH
  have hψm : AEStronglyMeasurable (habPsiC S H) volume := hψ.continuous.aestronglyMeasurable
  -- `L³`
  have hL : eLpNorm (habPsiC S H) 3 volume ≤ C0 * X := by
    refine (eLpNorm_habPsiC_le hσ0.le hσ1.le S hH hHm).trans ?_
    rw [mul_assoc]
    gcongr
    calc ∑ l, (rzQ1 (lpEll l) σ (H l) + rzQ2 (lpEll l) (H l))
        ≤ ∑ l, rzQC (lpEll l) R * slobNorm σ (H l) :=
          Finset.sum_le_sum fun l _ => rzQ_le _ σ (hHm l) (hs l)
      _ ≤ ∑ l, (∑ l', rzQC (lpEll l') R) * slobNorm σ (H l) := by
          gcongr with l
          exact Finset.single_le_sum (f := fun l => rzQC (lpEll l) R) (fun _ _ => zero_le)
            (Finset.mem_univ l)
      _ = _ := (Finset.mul_sum _ _ _).symm
  -- the gradient in `L³`
  have hpd : ∀ j, eLpNorm (pd j (habPsiC S H)) 3 volume ≤ C1 * X := fun j =>
    (by rw [slobNorm_eq]; exact le_self_add : eLpNorm (pd j (habPsiC S H)) 3 volume ≤ _).trans
      (h1 S H hH hHm hs j)
  have hD : ∫⁻ a, ‖fderiv ℝ (habPsiC S H) a‖ₑ ^ (3 : ℝ) ≤ 27 * C1 ^ 3 * X ^ 3 := by
    calc ∫⁻ a, ‖fderiv ℝ (habPsiC S H) a‖ₑ ^ (3 : ℝ)
        ≤ ∫⁻ a, 9 * ∑ j, ‖pd j (habPsiC S H) a‖ₑ ^ (3 : ℝ) := by
          refine lintegral_mono fun a => ?_
          exact (ENNReal.rpow_le_rpow (enorm_clm_le_sum _) (by norm_num)).trans
            (rpow_three_sum3_le _)
      _ = 9 * ∑ j, eLpNorm (pd j (habPsiC S H)) 3 volume ^ 3 := by
          rw [lintegral_const_mul' _ _ (by norm_num), lintegral_finsetSum]
          · congr 1
            exact Finset.sum_congr rfl fun j _ => lintegral_rpow_three_eq
              (continuous_pd_habPsiC S hH j).aestronglyMeasurable
          · exact fun j _ => (continuous_pd_habPsiC S hH j).measurable.eNorm.pow_const _
      _ ≤ 9 * ∑ _j : Fin 3, (C1 * X) ^ 3 := by gcongr with j; exact hpd j
      _ = 27 * C1 ^ 3 * X ^ 3 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
          ring
  have hP : ∫⁻ a, ‖habPsiC S H a‖ₑ ^ (3 : ℝ) ≤ C0 ^ 3 * X ^ 3 := by
    rw [lintegral_rpow_three_eq hψm, ← mul_pow]
    gcongr
  have hS : slobD σ (habPsiC S H) ≤ X ^ 3 * K := by
    refine (slobD_le_of_contDiff (hψ.of_le (by norm_num)) hσ0.le hσ1.le).trans ?_
    calc ((∫⁻ a, ‖fderiv ℝ (habPsiC S H) a‖ₑ ^ (3 : ℝ)) +
          8 * ∫⁻ a, ‖habPsiC S H a‖ₑ ^ (3 : ℝ)) * rzI σ
        ≤ (27 * C1 ^ 3 * X ^ 3 + 8 * (C0 ^ 3 * X ^ 3)) * rzI σ := by gcongr
      _ = X ^ 3 * K := by rw [show K = (27 * C1 ^ 3 + 8 * C0 ^ 3) * rzI σ from rfl]; ring
  rw [slobNorm_eq, add_mul]
  gcongr
  calc slobD σ (habPsiC S H) ^ (1 / 3 : ℝ) ≤ (X ^ 3 * K) ^ (1 / 3 : ℝ) :=
        ENNReal.rpow_le_rpow hS (by norm_num)
    _ = K ^ (1 / 3 : ℝ) * X := by rw [cube_mul_rpow_third, mul_comm]

end MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
