/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaA3Term3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNorms3D
public import MathlibExt.Analysis.Scattering.HabermanPAvgTwo3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcHighTail3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticClassR3D

/-!
# Lemma lpchia (d4): the frame average of Haberman's two norms of `∇gs`

Frozen in `a2/A2_NS_AVG_FREEZE.md`.

* Part A (fractional Plancherel, one direction): for continuous compactly supported `g` and
  `0 < r`, `c ∫ |ξ|^{2r} |𝓕 g|² ≤ ∫∫ |g(x+h) − g(x)|² / |h|^{3+2r}` (`lintegral_rpow_fourier_le`).
* Part B: for `g` vanishing off the unit ball and `0 < r < s < 1`, the `L²` double integral is at
  most `C (1 + Qf s g)` (Young in the near region, the tails in the far region).
* Part C: the frame average (`HabermanPAvgTwo3D`) and the class bound give `habNs_avg_le`;
  `habNs_avg_le_R` is the same bound for the class `HabMagClassR R` at any `A`-support radius `R`,
  and `habNs_avg_le` is its case `R = 1/2`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

open MeasureTheory Set Metric Real
open scoped ENNReal FourierTransform

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ### Part A: the Fourier side of the `L²` double integral -/

theorem fourier_comp_add (g : R3 → ℂ) (h ξ : R3) :
    𝓕 (fun x => g (x + h)) ξ = (𝐞 (inner ℝ h ξ) : ℂ) * 𝓕 g ξ := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have e := integral_add_right_eq_self (μ := (volume : Measure R3))
    (fun v => 𝐞 (-inner ℝ (v - h) ξ) • g v) h
  simp only [add_sub_cancel_right] at e
  rw [e, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [Circle.smul_def, smul_eq_mul]
  rw [← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_sub_left]
  ring_nf

theorem hasCompactSupport_translate {g : R3 → ℂ} (hg : HasCompactSupport g) (h : R3) :
    HasCompactSupport (fun x => g (x + h)) :=
  hg.comp_homeomorph (Homeomorph.addRight h)

/-- **Plancherel for a difference of translates.** -/
theorem lintegral_sub_translate_sq {g : R3 → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (h : R3) :
    ∫⁻ x, ‖g (x + h) - g x‖ₑ ^ (2 : ℝ) =
      ∫⁻ ξ, ‖(𝐞 (inner ℝ h ξ) : ℂ) - 1‖ₑ ^ (2 : ℝ) * ‖𝓕 g ξ‖ₑ ^ (2 : ℝ) := by
  set f : R3 → ℂ := fun x => g (x + h) - g x
  have hfc : Continuous f := (hg.comp (continuous_id.add continuous_const)).sub hg
  have hfs : HasCompactSupport f := (hasCompactSupport_translate hgc h).sub hgc
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hgc
  have hti : Integrable (fun x => g (x + h)) :=
    (hg.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
      (hasCompactSupport_translate hgc h)
  have hP := HabermanAveragedBourgain3D.eLpNorm_fourier_two_eq
    (hfc.integrable_of_hasCompactSupport hfs) (hfc.memLp_of_hasCompactSupport hfs)
  have hF : 𝓕 f = fun ξ => ((𝐞 (inner ℝ h ξ) : ℂ) - 1) * 𝓕 g ξ := by
    funext ξ
    have : 𝓕 f ξ = 𝓕 (fun x => g (x + h)) ξ - 𝓕 g ξ := by
      rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, ← integral_sub
        ((Real.fourierIntegral_convergent_iff ξ).2 hti)
        ((Real.fourierIntegral_convergent_iff ξ).2 hgi)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      simp only [f, smul_sub]
    rw [this, fourier_comp_add]; ring
  have hmF : AEStronglyMeasurable (𝓕 f) volume := by
    rw [hF]
    exact ((((Real.continuous_fourierChar.comp (continuous_const.inner continuous_id)).subtype_val
      ).sub continuous_const).mul (VectorFourier.fourierIntegral_continuous
        Real.continuous_fourierChar (by exact continuous_inner) hgi)).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmF,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hfc.aestronglyMeasurable] at hP
  simp only [ENNReal.toReal_ofNat] at hP
  have hP2 := congrArg (fun t : ℝ≥0∞ => t ^ (2 : ℝ)) hP
  simp only [← ENNReal.rpow_mul] at hP2
  norm_num at hP2
  change ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) = _
  simp only [ENNReal.rpow_two] at hP2 ⊢
  rw [← hP2, hF]
  refine lintegral_congr fun ξ => ?_
  rw [eNorm_mul, mul_pow]

/-! ### The kernel `∫ |e(⟨h,ξ⟩) − 1|² |h|^{−3−2r} dh ≳ |ξ|^{2r}` -/

theorem one_le_norm_fourierChar_sub_one {t : ℝ} (h1 : 1 / 4 ≤ t) (h2 : t ≤ 3 / 4) :
    1 ≤ ‖(𝐞 t : ℂ) - 1‖ := by
  have hc : Real.cos (2 * π * t) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
  have hre : ((𝐞 t : ℂ) - 1).re = Real.cos (2 * π * t) - 1 := by
    rw [Real.fourierChar_apply, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re]
  calc (1 : ℝ) ≤ |((𝐞 t : ℂ) - 1).re| := by rw [hre, abs_of_nonpos (by linarith)]; linarith
    _ ≤ _ := Complex.abs_re_le_norm _

/-- The constant `vol(B₁)/64`. -/
def kerC : ℝ≥0∞ := ENNReal.ofReal (1 / 64) * volume (ball (0 : R3) 1)

theorem kerC_ne_zero : kerC ≠ 0 := by
  unfold kerC
  refine mul_ne_zero (by norm_num) (measure_ball_pos volume 0 one_pos).ne'

theorem kerC_ne_top : kerC ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne

theorem kernel_ge {r : ℝ} (hr : 0 < r) (ξ : R3) :
    kerC * ENNReal.ofReal (‖ξ‖ ^ (2 * r)) ≤
      ∫⁻ h, ‖(𝐞 (inner ℝ h ξ) : ℂ) - 1‖ₑ ^ (2 : ℝ) / ‖h‖ₑ ^ (3 + 2 * r) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [Real.zero_rpow (by positivity : (2 * r) ≠ 0)]
  set a := ‖ξ‖ with ha_def
  have ha : 0 < a := norm_pos_iff.2 hξ
  set c : R3 := (2 * a ^ 2)⁻¹ • ξ
  set ρ : ℝ := (4 * a)⁻¹
  have hρ : 0 < ρ := by positivity
  have hcξ : inner ℝ c ξ = 1 / 2 := by
    have ha2 : a ^ 2 ≠ 0 := by positivity
    simp only [c, inner_smul_left, real_inner_self_eq_norm_sq, ← ha_def, conj_trivial]
    field_simp
  have hc : ‖c‖ = (2 * a)⁻¹ := by
    simp only [c, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * a ^ 2)⁻¹),
      ← ha_def]
    field_simp
  -- on `ball c ρ` the integrand is at least `a^{3+2r}`
  have hpt : (ball c ρ).indicator (fun _ => ENNReal.ofReal (a ^ (3 + 2 * r))) ≤
      fun h => ‖(𝐞 (inner ℝ h ξ) : ℂ) - 1‖ₑ ^ (2 : ℝ) / ‖h‖ₑ ^ (3 + 2 * r) := by
    intro h
    by_cases hh : h ∈ ball c ρ
    · rw [indicator_of_mem hh]
      rw [mem_ball, dist_eq_norm] at hh
      have hin : |inner ℝ (h - c) ξ| ≤ 1 / 4 := by
        calc |inner ℝ (h - c) ξ| ≤ ‖h - c‖ * a := abs_real_inner_le_norm _ _
          _ ≤ ρ * a := by gcongr
          _ = 1 / 4 := by simp only [ρ]; field_simp
      have hsplit : inner ℝ h ξ = 1 / 2 + inner ℝ (h - c) ξ := by
        rw [inner_sub_left, hcξ]; ring
      have h1 : 1 ≤ ‖(𝐞 (inner ℝ h ξ) : ℂ) - 1‖ :=
        one_le_norm_fourierChar_sub_one (by rw [hsplit]; linarith [neg_abs_le (inner ℝ (h - c) ξ)])
          (by rw [hsplit]; linarith [le_abs_self (inner ℝ (h - c) ξ)])
      have hhn : ‖h‖ ≤ a⁻¹ := by
        calc ‖h‖ ≤ ‖h - c‖ + ‖c‖ := norm_le_norm_sub_add h c
          _ ≤ ρ + (2 * a)⁻¹ := by rw [hc]; linarith
          _ ≤ a⁻¹ := by simp only [ρ]; rw [mul_inv, mul_inv]; nlinarith [inv_pos.2 ha]
      have hnum : (1 : ℝ≥0∞) ≤ ‖(𝐞 (inner ℝ h ξ) : ℂ) - 1‖ₑ ^ (2 : ℝ) := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
        exact ENNReal.one_le_ofReal.2 (Real.one_le_rpow h1 (by norm_num))
      have hden : ‖h‖ₑ ^ (3 + 2 * r) ≤ (ENNReal.ofReal (a ^ (3 + 2 * r)))⁻¹ := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
          ← ENNReal.ofReal_inv_of_pos (by positivity), ← Real.inv_rpow ha.le]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hhn (by positivity))
      calc ENNReal.ofReal (a ^ (3 + 2 * r)) = 1 / (ENNReal.ofReal (a ^ (3 + 2 * r)))⁻¹ := by
            rw [one_div, inv_inv]
        _ ≤ _ := ENNReal.div_le_div hnum hden
    · rw [indicator_of_notMem hh]; exact zero_le
  refine le_trans ?_ (lintegral_mono hpt)
  rw [lintegral_indicator_const measurableSet_ball, Measure.addHaar_ball _ _ hρ.le,
    finrank_euclideanSpace_fin, kerC]
  -- `a^{3+2r} ρ³ = a^{2r}/64`
  have e : a ^ (3 + 2 * r) * ρ ^ 3 = 1 / 64 * a ^ (2 * r) := by
    rw [Real.rpow_add ha, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simp only [ρ]; field_simp; ring
  calc ENNReal.ofReal (1 / 64) * volume (ball (0 : R3) 1) * ENNReal.ofReal (a ^ (2 * r))
      = ENNReal.ofReal (a ^ (3 + 2 * r)) * (ENNReal.ofReal (ρ ^ 3) * volume (ball (0 : R3) 1)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), e,
          ENNReal.ofReal_mul (by norm_num)]
        ring
    _ ≤ _ := le_rfl

/-- **Part A.** `kerC ∫ |ξ|^{2r} |𝓕 g|² ≤ ∫∫ |g(x+h) − g(x)|² / |h|^{3+2r}`. -/
theorem lintegral_rpow_fourier_le {r : ℝ} (hr : 0 < r) {g : R3 → ℂ} (hg : Continuous g)
    (hgc : HasCompactSupport g) :
    kerC * ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * r)) * ‖𝓕 g ξ‖ₑ ^ (2 : ℝ) ≤
      ∫⁻ h, (∫⁻ x, ‖g (x + h) - g x‖ₑ ^ (2 : ℝ)) / ‖h‖ₑ ^ (3 + 2 * r) := by
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hgc
  have hFc : Continuous (𝓕 g) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (by exact continuous_inner) hgi
  have hE : Continuous fun p : R3 × R3 => (𝐞 (inner ℝ p.1 p.2) : ℂ) :=
    (Real.continuous_fourierChar.comp (continuous_fst.inner continuous_snd)).subtype_val
  have hm : Measurable fun p : R3 × R3 =>
      ‖(𝐞 (inner ℝ p.1 p.2) : ℂ) - 1‖ₑ ^ (2 : ℝ) * ‖𝓕 g p.2‖ₑ ^ (2 : ℝ) / ‖p.1‖ₑ ^ (3 + 2 * r) :=
    (((hE.sub continuous_const).measurable.eNorm.pow_const _).mul
      ((hFc.comp continuous_snd).measurable.eNorm.pow_const _)).div
      (measurable_fst.eNorm.pow_const _)
  calc kerC * ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * r)) * ‖𝓕 g ξ‖ₑ ^ (2 : ℝ)
      = ∫⁻ ξ, kerC * ENNReal.ofReal (‖ξ‖ ^ (2 * r)) * ‖𝓕 g ξ‖ₑ ^ (2 : ℝ) := by
        rw [← lintegral_const_mul' _ _ kerC_ne_top]; simp only [mul_assoc]
    _ ≤ ∫⁻ ξ, (∫⁻ h, ‖(𝐞 (inner ℝ h ξ) : ℂ) - 1‖ₑ ^ (2 : ℝ) / ‖h‖ₑ ^ (3 + 2 * r)) *
          ‖𝓕 g ξ‖ₑ ^ (2 : ℝ) := lintegral_mono fun ξ => by gcongr; exact kernel_ge hr ξ
    _ = ∫⁻ ξ, ∫⁻ h, ‖(𝐞 (inner ℝ h ξ) : ℂ) - 1‖ₑ ^ (2 : ℝ) * ‖𝓕 g ξ‖ₑ ^ (2 : ℝ) /
          ‖h‖ₑ ^ (3 + 2 * r) := by
        refine lintegral_congr fun ξ => ?_
        rw [← lintegral_mul_const' _ _ (by
          exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top)]
        refine lintegral_congr fun h => ?_
        rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    _ = ∫⁻ h, ∫⁻ ξ, ‖(𝐞 (inner ℝ h ξ) : ℂ) - 1‖ₑ ^ (2 : ℝ) * ‖𝓕 g ξ‖ₑ ^ (2 : ℝ) /
          ‖h‖ₑ ^ (3 + 2 * r) := by
        rw [lintegral_lintegral_swap]
        exact (hm.comp measurable_swap).aemeasurable
    _ = _ := by
        refine lintegral_congr fun h => ?_
        have hmξ : Measurable fun ξ : R3 =>
            ‖(𝐞 (inner ℝ h ξ) : ℂ) - 1‖ₑ ^ (2 : ℝ) * ‖𝓕 g ξ‖ₑ ^ (2 : ℝ) :=
          (((Real.continuous_fourierChar.comp
            (continuous_const.inner continuous_id)).subtype_val.sub
            continuous_const).measurable.eNorm.pow_const _).mul (hFc.measurable.eNorm.pow_const _)
        rw [lintegral_sub_translate_sq hg hgc h, div_eq_mul_inv, ← lintegral_mul_const _ hmξ]
        simp only [div_eq_mul_inv]

/-- **Plancherel** for continuous compactly supported `g`. -/
theorem lintegral_fourier_sq {g : R3 → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    ∫⁻ ξ, ‖𝓕 g ξ‖ₑ ^ (2 : ℝ) = ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) := by
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hgc
  have hP := HabermanAveragedBourgain3D.eLpNorm_fourier_two_eq hgi
    (hg.memLp_of_hasCompactSupport hgc)
  have hmF : AEStronglyMeasurable (𝓕 g) volume :=
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) hgi).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmF,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hg.aestronglyMeasurable] at hP
  simp only [ENNReal.toReal_ofNat] at hP
  have hP2 := congrArg (fun t : ℝ≥0∞ => t ^ (2 : ℝ)) hP
  simp only [← ENNReal.rpow_mul] at hP2
  norm_num at hP2
  simp only [ENNReal.rpow_two]
  exact hP2

/-! ### Part B: the `L²` double integral from the `W^{s,3}` data, on the unit ball -/

/-- The `L²` double integral `∫∫ |g(x+h) − g(x)|² / |h|^{3+2r}`. -/
def gag2 (r : ℝ) (g : R3 → ℂ) : ℝ≥0∞ :=
  ∫⁻ h, ∫⁻ x, ‖g (x + h) - g x‖ₑ ^ (2 : ℝ) / ‖h‖ₑ ^ (3 + 2 * r)

theorem enorm_rpow_div_eq (z : ℂ) {h : R3} (hh : h ≠ 0) {k : ℝ} (hk : 0 ≤ k) (p : ℝ) :
    ‖z‖ₑ ^ k / ‖h‖ₑ ^ p = ENNReal.ofReal (‖z‖ ^ k * ‖h‖ ^ (-p)) := by
  have hn : 0 < ‖h‖ := norm_pos_iff.2 hh
  rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hk,
    ENNReal.ofReal_rpow_of_pos hn, ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hn _),
    Real.rpow_neg hn.le, div_eq_mul_inv]

/-- Young in the near region: `A² t^{−3−2r} ≤ A³ t^{−3−3s} + t^{−(3−6(s−r))}`. -/
theorem young_core {A t r s : ℝ} (hA : 0 ≤ A) (ht : 0 < t) :
    A ^ (2 : ℝ) * t ^ (-(3 + 2 * r)) ≤
      A ^ (3 : ℝ) * t ^ (-(3 + 3 * s)) + t ^ (-(3 - 6 * (s - r))) := by
  set X := A ^ (2 : ℝ) * t ^ (-(2 + 2 * s))
  set Y := t ^ (2 * s - 2 * r - 1)
  have hX : 0 ≤ X := by positivity
  have hY : 0 ≤ Y := by positivity
  have hXY : X * Y = A ^ (2 : ℝ) * t ^ (-(3 + 2 * r)) := by
    simp only [X, Y]; rw [mul_assoc, ← Real.rpow_add ht]; ring_nf
  have hX3 : X ^ (3 / 2 : ℝ) = A ^ (3 : ℝ) * t ^ (-(3 + 3 * s)) := by
    simp only [X]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hA,
      ← Real.rpow_mul ht.le]
    ring_nf
  have hY3 : Y ^ (3 : ℝ) = t ^ (-(3 - 6 * (s - r))) := by
    simp only [Y]; rw [← Real.rpow_mul ht.le]; ring_nf
  have hyo := Real.young_inequality_of_nonneg hX hY
    (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩ : (3 / 2 : ℝ).HolderConjugate 3)
  rw [hXY, hX3, hY3] at hyo
  have h1 : 0 ≤ A ^ (3 : ℝ) * t ^ (-(3 + 3 * s)) := by positivity
  have h2 : 0 ≤ t ^ (-(3 - 6 * (s - r))) := by positivity
  linarith

/-- The far kernel `2^{3+2r} (1+|h|)^{−3−2r}`. -/
def farK (r : ℝ) (h : R3) : ℝ≥0∞ := ENNReal.ofReal (2 ^ (3 + 2 * r) * (1 + ‖h‖) ^ (-(3 + 2 * r)))

/-- The near kernel `|h|^{−(3−6(s−r))}` on `ball 0 2`. -/
def nearK (r s : ℝ) (h : R3) : ℝ≥0∞ :=
  (ball (0 : R3) 2).indicator (fun h => ENNReal.ofReal (‖h‖ ^ (-(3 - 6 * (s - r))))) h

theorem pt_bound {r s : ℝ} (hr : 0 < r) {g : R3 → ℂ} (hg0 : ∀ z, 1 < ‖z‖ → g z = 0)
    (x h : R3) :
    ‖g (x + h) - g x‖ₑ ^ (2 : ℝ) / ‖h‖ₑ ^ (3 + 2 * r) ≤
      ‖g x - g (x + h)‖ₑ ^ (3 : ℝ) / ‖x - (x + h)‖ₑ ^ (3 + 3 * s) +
        (closedBall (0 : R3) 2).indicator 1 x * nearK r s h +
        2 * (‖g x‖ₑ ^ (2 : ℝ) + ‖g (x + h)‖ₑ ^ (2 : ℝ)) * farK r h := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have hn : 0 < ‖h‖ := norm_pos_iff.2 hh
  have hxh : ‖x - (x + h)‖ = ‖h‖ := by rw [sub_add_cancel_left, norm_neg]
  rw [enorm_rpow_div_eq _ hh (by norm_num)]
  by_cases h1 : ‖h‖ ≤ 1
  · by_cases hx : ‖x‖ ≤ 2
    · have hx' : x ∈ closedBall (0 : R3) 2 := by simpa using hx
      have hh' : h ∈ ball (0 : R3) 2 := by rw [mem_ball_zero_iff]; linarith
      rw [indicator_of_mem hx', nearK, indicator_of_mem hh', Pi.one_apply, one_mul]
      have hne : x - (x + h) ≠ 0 := by rw [sub_add_cancel_left, neg_ne_zero]; exact hh
      rw [enorm_rpow_div_eq _ hne (by norm_num), hxh, norm_sub_rev (g x)]
      refine le_trans ?_ le_self_add
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (young_core (norm_nonneg _) hn)
    · have e1 : g x = 0 := hg0 x (by linarith)
      have e2 : g (x + h) = 0 := hg0 _ (by
        have := norm_sub_norm_le x (-h)
        rw [sub_neg_eq_add, norm_neg] at this; linarith)
      simp [e1, e2]
  · push Not at h1
    refine le_trans ?_ le_add_self
    have hk : ‖h‖ ^ (-(3 + 2 * r)) ≤ 2 ^ (3 + 2 * r) * (1 + ‖h‖) ^ (-(3 + 2 * r)) := by
      rw [Real.rpow_neg hn.le, Real.rpow_neg (by positivity), ← div_eq_mul_inv,
        le_div_iff₀ (by positivity)]
      calc (‖h‖ ^ (3 + 2 * r))⁻¹ * (1 + ‖h‖) ^ (3 + 2 * r)
          ≤ (‖h‖ ^ (3 + 2 * r))⁻¹ * (2 * ‖h‖) ^ (3 + 2 * r) := by
            gcongr; linarith
        _ = 2 ^ (3 + 2 * r) := by
            rw [Real.mul_rpow (by norm_num) hn.le]
            field_simp
      -- (the `le_div_iff₀` form is `a ≤ b / c ↔ a * c ≤ b`)
    have hD : ‖g (x + h) - g x‖ ^ (2 : ℝ) ≤ 2 * (‖g x‖ ^ (2 : ℝ) + ‖g (x + h)‖ ^ (2 : ℝ)) := by
      rw [Real.rpow_two, Real.rpow_two, Real.rpow_two]
      have t := norm_sub_le (g (x + h)) (g x)
      have t2 := mul_self_le_mul_self (norm_nonneg _) t
      nlinarith [sq_nonneg (‖g x‖ - ‖g (x + h)‖)]
    rw [farK, ← ofReal_norm, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul hD hk (by positivity) (by positivity)))
      (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_ofNat]

theorem measurable_nearK (r s : ℝ) : Measurable (nearK r s) :=
  Measurable.indicator (by fun_prop) measurableSet_ball

theorem measurable_farK (r : ℝ) : Measurable (farK r) := by unfold farK; fun_prop

theorem lintegral_nearK_ne_top {r s : ℝ} (hrs : r < s) : ∫⁻ h, nearK r s h ≠ ⊤ := by
  have hdim : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
  unfold nearK
  rw [lintegral_indicator measurableSet_ball]
  have hi : IntegrableOn (fun h : R3 => ‖h‖ ^ (-(3 - 6 * (s - r)))) (ball 0 2) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 3 - 6 * (s - r))
      (by rw [hdim]; norm_num) (by rw [hdim]; push_cast; linarith)
      (Filter.Eventually.of_forall fun h => ?_)
      (measurable_norm.pow_const _).aestronglyMeasurable
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]
  exact (hi.lintegral_lt_top).ne

theorem lintegral_farK_ne_top {r : ℝ} (hr : 0 < r) : ∫⁻ h, farK r h ≠ ⊤ := by
  have hdim : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
  have hfin := finite_integral_one_add_norm (μ := (volume : Measure R3)) (r := 3 + 2 * r)
    (by rw [hdim]; push_cast; linarith)
  unfold farK
  have e : ∀ h : R3, ENNReal.ofReal (2 ^ (3 + 2 * r) * (1 + ‖h‖) ^ (-(3 + 2 * r))) =
      ENNReal.ofReal (2 ^ (3 + 2 * r)) * ENNReal.ofReal ((1 + ‖h‖) ^ (-(3 + 2 * r))) :=
    fun h => ENNReal.ofReal_mul (by positivity)
  simp_rw [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne

theorem enorm_sq_le_ind_add {g : R3 → ℂ} (hg0 : ∀ z, 1 < ‖z‖ → g z = 0) (x : R3) :
    ‖g x‖ₑ ^ (2 : ℝ) ≤ (closedBall (0 : R3) 1).indicator 1 x + ‖g x‖ₑ ^ (3 : ℝ) := by
  by_cases hx : x ∈ closedBall (0 : R3) 1
  · rw [indicator_of_mem hx, Pi.one_apply]
    rcases le_or_gt ‖g x‖ₑ 1 with h | h
    · exact (ENNReal.rpow_le_one h (by norm_num)).trans le_self_add
    · exact (ENNReal.rpow_le_rpow_of_exponent_le h.le (by norm_num)).trans le_add_self
  · rw [mem_closedBall_zero_iff, not_le] at hx
    rw [hg0 x hx]; simp

theorem lintegral_sq_le {g : R3 → ℂ} (_hg : Measurable g) (hg0 : ∀ z, 1 < ‖z‖ → g z = 0) :
    ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ≤ volume (closedBall (0 : R3) 1) + ∫⁻ x, ‖g x‖ₑ ^ (3 : ℝ) := by
  refine (lintegral_mono fun x => enorm_sq_le_ind_add hg0 x).trans (le_of_eq ?_)
  rw [lintegral_add_left (show Measurable ((closedBall (0 : R3) 1).indicator (1 : R3 → ℝ≥0∞)) from
      measurable_one.indicator measurableSet_closedBall),
    lintegral_indicator_one measurableSet_closedBall]

def ptA (s : ℝ) (g : R3 → ℂ) (h x : R3) : ℝ≥0∞ :=
  ‖g x - g (x + h)‖ₑ ^ (3 : ℝ) / ‖x - (x + h)‖ₑ ^ (3 + 3 * s)
def ptB (r s : ℝ) (h x : R3) : ℝ≥0∞ := (closedBall (0 : R3) 2).indicator 1 x * nearK r s h
def ptC (r : ℝ) (g : R3 → ℂ) (h x : R3) : ℝ≥0∞ :=
  2 * (‖g x‖ₑ ^ (2 : ℝ) + ‖g (x + h)‖ₑ ^ (2 : ℝ)) * farK r h

theorem pt_bound' {r s : ℝ} (hr : 0 < r) {g : R3 → ℂ} (hg0 : ∀ z, 1 < ‖z‖ → g z = 0)
    (h x : R3) :
    ‖g (x + h) - g x‖ₑ ^ (2 : ℝ) / ‖h‖ₑ ^ (3 + 2 * r) ≤ ptA s g h x + ptB r s h x + ptC r g h x :=
  pt_bound hr hg0 x h

theorem measurable_ptA (s : ℝ) {g : R3 → ℂ} (hg : Measurable g) :
    Measurable (Function.uncurry (ptA s g)) := by
  unfold ptA Function.uncurry
  exact (((hg.comp measurable_snd).sub
      (hg.comp (measurable_snd.add measurable_fst))).eNorm.pow_const
      _).div ((measurable_snd.sub (measurable_snd.add measurable_fst)).eNorm.pow_const _)

theorem measurable_ptB (r s : ℝ) : Measurable (Function.uncurry (ptB r s)) := by
  unfold ptB Function.uncurry
  exact ((measurable_one.indicator measurableSet_closedBall).comp measurable_snd).mul
      ((measurable_nearK r s).comp measurable_fst)

theorem measurable_ptC (r : ℝ) {g : R3 → ℂ} (hg : Measurable g) :
    Measurable (Function.uncurry (ptC r g)) := by
  unfold ptC Function.uncurry
  exact (measurable_const.mul (((hg.comp measurable_snd).eNorm.pow_const _).add
      ((hg.comp (measurable_snd.add measurable_fst)).eNorm.pow_const _))).mul
      ((measurable_farK r).comp measurable_fst)

theorem lintegral_ptA (s : ℝ) {g : R3 → ℂ} (hg : Measurable g) :
    ∫⁻ h, ∫⁻ x, ptA s g h x = UnboundedMagneticStability3D.slobD s g := by
  rw [lintegral_lintegral_swap (measurable_ptA s hg).aemeasurable]
  unfold UnboundedMagneticStability3D.slobD
  refine lintegral_congr fun x => ?_
  exact lintegral_add_left_eq_self
    (fun y => ‖g x - g y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * s)) x

theorem lintegral_ptB (r s : ℝ) :
    ∫⁻ h, ∫⁻ x, ptB r s h x = volume (closedBall (0 : R3) 2) * ∫⁻ h, nearK r s h := by
  have hx : ∀ h, ∫⁻ x, ptB r s h x = volume (closedBall (0 : R3) 2) * nearK r s h := fun h => by
    unfold ptB
    rw [lintegral_mul_const _ (measurable_one.indicator measurableSet_closedBall),
      lintegral_indicator_one measurableSet_closedBall]
  rw [lintegral_congr hx, lintegral_const_mul _ (measurable_nearK r s)]

theorem lintegral_ptC (r : ℝ) {g : R3 → ℂ} (hg : Measurable g) :
    ∫⁻ h, ∫⁻ x, ptC r g h x = 4 * (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ)) * ∫⁻ h, farK r h := by
  have hx : ∀ h, ∫⁻ x, ptC r g h x = 4 * (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ)) * farK r h := fun h => by
    unfold ptC
    rw [lintegral_mul_const' _ _ (by unfold farK; exact ENNReal.ofReal_ne_top),
      lintegral_const_mul' _ _ (by norm_num),
      lintegral_add_left (hg.eNorm.pow_const _),
      lintegral_add_right_eq_self (fun x => ‖g x‖ₑ ^ (2 : ℝ)) h]
    ring
  rw [lintegral_congr hx, lintegral_const_mul _ (measurable_farK r)]

theorem gag2_le_sum {r s : ℝ} (hr : 0 < r) {g : R3 → ℂ} (hg : Measurable g)
    (hg0 : ∀ z, 1 < ‖z‖ → g z = 0) :
    gag2 r g ≤ UnboundedMagneticStability3D.slobD s g +
      volume (closedBall (0 : R3) 2) * (∫⁻ h, nearK r s h) +
      4 * (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ)) * ∫⁻ h, farK r h := by
  rw [← lintegral_ptA s hg, ← lintegral_ptB r s, ← lintegral_ptC r hg]
  have mA := measurable_ptA s hg
  have mB := measurable_ptB r s
  have mC := measurable_ptC r hg
  unfold gag2
  calc ∫⁻ h, ∫⁻ x, ‖g (x + h) - g x‖ₑ ^ (2 : ℝ) / ‖h‖ₑ ^ (3 + 2 * r)
      ≤ ∫⁻ h, ∫⁻ x, (ptA s g h x + ptB r s h x + ptC r g h x) :=
        lintegral_mono fun h => lintegral_mono fun x => pt_bound' hr hg0 h x
    _ = ∫⁻ h, ((∫⁻ x, ptA s g h x) + (∫⁻ x, ptB r s h x) + ∫⁻ x, ptC r g h x) := by
        refine lintegral_congr fun h => ?_
        have c1 : Measurable (ptC r g h) := mC.of_uncurry_left
        have c2 : Measurable (ptB r s h) := mB.of_uncurry_left
        rw [lintegral_add_right _ c1, lintegral_add_right _ c2]
    _ = _ := by
        have c1 : Measurable (fun h => ∫⁻ x, ptC r g h x) := mC.lintegral_prod_right
        have c2 : Measurable (fun h => ∫⁻ x, ptB r s h x) := mB.lintegral_prod_right
        rw [lintegral_add_right _ c1, lintegral_add_right _ c2]

/-- **Part B.** The `L²` double integral (and the `L²` norm) from `Qf s g`, on the unit ball. -/
theorem gag2_le {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : R3 → ℂ, Measurable g → (∀ z, 1 < ‖z‖ → g z = 0) →
      gag2 r g ≤ C * (1 + UnboundedMagneticStability3D.Qf s g) ∧
      ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ≤ C * (1 + UnboundedMagneticStability3D.Qf s g) := by
  set V1 := volume (closedBall (0 : R3) 1)
  set V2 := volume (closedBall (0 : R3) 2)
  set In := ∫⁻ h, nearK r s h
  set If := ∫⁻ h, farK r h
  have hV1 : V1 ≠ ⊤ := measure_closedBall_lt_top.ne
  have hV2 : V2 ≠ ⊤ := measure_closedBall_lt_top.ne
  have hN : In ≠ ⊤ := lintegral_nearK_ne_top hrs
  have hF : If ≠ ⊤ := lintegral_farK_ne_top hr
  set K := V2 * In + 4 * If * V1
  have hK : K ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hV2 hN,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hF) hV1⟩
  refine ⟨K + (1 + 4 * If) + V1, ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hK,
    ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top (by norm_num) hF⟩⟩, hV1⟩,
    fun g hg hg0 => ?_⟩
  have hL2 := lintegral_sq_le hg hg0
  have hG := gag2_le_sum (s := s) hr hg hg0
  set L3 := ∫⁻ x, ‖g x‖ₑ ^ (3 : ℝ)
  set L2 := ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ)
  set SD := UnboundedMagneticStability3D.slobD s g
  set Q := UnboundedMagneticStability3D.Qf s g
  have hQ : Q = L3 + SD := rfl
  have hQ3 : L3 ≤ Q := by rw [hQ]; exact le_self_add
  have hQS : SD ≤ Q := by rw [hQ]; exact le_add_self
  have e : (K + (1 + 4 * If) + V1) * (1 + Q) =
      K + (1 + 4 * If) + V1 + (K * Q + (1 + 4 * If) * Q + V1 * Q) := by ring
  rw [e]
  constructor
  · calc gag2 r g ≤ SD + V2 * In + 4 * L2 * If := hG
      _ ≤ Q + V2 * In + 4 * (V1 + Q) * If := by gcongr; exact hL2.trans (by gcongr)
      _ = K + (1 + 4 * If) * Q := by simp only [K]; ring
      _ ≤ _ := by
          gcongr ?_ + ?_
          · exact le_self_add.trans le_self_add
          · exact le_add_self.trans le_self_add
  · calc L2 ≤ V1 + Q := hL2.trans (by gcongr)
      _ ≤ _ := by
          gcongr ?_ + ?_
          · exact le_add_self
          · calc Q = 1 * Q := (one_mul Q).symm
              _ ≤ (1 + 4 * If) * Q := by gcongr; exact le_self_add
              _ ≤ _ := le_add_self.trans le_self_add

theorem gag2_eq (r : ℝ) {g : R3 → ℂ} (hg : Measurable g) :
    ∫⁻ h, (∫⁻ x, ‖g (x + h) - g x‖ₑ ^ (2 : ℝ)) / ‖h‖ₑ ^ (3 + 2 * r) = gag2 r g := by
  unfold gag2
  refine lintegral_congr fun h => ?_
  have hm : Measurable fun x => ‖g (x + h) - g x‖ₑ ^ (2 : ℝ) :=
    ((hg.comp (measurable_id.add_const h)).sub hg).eNorm.pow_const _
  rw [div_eq_mul_inv, ← lintegral_mul_const _ hm]
  simp only [div_eq_mul_inv]

/-- **The weight bound.** `∫ (|ξ|^{2r} + 1) |𝓕 g|² ≤ C (1 + Qf s g)` for continuous compactly
supported `g` vanishing off the unit ball, `0 < r < s`. -/
theorem lintegral_weight_le {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : R3 → ℂ, Continuous g → HasCompactSupport g →
      (∀ z, 1 < ‖z‖ → g z = 0) →
      ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * r) + 1) * ‖𝓕 g ξ‖ₑ ^ (2 : ℝ) ≤
        C * (1 + UnboundedMagneticStability3D.Qf s g) := by
  obtain ⟨C, hC, hb⟩ := gag2_le hr hrs
  refine ⟨kerC⁻¹ * C + C, ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.2 kerC_ne_zero) hC, hC⟩, fun g hg hgc hg0 => ?_⟩
  obtain ⟨h1, h2⟩ := hb g hg.measurable hg0
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hgc
  have hFc : Continuous (𝓕 g) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (by exact continuous_inner) hgi
  have hA := lintegral_rpow_fourier_le hr hg hgc
  rw [gag2_eq r hg.measurable] at hA
  set Q := UnboundedMagneticStability3D.Qf s g
  set I := ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * r)) * ‖𝓕 g ξ‖ₑ ^ (2 : ℝ)
  have hI : I ≤ kerC⁻¹ * (C * (1 + Q)) :=
    calc I = kerC⁻¹ * (kerC * I) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel kerC_ne_zero kerC_ne_top, one_mul]
      _ ≤ kerC⁻¹ * (C * (1 + Q)) := mul_le_mul' le_rfl (hA.trans h1)
  have e : ∀ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * r) + 1) * ‖𝓕 g ξ‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (‖ξ‖ ^ (2 * r)) * ‖𝓕 g ξ‖ₑ ^ (2 : ℝ) + ‖𝓕 g ξ‖ₑ ^ (2 : ℝ) := fun ξ => by
    rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]
  rw [lintegral_congr e, lintegral_add_right _ (hFc.measurable.eNorm.pow_const _),
    lintegral_fourier_sq hg hgc, add_mul, mul_assoc]
  exact add_le_add hI h2

/-! ### Part C: the frame average -/

section PartC

open HabermanMixedNorm3D (ev)

/-- Haberman's two norms (H:l.828) as one Fourier weight, in the frame `V`: plane coordinates
⟨V e₀, ξ⟩, ⟨V e₁, ξ⟩. -/
def habNsWt (V : R3 ≃ₗᵢ[ℝ] R3) (s : ℝ) (ξ : R3) : ℝ :=
  (1 + inner ℝ (V (ev 0)) ξ ^ 2) ^ ((-1 + 2 * s) / 2) *
      (1 + inner ℝ (V (ev 1)) ξ ^ 2) ^ ((-1 + 2 * s) / 2) +
    (1 + inner ℝ (V (ev 0)) ξ ^ 2 + inner ℝ (V (ev 1)) ξ ^ 2) ^ (-1 + s)

def habNs (V : R3 ≃ₗᵢ[ℝ] R3) (s : ℝ) (h : R3 → ℂ) : ℝ≥0∞ :=
  ∫⁻ ξ, ENNReal.ofReal (habNsWt V s ξ) * ‖𝓕 h ξ‖ₑ ^ 2

open UnboundedMagneticStability3D HabermanAveragedBourgain3D UnboundedMagneticA2AmpNorms3D
  UnboundedMagneticFrameAvg3D BoundedMagneticCalderonStatement3D
open scoped SchwartzMap ContDiff

theorem habNsWt_habV (U : Rot) (σ : ℝ) (ξ : R3) :
    habNsWt (habV U) σ ξ = HabermanPAvgTwo.wtMix σ U ξ + HabermanPAvgTwo.wt12 σ U ξ := by
  have e0 : inner ℝ (habV U (HabermanMixedNorm3D.ev 0)) ξ = inner ℝ ξ (rotU U (bv 0)) := by
    rw [habV_ev0, real_inner_comm]; rfl
  have e1 : inner ℝ (habV U (HabermanMixedNorm3D.ev 1)) ξ ^ 2 = inner ℝ ξ (rotU U (bv 1)) ^ 2 := by
    rw [habV_ev1]
    simp only [UnboundedMagneticExpand3D.rotHabFrame, inner_neg_left, neg_sq, real_inner_comm]
  simp only [habNsWt, HabermanPAvgTwo.wtMix, HabermanPAvgTwo.wt12, e0, e1]
  rw [show (-1 + 2 * σ) / 2 = -(1 / 2 - σ) by ring, show -1 + σ = -(1 - σ) by ring]

theorem sum_enorm_fourier_pd_sq {φ : R3 → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) (ξ : R3) (l : Fin 3) :
    ‖𝓕 (pd l φ) ξ‖ₑ ^ 2 = ENNReal.ofReal (4 * π ^ 2 * ‖ξ l‖ ^ 2) * ‖𝓕 φ ξ‖ₑ ^ 2 := by
  rw [fourier_pd hφ hc, eNorm_mul, mul_pow, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  congr 2
  simp only [norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, abs_of_pos pi_pos,
    mul_one, mul_pow, sq_abs]
  norm_num

theorem sum_ofReal_coord_sq (ξ : R3) :
    ∑ l : Fin 3, ENNReal.ofReal (4 * π ^ 2 * ‖ξ l‖ ^ 2) = ENNReal.ofReal (4 * π ^ 2 * ‖ξ‖ ^ 2) := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.mul_sum,
    EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]

/-- The low-pass kernel `𝓕⁻ lpBump`, as a Schwartz function. -/
def nsKer : 𝓢(R3, ℂ) := 𝓕⁻ HabermanDyadicSlob3D.lpBump

theorem nsLow_eq_convK {N : ℝ} (hN : 0 < N) {A : R3 → ℂ} (hA : Integrable A) :
    HabermanDyadicSlob3D.lpLow N A = convK (dil N nsKer) A := by
  funext x
  rw [HabermanDyadicSlob3D.lpLow_eq_conv hN hA]
  unfold convK
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [HabermanDyadicSlob3D.lpKer, HabermanDyadicSlob3D.kerDil, dil, nsKer,
    SchwartzMap.fourierInv_coe, Complex.real_smul]

theorem ns_ofReal_re_lpLow (N : ℝ) (A : R3 → ℝ) (x : R3) :
    (((HabermanDyadicSlob3D.lpLow N (fun y => (A y : ℂ)) x).re : ℝ) : ℂ) =
      HabermanDyadicSlob3D.lpLow N (fun y => (A y : ℂ)) x :=
  Complex.conj_eq_iff_re.1
    (UnboundedMagneticSrcSplit3D.conj_lpLow N (fun _ => Complex.conj_ofReal _) x)

/-- The `U`-free pieces `ψ · P_{≤N} Aⱼ`. -/
def nsH (ψ : R3 → ℂ) (N : ℝ) (P : MagPot) (j : Fin 3) (a : R3) : ℂ :=
  ψ a * convK (dil N nsKer) (fun y => (P.A j y : ℂ)) a

theorem gsOne_eq_sum {N : ℝ} (hN : 0 < N) (ψ : R3 → ℂ) (U : Rot) {P : MagPot}
    (hA : ∀ j, Integrable (fun y => (P.A j y : ℂ))) :
    gsOne ψ N U P = fun x => ∑ j, rotFrameZ U j * nsH ψ N P j x := by
  funext x
  rw [gsOne_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ns_ofReal_re_lpLow, nsLow_eq_convK hN (hA j), nsH]
  ring

theorem fourier_sum_mul {c : Fin 3 → ℂ} {h : Fin 3 → R3 → ℂ} (hi : ∀ j, Integrable (h j))
    (ξ : R3) : 𝓕 (fun x => ∑ j, c j * h j x) ξ = ∑ j, c j * 𝓕 (h j) ξ := by
  have hint : ∀ j, Integrable (fun v : R3 => 𝐞 (-inner ℝ v ξ) • (c j * h j v)) := fun j => by
    refine ((hi j).const_mul (c j)).mono ?_ (Filter.Eventually.of_forall fun v =>
      (Circle.norm_smul _ _).le)
    exact ((Real.continuous_fourierChar.comp
      ((continuous_id.inner continuous_const).neg)).aestronglyMeasurable).smul
        ((hi j).const_mul (c j)).1
  simp only [Real.fourier_eq, Finset.smul_sum]
  rw [integral_finsetSum _ (fun j _ => hint j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [Circle.smul_def, smul_eq_mul]
  ring

theorem enorm_sum_sq_le {c F : Fin 3 → ℂ} (hc : ∀ j, ‖c j‖ ≤ 2) :
    ‖∑ j, c j * F j‖ₑ ^ 2 ≤ 12 * ∑ j, ‖F j‖ₑ ^ 2 := by
  have hr : ‖∑ j, c j * F j‖ ^ 2 ≤ 12 * ∑ j, ‖F j‖ ^ 2 := by
    have h1 : ‖∑ j, c j * F j‖ ≤ ∑ j, 2 * ‖F j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
        rw [norm_mul]; gcongr; exact hc j)
    have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin 3 => 2 * ‖F j‖)
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at h2
    calc ‖∑ j, c j * F j‖ ^ 2 ≤ (∑ j, 2 * ‖F j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ 3 * ∑ j, (2 * ‖F j‖) ^ 2 := h2
      _ = 12 * ∑ j, ‖F j‖ ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  have e : ∀ z : ℂ, ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := fun z => by
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  simp only [e]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
    show (12 : ℝ≥0∞) = ENNReal.ofReal 12 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal hr

theorem integrable_A_of_classR {R ε₀ s t M : ℝ} {P : MagPot}
    (hP : UnboundedMagneticClassR3D.HabMagClassR R ε₀ s t M P)
    (hv : ∀ j x, x ∉ closedBall (0 : R3) R → P.A j x = 0) (j : Fin 3) :
    Integrable (fun y => (P.A j y : ℂ)) := by
  have hm : MemLp (P.A j) 3 volume := hP.1 j
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : R3) R)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have hi : IntegrableOn (P.A j) (closedBall (0 : R3) R) :=
    (hm.restrict _).integrable (by norm_num)
  have he : P.A j = (closedBall (0 : R3) R).indicator (P.A j) := by
    funext x
    by_cases hx : x ∈ closedBall (0 : R3) R
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hv j x hx]
  have : Integrable (P.A j) := by rw [he]; exact hi.integrable_indicator measurableSet_closedBall
  exact this.ofReal

theorem integrable_A_of_class {ε₀ s t M : ℝ} {P : MagPot} (hP : HabMagClass ε₀ s t M P)
    (hv : ∀ j x, x ∉ closedBall (0 : R3) (1 / 2) → P.A j x = 0) (j : Fin 3) :
    Integrable (fun y => (P.A j y : ℂ)) :=
  integrable_A_of_classR ((UnboundedMagneticClassR3D.habMagClassR_half ε₀ s t M P).2 hP) hv j

/-- The `U`-free majorant `4π² · 12 Σⱼ |𝓕(ψ P_{≤N}Aⱼ)|²`. -/
def nsF (ψ : R3 → ℂ) (N : ℝ) (P : MagPot) (ξ : R3) : ℝ≥0∞ :=
  ENNReal.ofReal (4 * π ^ 2) * (12 * ∑ j, ‖𝓕 (nsH ψ N P j) ξ‖ₑ ^ 2)

/-- The frame integrand. -/
def nsG (σ : ℝ) (ψ : R3 → ℂ) (N : ℝ) (P : MagPot) (U : Rot) (ξ : R3) : ℝ≥0∞ :=
  ENNReal.ofReal (‖ξ‖ ^ 2 * HabermanPAvgTwo.wtMix σ U ξ + ‖ξ‖ ^ 2 * HabermanPAvgTwo.wt12 σ U ξ) *
    (ENNReal.ofReal (4 * π ^ 2) * ‖∑ j, rotFrameZ U j * 𝓕 (nsH ψ N P j) ξ‖ₑ ^ 2)

theorem continuous_coord (l : Fin 3) : Continuous fun ξ : R3 => ξ l :=
  (EuclideanSpace.proj (𝕜 := ℝ) l).continuous

theorem continuous_rotFrameZ (j : Fin 3) : Continuous fun U : Rot => rotFrameZ U j := by
  unfold rotFrameZ
  exact (Complex.continuous_ofReal.comp
      ((continuous_coord j).comp (continuous_rotU_apply (bv 0)))).add
    (continuous_const.mul
      (Complex.continuous_ofReal.comp ((continuous_coord j).comp (continuous_rotU_apply (bv 1)))))

/-- **Frame average, uniform in N and in the pair**, for the class at any `A`-support radius `R`
(`R < 1` in use; nothing here needs it). -/
theorem habNs_avg_le_R (R ε₀ s t M : ℝ) (hs : 0 < s) (hs1 : s < 1) (ψ : 𝓢(R3, ℂ))
    (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) (hψs : tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 1) :
    ∃ σ C : ℝ, 0 < σ ∧ 0 ≤ C ∧ ∀ P : MagPot,
      UnboundedMagneticClassR3D.HabMagClassR R ε₀ s t M P →
      (∀ j, Measurable (P.A j)) → (∀ j x, x ∉ closedBall (0 : R3) R → P.A j x = 0) →
      ∀ N : ℝ, 1 ≤ N →
        Measurable (fun U : Rot => ∑ l : Fin 3, habNs (habV U) σ (pd l (gsOne ψ N U P))) ∧
        ∫⁻ U, ∑ l : Fin 3, habNs (habV U) σ (pd l (gsOne ψ N U P)) ∂rotRho ≤ ENNReal.ofReal C := by
  set σ := s / 4 with hσ
  have hσ0 : 0 < σ := by positivity
  have hψ : ContDiff ℝ (⊤ : ℕ∞) (ψ : R3 → ℂ) := ψ.smooth ⊤
  have hψc : HasCompactSupport (ψ : R3 → ℂ) :=
    HasCompactSupport.intro' (isCompact_closedBall 0 1) isClosed_closedBall
      fun z hz => image_eq_zero_of_notMem_tsupport fun hm => hz (hψs hm)
  have hψ0 : ∀ z : R3, 1 < ‖z‖ → (ψ : R3 → ℂ) z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun hm => by
      have := hψs hm
      rw [mem_closedBall_zero_iff] at this
      linarith
  obtain ⟨L, hL⟩ := hψ.lipschitzWith_of_hasCompactSupport hψc (by simp)
  have hψL : ∀ a b, ‖(ψ : R3 → ℂ) a - ψ b‖ ≤ L * ‖a - b‖ := fun a b => by
    have := hL.dist_le_mul a b
    rwa [dist_eq_norm, dist_eq_norm] at this
  obtain ⟨Cm, hCm, hmix⟩ := HabermanPAvgTwo.pavg2_wtMix (σ := σ) hσ0 (by rw [hσ]; linarith)
  obtain ⟨C12, hC12, h12⟩ := HabermanPAvgTwo.pavg2_wt12 (σ := σ) hσ0 (by rw [hσ]; linarith)
  obtain ⟨W1, hW1, hw1⟩ := lintegral_weight_le (r := 2 * σ) (s := s) (by positivity)
    (by rw [hσ]; linarith)
  obtain ⟨W2, hW2, hw2⟩ := lintegral_weight_le (r := σ) (s := s) hσ0 (by rw [hσ]; linarith)
  set B : ℝ≥0∞ := cutC 1 L s * (ENNReal.ofReal (∫ z, ‖nsKer z‖) ^ (3 : ℝ) *
    (2 * ENNReal.ofReal ε₀ ^ (3 : ℝ)))
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top (cutC_ne_top hs hs1)
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (by norm_num)
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)))
  set T : ℝ≥0∞ := Cm * (ENNReal.ofReal (4 * π ^ 2) * (12 * (3 * (W1 * (1 + B))))) +
    C12 * (ENNReal.ofReal (4 * π ^ 2) * (12 * (3 * (W2 * (1 + B)))))
  have hT : T ≠ ⊤ := by
    have h1 : (1 : ℝ≥0∞) + B ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hB⟩
    have hk : ∀ W : ℝ≥0∞, W ≠ ⊤ →
        ENNReal.ofReal (4 * π ^ 2) * (12 * (3 * (W * (1 + B)))) ≠ ⊤ := fun W hW =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by norm_num)
        (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top hW h1)))
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hCm (hk W1 hW1),
      ENNReal.mul_ne_top hC12 (hk W2 hW2)⟩
  refine ⟨σ, T.toReal, hσ0, ENNReal.toReal_nonneg, fun P hP hm hv N hN => ?_⟩
  have hN0 : 0 < N := by linarith
  have hA := integrable_A_of_classR hP hv
  have hHc : ∀ j, Continuous (nsH ψ N P j) := fun j =>
    ψ.continuous.mul (continuous_convK_dil nsKer hN0 (hA j))
  have hHcs : ∀ j, HasCompactSupport (nsH ψ N P j) := fun j => hψc.mul_right
  have hH0 : ∀ j z, 1 < ‖z‖ → nsH ψ N P j z = 0 := fun j z hz => by simp [nsH, hψ0 z hz]
  have hHi : ∀ j, Integrable (nsH ψ N P j) := fun j =>
    (hHc j).integrable_of_hasCompactSupport (hHcs j)
  have hFc : ∀ j, Continuous (𝓕 (nsH ψ N P j)) := fun j =>
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) (hHi j)
  -- the class bound on each piece
  have hQ : ∀ j, Qf s (nsH ψ N P j) ≤ B := fun j => by
    have h1 := Qf_term_le (χ := (ψ : R3 → ℂ)) ψ.continuous.measurable hs zero_le_one L.2 hψ1 hψL
      nsKer hN0 (hA j) (Complex.measurable_ofReal.comp (hm j))
    refine le_trans h1 (mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_))
    calc Qf s (fun y => (P.A j y : ℂ))
        ≤ 2 * slobNorm s (fun y => (P.A j y : ℂ)) ^ (3 : ℝ) :=
          add_le_two_slobNorm s (Complex.measurable_ofReal.comp (hm j)).aestronglyMeasurable
      _ ≤ 2 * ENNReal.ofReal ε₀ ^ (3 : ℝ) := by
          gcongr
          exact (Finset.single_le_sum (f := fun j => slobNorm s (fun y => (P.A j y : ℂ)))
            (fun _ _ => zero_le) (Finset.mem_univ j)).trans hP.2.2.1
  -- the weight bound on the majorant
  have hf : Measurable (nsF ψ N P) := by
    unfold nsF
    exact measurable_const.mul (measurable_const.mul
      (Finset.measurable_sum _ fun j _ => (hFc j).measurable.eNorm.pow_const 2))
  have hWj : ∀ (r : ℝ) (W : ℝ≥0∞), (∀ g : R3 → ℂ, Continuous g → HasCompactSupport g →
      (∀ z, 1 < ‖z‖ → g z = 0) →
      ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * r) + 1) * ‖𝓕 g ξ‖ₑ ^ (2 : ℝ) ≤ W * (1 + Qf s g)) →
      ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * r) + 1) * nsF ψ N P ξ ≤
        ENNReal.ofReal (4 * π ^ 2) * (12 * (3 * (W * (1 + B)))) := fun r W hw => by
    have hmj : ∀ j, Measurable fun ξ : R3 =>
        ENNReal.ofReal (‖ξ‖ ^ (2 * r) + 1) * ‖𝓕 (nsH ψ N P j) ξ‖ₑ ^ 2 := fun j =>
      ((measurable_norm.pow_const _).add measurable_const).ennreal_ofReal.mul
        ((hFc j).measurable.eNorm.pow_const _)
    calc ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * r) + 1) * nsF ψ N P ξ
        = ENNReal.ofReal (4 * π ^ 2) * (12 * ∑ j,
            ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * r) + 1) * ‖𝓕 (nsH ψ N P j) ξ‖ₑ ^ 2) := by
          rw [← lintegral_finsetSum _ (fun j _ => hmj j), ← lintegral_const_mul' _ _ (by norm_num),
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun ξ => ?_
          rw [nsF]
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ENNReal.ofReal (4 * π ^ 2) * (12 * ∑ _j : Fin 3, W * (1 + B)) := by
          gcongr with j
          have := hw (nsH ψ N P j) (hHc j) (hHcs j) (hH0 j)
          simp only [ENNReal.rpow_two] at this
          exact this.trans (by gcongr; exact hQ j)
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat]
  -- the identity in each frame
  have hζ : ∀ U j, ‖rotFrameZ U j‖ ≤ 2 := fun U j =>
    BoundedMagneticCalderonPhase3D.norm_le_two_of_isUnitCR
      (UnboundedMagneticEskinRalston3D.isUnitCR_rotFrameZ U) j
  have hId : ∀ U, ∑ l : Fin 3, habNs (habV U) σ (pd l (gsOne ψ N U P)) =
      ∫⁻ ξ, nsG σ ψ N P U ξ := fun U => by
    have hg : ContDiff ℝ (⊤ : ℕ∞) (gsOne ψ N U P) := contDiff_gsOne hψ hN0 U hA
    have hgc := hasCompactSupport_gsOne hψc N U P
    have hWm : Measurable (habNsWt (habV U) σ) := by unfold habNsWt; fun_prop
    unfold habNs
    simp_rw [sum_enorm_fourier_pd_sq hg hgc]
    have hgF : Continuous (𝓕 (gsOne ψ N U P)) := VectorFourier.fourierIntegral_continuous
      Real.continuous_fourierChar (by exact continuous_inner)
      (hg.continuous.integrable_of_hasCompactSupport hgc)
    have hml : ∀ l : Fin 3, Measurable fun ξ : R3 => ENNReal.ofReal (habNsWt (habV U) σ ξ) *
        (ENNReal.ofReal (4 * π ^ 2 * ‖ξ l‖ ^ 2) * ‖𝓕 (gsOne ψ N U P) ξ‖ₑ ^ 2) := fun l =>
      hWm.ennreal_ofReal.mul
        ((continuous_const.mul ((continuous_coord l).norm.pow 2)).measurable.ennreal_ofReal.mul
          (hgF.measurable.eNorm.pow_const _))
    rw [← lintegral_finsetSum _ (fun l _ => hml l)]
    refine lintegral_congr fun ξ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul, sum_ofReal_coord_sq, habNsWt_habV,
      gsOne_eq_sum hN0 _ U hA, fourier_sum_mul hHi, nsG, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul' (by positivity), ← ENNReal.ofReal_mul' (by positivity)]
    congr 2
    ring
  -- measurability in the frame
  have hGm : Measurable (Function.uncurry (nsG σ ψ N P)) := by
    unfold nsG Function.uncurry
    exact (((HabermanPAvgTwo.measurable_wtMix σ).add
      (HabermanPAvgTwo.measurable_wt12 σ)).ennreal_ofReal).mul (measurable_const.mul
        ((Finset.measurable_sum _ fun j _ => ((continuous_rotFrameZ j).measurable.comp
          measurable_fst).mul ((hFc j).measurable.comp measurable_snd)).eNorm.pow_const 2))
  have hfun : (fun U : Rot => ∑ l : Fin 3, habNs (habV U) σ (pd l (gsOne ψ N U P))) =
      fun U => ∫⁻ ξ, nsG σ ψ N P U ξ := funext hId
  refine ⟨hfun ▸ hGm.lintegral_prod_right, ?_⟩
  -- the bound
  have hpt : ∀ U ξ, nsG σ ψ N P U ξ ≤
      ENNReal.ofReal (‖ξ‖ ^ 2 * HabermanPAvgTwo.wtMix σ U ξ) * nsF ψ N P ξ +
        ENNReal.ofReal (‖ξ‖ ^ 2 * HabermanPAvgTwo.wt12 σ U ξ) * nsF ψ N P ξ := fun U ξ => by
    have ha : 0 ≤ ‖ξ‖ ^ 2 * HabermanPAvgTwo.wtMix σ U ξ := by
      unfold HabermanPAvgTwo.wtMix; positivity
    have hb : 0 ≤ ‖ξ‖ ^ 2 * HabermanPAvgTwo.wt12 σ U ξ := by
      unfold HabermanPAvgTwo.wt12; positivity
    rw [← add_mul, ← ENNReal.ofReal_add ha hb, nsG, nsF]
    gcongr
    exact enorm_sum_sq_le (hζ U)
  have hJ1 : Measurable (Function.uncurry fun (U : Rot) (ξ : R3) =>
      ENNReal.ofReal (‖ξ‖ ^ 2 * HabermanPAvgTwo.wtMix σ U ξ) * nsF ψ N P ξ) :=
    (HabermanPAvgTwo.measurable_wtMix σ).ennreal_ofReal.mul (hf.comp measurable_snd)
  have hJ2 : Measurable (Function.uncurry fun (U : Rot) (ξ : R3) =>
      ENNReal.ofReal (‖ξ‖ ^ 2 * HabermanPAvgTwo.wt12 σ U ξ) * nsF ψ N P ξ) :=
    (HabermanPAvgTwo.measurable_wt12 σ).ennreal_ofReal.mul (hf.comp measurable_snd)
  calc ∫⁻ U, ∑ l : Fin 3, habNs (habV U) σ (pd l (gsOne ψ N U P)) ∂rotRho
      = ∫⁻ U, (∫⁻ ξ, nsG σ ψ N P U ξ) ∂rotRho := lintegral_congr hId
    _ ≤ ∫⁻ U, ((∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ 2 * HabermanPAvgTwo.wtMix σ U ξ) * nsF ψ N P ξ) +
          ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ 2 * HabermanPAvgTwo.wt12 σ U ξ) * nsF ψ N P ξ) ∂rotRho :=
        lintegral_mono fun U => (lintegral_mono fun ξ => hpt U ξ).trans
          (le_of_eq (lintegral_add_left hJ1.of_uncurry_left _))
    _ = (∫⁻ U, (∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ 2 * HabermanPAvgTwo.wtMix σ U ξ) * nsF ψ N P ξ)
            ∂rotRho) +
          ∫⁻ U, (∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ 2 * HabermanPAvgTwo.wt12 σ U ξ) * nsF ψ N P ξ)
            ∂rotRho := lintegral_add_left hJ1.lintegral_prod_right _
    _ ≤ Cm * (∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * (2 * σ)) + 1) * nsF ψ N P ξ) +
          C12 * ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * σ) + 1) * nsF ψ N P ξ :=
        add_le_add (hmix _ hf) (h12 _ hf)
    _ ≤ T := add_le_add (mul_le_mul' le_rfl (hWj (2 * σ) W1 hw1))
          (mul_le_mul' le_rfl (hWj σ W2 hw2))
    _ = ENNReal.ofReal T.toReal := (ENNReal.ofReal_toReal hT).symm

/-- **Frame average at the class radius `1/2`** (as frozen in `a2/A2_NS_AVG_FREEZE.md`): the case
`R = 1/2` of `habNs_avg_le_R`. -/
theorem habNs_avg_le (ε₀ s t M : ℝ) (hs : 0 < s) (hs1 : s < 1) (ψ : 𝓢(R3, ℂ))
    (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) (hψs : tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 1) :
    ∃ σ C : ℝ, 0 < σ ∧ 0 ≤ C ∧ ∀ P : MagPot, HabMagClass ε₀ s t M P →
      (∀ j, Measurable (P.A j)) → (∀ j x, x ∉ closedBall (0 : R3) (1 / 2) → P.A j x = 0) →
      ∀ N : ℝ, 1 ≤ N →
        Measurable (fun U : Rot => ∑ l : Fin 3, habNs (habV U) σ (pd l (gsOne ψ N U P))) ∧
        ∫⁻ U, ∑ l : Fin 3, habNs (habV U) σ (pd l (gsOne ψ N U P)) ∂rotRho ≤ ENNReal.ofReal C := by
  obtain ⟨σ, C, hσ, hC, h⟩ := habNs_avg_le_R (1 / 2) ε₀ s t M hs hs1 ψ hψ1 hψs
  exact ⟨σ, C, hσ, hC, fun P hP =>
    h P ((UnboundedMagneticClassR3D.habMagClassR_half ε₀ s t M P).2 hP)⟩

end PartC

end MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
