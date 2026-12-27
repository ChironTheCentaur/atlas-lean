/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticRieszSlob3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticSlobLink3D

/-!
# MS8a-G0b(1): the `L³` part, and the full `slobNorm` bound for dyadic kernel sums

For a Schwartz kernel `K` with `∫ K = 0`, `0 < σ < 1` and `f` vanishing off `closedBall 0 R`, the
dyadic sums `T_S f = ∑_{k ∈ S} dil (2^k) K ∗ f` satisfy `slobNorm σ (T_S f) ≤ C · slobNorm σ f`,
uniformly in the finite set `S ⊆ ℤ` (`slobNorm_rzT_le`). Per piece:

* high scales: mean-zero Hölder, `∫ |dil N K| · trD f ≤ 2⁷ B N^{-3σ} slobD σ f`
  (`lintegral_convK_dil_high`), so `‖dil N K ∗ f‖₃ ≤ N^{-σ} Q₁`;
* low scales: `‖dil N K ∗ f‖_∞ ≤ N³ 2⁷ B ‖f‖₁` and `‖dil N K ∗ f‖₁ ≤ ‖K‖₁‖f‖₁`, so
  `‖dil N K ∗ f‖₃ ≤ N² Q₂` (`lintegral_convK_dil_low`);
* the profile `min (N², N^{-σ})` sums over dyadic `N` (`sum_rzMin_le`), and
  `‖f‖₁ ≤ |B_R|^{2/3} ‖f‖₃` uses the compact support.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

open MeasureTheory Set Filter
open scoped ENNReal LineDeriv SchwartzMap FourierTransform
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D

/-! ## 1. High scales -/

theorem rzl_real {N r σ : ℝ} (hN : 0 < N) (hr : 0 ≤ r) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    N ^ 3 * ((1 + N * r) ^ 7)⁻¹ * r ^ (3 + 3 * σ) ≤ N ^ (-(3 * σ)) := by
  set u := N * r with hu_def
  have hu : 0 ≤ u := mul_nonneg hN.le hr
  have hNu : N ^ 3 * r ^ (3 + 3 * σ) = N ^ (-(3 * σ)) * u ^ (3 + 3 * σ) := by
    rw [hu_def, Real.mul_rpow hN.le hr, ← mul_assoc, ← Real.rpow_add hN,
      show -(3 * σ) + (3 + 3 * σ) = ((3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have h1 : u ^ (3 + 3 * σ) ≤ (1 + u) ^ 7 := by
    calc u ^ (3 + 3 * σ) ≤ (1 + u) ^ (3 + 3 * σ) :=
          Real.rpow_le_rpow hu (by linarith) (by linarith)
      _ ≤ (1 + u) ^ ((7 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
      _ = (1 + u) ^ 7 := Real.rpow_natCast _ _
  have h2 : u ^ (3 + 3 * σ) * ((1 + u) ^ 7)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]; exact (div_le_one (by positivity)).2 h1
  calc N ^ 3 * ((1 + N * r) ^ 7)⁻¹ * r ^ (3 + 3 * σ)
      = N ^ (-(3 * σ)) * (u ^ (3 + 3 * σ) * ((1 + u) ^ 7)⁻¹) := by
        rw [mul_right_comm, hNu, ← hu_def]; ring
    _ ≤ N ^ (-(3 * σ)) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := mul_one _

theorem rzWd_mul_rpow_le (K : 𝓢(R3, ℂ)) {N σ : ℝ} (hN : 0 < N) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (z : R3) :
    rzWd K N z * ‖z‖ₑ ^ (3 + 3 * σ) ≤ ENNReal.ofReal (2 ^ 7 * rzB K * N ^ (-(3 * σ))) := by
  have hB := rzB_nonneg K
  calc rzWd K N z * ‖z‖ₑ ^ (3 + 3 * σ)
      ≤ ENNReal.ofReal (N ^ 3) * ENNReal.ofReal (2 ^ 7 * rzB K * ((1 + ‖N • z‖) ^ 7)⁻¹) *
          ENNReal.ofReal (‖z‖ ^ (3 + 3 * σ)) := by
        rw [rzWd, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith)]
        gcongr
        exact rzW_le K _
    _ = ENNReal.ofReal (2 ^ 7 * rzB K * (N ^ 3 * ((1 + N * ‖z‖) ^ 7)⁻¹ * ‖z‖ ^ (3 + 3 * σ))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), norm_smul,
          Real.norm_of_nonneg hN.le]
        congr 1; ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (rzl_real hN (norm_nonneg _) hσ0 hσ1) (by positivity))

/-- **High scales**: `‖dil N K ∗ f‖₃³ ≤ ‖W‖₁² · 2⁷ B N^{-3σ} · slobD σ f`. -/
theorem lintegral_convK_dil_high (K : 𝓢(R3, ℂ)) (hK0 : ∫ z, K z = 0) {N σ : ℝ} (hN : 0 < N)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {f : R3 → ℂ} (hf : Integrable f) (hfm : Measurable f) :
    ∫⁻ a, ‖convK (dil N K) f a‖ₑ ^ (3 : ℝ) ≤
      rzM K ^ (2 : ℝ) * (ENNReal.ofReal (2 ^ 7 * rzB K * N ^ (-(3 * σ))) * slobD σ f) := by
  refine (lintegral_convK_dil_rpow_le K hK0 hN hf hfm).trans ?_
  gcongr
  rw [slobD_eq_lintegral_trD hfm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · simp [trD_self_zero]
  · have h0 : ‖z‖ₑ ^ (3 + 3 * σ) ≠ 0 := (ENNReal.rpow_pos (eNorm_pos.2 hz) eNorm_ne_top).ne'
    have ht : ‖z‖ₑ ^ (3 + 3 * σ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by linarith) eNorm_ne_top
    calc rzWd K N z * trD f z
        = (rzWd K N z * ‖z‖ₑ ^ (3 + 3 * σ)) * (trD f z / ‖z‖ₑ ^ (3 + 3 * σ)) := by
          rw [mul_assoc, ENNReal.mul_div_cancel h0 ht]
      _ ≤ _ := by gcongr; exact rzWd_mul_rpow_le K hN hσ0 hσ1 z

/-! ## 2. Low scales -/

/-- `L¹` bound for convolution (Young, `p = 1`). -/
theorem lintegral_enorm_convK_le {κ f : R3 → ℂ} (hκ : Measurable κ) (hf : Measurable f) :
    ∫⁻ a, ‖convK κ f a‖ₑ ≤ (∫⁻ z, ‖κ z‖ₑ) * ∫⁻ a, ‖f a‖ₑ := by
  have hm : Measurable fun q : R3 × R3 => ‖κ q.2‖ₑ * ‖f (q.1 - q.2)‖ₑ :=
    (hκ.comp measurable_snd).eNorm.mul (hf.comp (measurable_fst.sub measurable_snd)).eNorm
  calc ∫⁻ a, ‖convK κ f a‖ₑ ≤ ∫⁻ a, ∫⁻ z, ‖κ z‖ₑ * ‖f (a - z)‖ₑ :=
        lintegral_mono fun a => (eNorm_integral_le_lintegral_eNorm _).trans_eq
          (lintegral_congr fun z => eNorm_mul _ _)
    _ = ∫⁻ z, ∫⁻ a, ‖κ z‖ₑ * ‖f (a - z)‖ₑ := lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ z, ‖κ z‖ₑ * ∫⁻ a, ‖f a‖ₑ := by
        refine lintegral_congr fun z => ?_
        rw [lintegral_const_mul' _ _ eNorm_ne_top]
        congr 1
        exact lintegral_sub_right_eq_self (fun a => ‖f a‖ₑ) z
    _ = _ := lintegral_mul_const _ hκ.eNorm

/-- Sup bound for convolution with a bounded kernel. -/
theorem enorm_convK_le_of_bound {κ f : R3 → ℂ} (hf : Measurable f) {M : ℝ≥0∞}
    (hκM : ∀ z, ‖κ z‖ₑ ≤ M) (a : R3) :
    ‖convK κ f a‖ₑ ≤ M * ∫⁻ a, ‖f a‖ₑ := by
  calc ‖convK κ f a‖ₑ ≤ ∫⁻ z, ‖κ z * f (a - z)‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ z, M * ‖f (a - z)‖ₑ := lintegral_mono fun z => by rw [eNorm_mul]; gcongr; exact hκM z
    _ = M * ∫⁻ z, ‖f (a - z)‖ₑ :=
        lintegral_const_mul _ (hf.comp (measurable_const.sub measurable_id)).eNorm
    _ = _ := by rw [lintegral_sub_left_eq_self (fun z => ‖f z‖ₑ) a]

/-- `‖dil N K‖_∞ ≤ N³ 2⁷ B`. -/
theorem enorm_dil_le_sup (K : 𝓢(R3, ℂ)) {N : ℝ} (hN : 0 < N) (z : R3) :
    ‖dil N K z‖ₑ ≤ ENNReal.ofReal (N ^ 3 * (2 ^ 7 * rzB K)) := by
  have hB := rzB_nonneg K
  refine (enorm_dil_le_rzWd K hN z).trans ?_
  rw [rzWd, ENNReal.ofReal_mul (by positivity)]
  gcongr
  refine (rzW_le K _).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : ((1 + ‖N • z‖) ^ 7)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg (N • z)]))
  calc 2 ^ 7 * rzB K * ((1 + ‖N • z‖) ^ 7)⁻¹ ≤ 2 ^ 7 * rzB K * 1 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := mul_one _

/-- **Low scales**: `‖g‖₃³ ≤ ‖g‖_∞² ‖g‖₁` with `‖g‖_∞ ≤ N³ 2⁷ B ‖f‖₁`, `‖g‖₁ ≤ ‖W‖₁ ‖f‖₁`. -/
theorem lintegral_convK_dil_low (K : 𝓢(R3, ℂ)) {N : ℝ} (hN : 0 < N) {f : R3 → ℂ}
    (hf : Integrable f) (hfm : Measurable f) :
    ∫⁻ a, ‖convK (dil N K) f a‖ₑ ^ (3 : ℝ) ≤
      (ENNReal.ofReal (N ^ 3 * (2 ^ 7 * rzB K)) * ∫⁻ a, ‖f a‖ₑ) ^ 2 *
        (rzM K * ∫⁻ a, ‖f a‖ₑ) := by
  set M := ENNReal.ofReal (N ^ 3 * (2 ^ 7 * rzB K)) * ∫⁻ a, ‖f a‖ₑ
  have hp : ∀ a, ‖convK (dil N K) f a‖ₑ ≤ M :=
    enorm_convK_le_of_bound hfm (enorm_dil_le_sup K hN)
  have hgm : Measurable fun a => ‖convK (dil N K) f a‖ₑ :=
    (continuous_convK_dil K hN hf).measurable.eNorm
  calc ∫⁻ a, ‖convK (dil N K) f a‖ₑ ^ (3 : ℝ) ≤ ∫⁻ a, M ^ 2 * ‖convK (dil N K) f a‖ₑ := by
        refine lintegral_mono fun a => ?_
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, pow_succ]
        gcongr
        exact hp a
    _ = M ^ 2 * ∫⁻ a, ‖convK (dil N K) f a‖ₑ := lintegral_const_mul _ hgm
    _ ≤ _ := by
        gcongr
        refine (lintegral_enorm_convK_le (measurable_dil K N) hfm).trans ?_
        gcongr
        exact (lintegral_mono (enorm_dil_le_rzWd K hN)).trans_eq (lintegral_rzWd K hN)

/-! ## 3. Per-piece `L³` norms and the dyadic sum -/

/-- High-scale constant `Q₁ = (‖W‖₁² 2⁷ B slobD σ f)^{1/3}`. -/
def rzQ1 (K : 𝓢(R3, ℂ)) (σ : ℝ) (f : R3 → ℂ) : ℝ≥0∞ :=
  (rzM K ^ 2 * (ENNReal.ofReal (2 ^ 7 * rzB K) * slobD σ f)) ^ (1 / 3 : ℝ)

/-- Low-scale constant `Q₂ = ((2⁷ B)² ‖W‖₁)^{1/3} ‖f‖₁`. -/
def rzQ2 (K : 𝓢(R3, ℂ)) (f : R3 → ℂ) : ℝ≥0∞ :=
  (ENNReal.ofReal (2 ^ 7 * rzB K) ^ 2 * rzM K) ^ (1 / 3 : ℝ) * ∫⁻ a, ‖f a‖ₑ

theorem cube_rpow_third (x : ℝ≥0∞) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

theorem rpow_third_le_of_le_cube {x y : ℝ≥0∞} (h : x ≤ y ^ 3) : x ^ (1 / 3 : ℝ) ≤ y := by
  calc x ^ (1 / 3 : ℝ) ≤ (y ^ 3) ^ (1 / 3 : ℝ) := ENNReal.rpow_le_rpow h (by norm_num)
    _ = y := by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

theorem eLpNorm_three_eq {g : R3 → ℂ} (hg : AEStronglyMeasurable g volume) :
    eLpNorm g 3 volume = (∫⁻ a, ‖g a‖ₑ ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg]; norm_num

theorem eLpNorm_convK_dil_high (K : 𝓢(R3, ℂ)) (hK0 : ∫ z, K z = 0) {N σ : ℝ} (hN : 0 < N)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {f : R3 → ℂ} (hf : Integrable f) (hfm : Measurable f) :
    eLpNorm (convK (dil N K) f) 3 volume ≤ ENNReal.ofReal (N ^ (-σ)) * rzQ1 K σ f := by
  have hB := rzB_nonneg K
  rw [eLpNorm_three_eq (continuous_convK_dil K hN hf).aestronglyMeasurable]
  refine rpow_third_le_of_le_cube ((lintegral_convK_dil_high K hK0 hN hσ0 hσ1 hf hfm).trans_eq ?_)
  rw [mul_pow, rzQ1, cube_rpow_third, ← ENNReal.ofReal_pow (by positivity),
    ← Real.rpow_natCast (N ^ (-σ)) 3, ← Real.rpow_mul hN.le, ENNReal.rpow_two,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ 7 * rzB K),
    show -σ * ((3 : ℕ) : ℝ) = -(3 * σ) by push_cast; ring]
  ring

theorem eLpNorm_convK_dil_low (K : 𝓢(R3, ℂ)) {N : ℝ} (hN : 0 < N) {f : R3 → ℂ}
    (hf : Integrable f) (hfm : Measurable f) :
    eLpNorm (convK (dil N K) f) 3 volume ≤ ENNReal.ofReal (N ^ 2) * rzQ2 K f := by
  have hB := rzB_nonneg K
  rw [eLpNorm_three_eq (continuous_convK_dil K hN hf).aestronglyMeasurable]
  refine rpow_third_le_of_le_cube ((lintegral_convK_dil_low K hN hf hfm).trans_eq ?_)
  simp only [rzQ2, mul_pow, cube_rpow_third]
  rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ N ^ 3), mul_pow,
    ← ENNReal.ofReal_pow (by positivity) 3,
    ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ N ^ 3) 2,
    show (N ^ 2) ^ 3 = (N ^ 3) ^ 2 by ring]
  ring

theorem eLpNorm_convK_dil_le (K : 𝓢(R3, ℂ)) (hK0 : ∫ z, K z = 0) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) (k : ℤ) {f : R3 → ℂ} (hf : Integrable f) (hfm : Measurable f) :
    eLpNorm (convK (dil ((2 : ℝ) ^ k) K) f) 3 volume ≤
      ENNReal.ofReal (rzMin 2 σ ((2 : ℝ) ^ k * 1)) * (rzQ1 K σ f + rzQ2 K f) := by
  have hN : (0 : ℝ) < 2 ^ k := zpow_pos (by norm_num) k
  rw [mul_one, rzMin, Real.rpow_two]
  rcases le_total (((2 : ℝ) ^ k) ^ 2) (((2 : ℝ) ^ k) ^ (-σ)) with h | h
  · rw [min_eq_left h]
    exact (eLpNorm_convK_dil_low K hN hf hfm).trans (by gcongr; exact le_add_self)
  · rw [min_eq_right h]
    exact (eLpNorm_convK_dil_high K hK0 hN hσ0 hσ1 hf hfm).trans (by gcongr; exact le_self_add)

/-- **`L³` part of G0b**: `‖T_S f‖₃ ≤ C (Q₁ + Q₂)`, uniformly in the finite `S ⊆ ℤ`. -/
theorem eLpNorm_rzT_le (K : 𝓢(R3, ℂ)) (hK0 : ∫ z, K z = 0) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) (S : Finset ℤ) {f : R3 → ℂ} (hf : Integrable f) (hfm : Measurable f) :
    eLpNorm (rzT K S f) 3 volume ≤ rzMinC 2 σ * (rzQ1 K σ f + rzQ2 K f) := by
  have he : rzT K S f = ∑ k ∈ S, convK (dil ((2 : ℝ) ^ k) K) f := by
    funext a; simp [rzT, Finset.sum_apply]
  rw [he]
  refine (eLpNorm_sum_le (by norm_num)).trans ?_
  calc ∑ k ∈ S, eLpNorm (convK (dil ((2 : ℝ) ^ k) K) f) 3 volume
      ≤ ∑ k ∈ S, ENNReal.ofReal (rzMin 2 σ ((2 : ℝ) ^ k * 1)) * (rzQ1 K σ f + rzQ2 K f) :=
        Finset.sum_le_sum fun k _ => eLpNorm_convK_dil_le K hK0 hσ0 hσ1 k hf hfm
    _ = (∑ k ∈ S, ENNReal.ofReal (rzMin 2 σ ((2 : ℝ) ^ k * 1))) * (rzQ1 K σ f + rzQ2 K f) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ _ := by gcongr; exact sum_rzMin_le (by norm_num) hσ0 one_pos S

/-! ## 4. The full `slobNorm` bound (compact support) -/

theorem lintegral_enorm_le_of_support {f : R3 → ℂ} (hfm : AEStronglyMeasurable f volume) {R : ℝ}
    (hsupp : ∀ x, R < ‖x‖ → f x = 0) :
    ∫⁻ a, ‖f a‖ₑ ≤ eLpNorm f 3 volume * volume (Metric.closedBall (0 : R3) R) ^ (2 / 3 : ℝ) := by
  set B := Metric.closedBall (0 : R3) R
  have hs : Function.support (fun a => ‖f a‖ₑ) ⊆ B := by
    intro x hx
    by_contra h
    apply hx
    simp only [B, Metric.mem_closedBall, dist_zero_right, not_le] at h
    simp [hsupp x h]
  rw [← setLIntegral_eq_of_support_subset hs, ← eLpNorm_one_eq_lintegral_eNorm]
  calc eLpNorm f 1 (volume.restrict B) ≤ eLpNorm f 3 (volume.restrict B) *
        (volume.restrict B) univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (3 : ℝ≥0∞).toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num)
          (hfm.mono_measure Measure.restrict_le_self)
    _ ≤ _ := by
        rw [Measure.restrict_apply_univ]
        norm_num
        refine mul_le_mul_of_nonneg_right ?_ bot_le
        exact eLpNorm_mono_measure f Measure.restrict_le_self
  exact hfm.mono_measure Measure.restrict_le_self

/-- The constant of `slobNorm_rzT_le`. -/
def rzLC (K : 𝓢(R3, ℂ)) (σ R : ℝ) : ℝ≥0∞ :=
  rzMinC 2 σ * ((rzM K ^ 2 * ENNReal.ofReal (2 ^ 7 * rzB K)) ^ (1 / 3 : ℝ) +
    (ENNReal.ofReal (2 ^ 7 * rzB K) ^ 2 * rzM K) ^ (1 / 3 : ℝ) *
      volume (Metric.closedBall (0 : R3) R) ^ (2 / 3 : ℝ)) + rzC K σ ^ (1 / 3 : ℝ)

theorem rzLC_ne_top (K : 𝓢(R3, ℂ)) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (R : ℝ) :
    rzLC K σ R ≠ ⊤ := by
  have h1 := rzMinC_ne_top (α := 2) (β := σ) (by norm_num) hσ0
  have h2 := rzM_ne_top K
  have h3 : volume (Metric.closedBall (0 : R3) R) ≠ ⊤ := measure_closedBall_lt_top.ne
  have h4 := rzC_ne_top K hσ0 hσ1
  have r : ∀ x : ℝ≥0∞, x ≠ ⊤ → ∀ p : ℝ, 0 ≤ p → x ^ p ≠ ⊤ := fun x hx p hp =>
    ENNReal.rpow_ne_top_of_nonneg hp hx
  unfold rzLC
  refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top h1 (ENNReal.add_ne_top.2 ⟨r _
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top h2) ENNReal.ofReal_ne_top) _ (by norm_num),
    ENNReal.mul_ne_top (r _ (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) h2) _
      (by norm_num)) (r _ h3 _ (by norm_num))⟩), r _ h4 _ (by norm_num)⟩

/-- **MS8a-G0b(1).** For a Schwartz kernel `K` with `∫ K = 0`, `0 < σ < 1`, and `f ∈ L¹`
vanishing off `closedBall 0 R`: `slobNorm σ (∑_{k∈S} dil (2^k) K ∗ f) ≤ rzLC K σ R · slobNorm σ f`,
uniformly in the finite set `S ⊆ ℤ`, with `rzLC K σ R < ∞`. -/
theorem slobNorm_rzT_le (K : 𝓢(R3, ℂ)) (hK0 : ∫ z, K z = 0) {σ : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ < 1) (S : Finset ℤ) {f : R3 → ℂ} (hf : Integrable f) (hfm : Measurable f) {R : ℝ}
    (hsupp : ∀ x, R < ‖x‖ → f x = 0) :
    slobNorm σ (rzT K S f) ≤ rzLC K σ R * slobNorm σ f := by
  set b := ENNReal.ofReal (2 ^ 7 * rzB K)
  set V := volume (Metric.closedBall (0 : R3) R)
  have hD : slobD σ f ^ (1 / 3 : ℝ) ≤ slobNorm σ f := by rw [slobNorm_eq]; exact le_add_self
  have hL : eLpNorm f 3 volume ≤ slobNorm σ f := by rw [slobNorm_eq]; exact le_self_add
  have hQ1 : rzQ1 K σ f ≤ (rzM K ^ 2 * b) ^ (1 / 3 : ℝ) * slobNorm σ f := by
    rw [rzQ1, ← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    gcongr
  have hf1 : ∫⁻ a, ‖f a‖ₑ ≤ V ^ (2 / 3 : ℝ) * slobNorm σ f :=
    (lintegral_enorm_le_of_support hfm.aestronglyMeasurable hsupp).trans
      (by rw [mul_comm]; gcongr)
  have hQ2 : rzQ2 K f ≤ (b ^ 2 * rzM K) ^ (1 / 3 : ℝ) * V ^ (2 / 3 : ℝ) * slobNorm σ f := by
    rw [rzQ2, mul_assoc]
    gcongr
  have hT := eLpNorm_rzT_le K hK0 hσ0.le hσ1.le S hf hfm
  have hS := slobD_rzT_le K hK0 hσ0 hσ1 S hf hfm
  rw [slobNorm_eq σ (rzT K S f)]
  calc eLpNorm (rzT K S f) 3 volume + slobD σ (rzT K S f) ^ (1 / 3 : ℝ)
      ≤ rzMinC 2 σ * ((rzM K ^ 2 * b) ^ (1 / 3 : ℝ) * slobNorm σ f +
          (b ^ 2 * rzM K) ^ (1 / 3 : ℝ) * V ^ (2 / 3 : ℝ) * slobNorm σ f) +
          rzC K σ ^ (1 / 3 : ℝ) * slobNorm σ f := by
        gcongr ?_ + ?_
        · exact hT.trans (by gcongr)
        · calc slobD σ (rzT K S f) ^ (1 / 3 : ℝ) ≤ (rzC K σ * slobD σ f) ^ (1 / 3 : ℝ) :=
                ENNReal.rpow_le_rpow hS (by norm_num)
            _ = rzC K σ ^ (1 / 3 : ℝ) * slobD σ f ^ (1 / 3 : ℝ) :=
                ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
            _ ≤ _ := by gcongr
    _ = rzLC K σ R * slobNorm σ f := by rw [rzLC]; ring

theorem exists_slobNorm_rzT_le (K : 𝓢(R3, ℂ)) (hK0 : ∫ z, K z = 0) {σ : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ < 1) (R : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (S : Finset ℤ) (f : R3 → ℂ), Integrable f → Measurable f →
      (∀ x, R < ‖x‖ → f x = 0) → slobNorm σ (rzT K S f) ≤ C * slobNorm σ f :=
  ⟨rzLC K σ R, rzLC_ne_top K hσ0 hσ1 R, fun S _ hf hfm hs =>
    slobNorm_rzT_le K hK0 hσ0 hσ1 S hf hfm hs⟩

end MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
