/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieceIII3D

/-!
# Unbounded magnetic stability: piece `HH` of Haberman's Lemma aq, on every frame

Haberman, arXiv 1512.01580, Lemma aq: the high-frequency remainder
`HH = ⟨q, b v̄_l⟩ − ⟨q_{≤N}, b_{≤N} v̄_l⟩` with `N = 2^K ≥ τ` (`v_l` the low-modulation part of `v`).
Split `HH = ⟨q, (b − b_{≤N}) v̄_l⟩ + ⟨q − q_{≤N}, b_{≤N} v̄_l⟩`. The frequencies of `v_l` are at
most `τ/2`, so a product with `v̄_l` and a factor of frequency `≤ N/2` cannot see frequencies
`> N`: those pairings vanish (Fourier support). What is left is bounded by Hölder with
`‖g − g_{≤c}‖₃ ≲ c^{-t}`, `‖b − b_{≤c}‖₂ ≲ c⁻¹ ‖∇b‖₂`, `‖v_l‖₆ ≲ X^{1/2}`, `‖∇v_l‖₆ ≲ τ X^{1/2}`.
Rate `τ^{-t}`.
-/

@[expose] public noncomputable section

open MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate ContDiff

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieceHH3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ1A3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieceI3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieceIII3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D (slobNorm)
open Real Filter Topology LineDeriv

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ### `L²` bounds by Plancherel on the function itself -/

theorem fourier_sub_of_integrable {f g : R3 → ℂ} (hf : Integrable f) (hg : Integrable g) :
    𝓕 (f - g) = 𝓕 f - 𝓕 g := by
  have hn : 𝓕 (-g) = -𝓕 g := by
    funext x; simp [Real.fourier_eq, integral_neg]
  rw [sub_eq_add_neg, show 𝓕 (f + -g) = 𝓕 f + 𝓕 (-g) from
    VectorFourier.fourierIntegral_add Real.continuous_fourierChar (by exact continuous_inner) hf
      hg.neg, hn, ← sub_eq_add_neg]

theorem fourier_sub_lpLow {c : ℝ} (hc : 0 < c) {f : R3 → ℂ} (hf : Integrable f) (ξ : R3) :
    𝓕 (f - lpLow c f) ξ = (1 - bumpF (c⁻¹ • ξ)) * 𝓕 f ξ := by
  rw [fourier_sub_of_integrable hf (integrable_lpLow hc hf), Pi.sub_apply, fourier_lpLow hc hf]
  ring

theorem memLp_two_of_bdd {f : R3 → ℂ} (hf : Integrable f) {M : ℝ≥0∞} (hM : ∀ x, ‖f x‖ₑ ≤ M)
    (hM' : M ≠ ⊤) : MemLp f 2 volume := by
  have h := eLpNorm_le_interp (p := 1) (r := 2) (by norm_num) (by norm_num)
    hf.aestronglyMeasurable hM
  rw [show ENNReal.ofReal 2 = 2 by norm_num, ENNReal.ofReal_one] at h
  refine h.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (memLp_one_iff_integrable.2 hf).eLpNorm_lt_top.ne) (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hM'))

/-- An `L²` bound from a pointwise bound of Fourier transforms. -/
theorem eLpNorm_two_le_of_fourier {f h : R3 → ℂ} (hf : Integrable f) (hf2 : MemLp f 2 volume)
    (hh : Integrable h) (hh2 : MemLp h 2 volume) {c : ℝ} (hpt : ∀ ξ, ‖𝓕 h ξ‖ ≤ c * ‖𝓕 f ξ‖) :
    eLpNorm h 2 volume ≤ ENNReal.ofReal c * eLpNorm f 2 volume := by
  rw [← eLpNorm_fourier_two_eq hh hh2, ← eLpNorm_fourier_two_eq hf hf2]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) hh).aestronglyMeasurable
    (Filter.Eventually.of_forall hpt) 2

theorem memLp_two_lpLow {c : ℝ} (hc : 0 < c) {f : R3 → ℂ} (hf : Integrable f)
    (hft : eLpNorm f ⊤ volume ≠ ⊤) : MemLp (lpLow c f) 2 volume :=
  memLp_two_of_bdd (integrable_lpLow hc hf) (enorm_lpLow_le hc hf)
    (ENNReal.mul_ne_top kLow_ne_top hft)

theorem norm_one_sub_bumpF_le (ξ : R3) : ‖1 - bumpF ξ‖ ≤ 1 := by
  rw [bumpF, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_le]
  constructor <;> linarith [lpBumpR.nonneg (x := ξ), lpBumpR.le_one (x := ξ)]

/-- `‖f_{≤c}‖₂ ≤ ‖f‖₂`. -/
theorem eLpNorm_lpLow_two_le {c : ℝ} (hc : 0 < c) {f : R3 → ℂ} (hf : Integrable f)
    (hf2 : MemLp f 2 volume) (hft : eLpNorm f ⊤ volume ≠ ⊤) :
    eLpNorm (lpLow c f) 2 volume ≤ eLpNorm f 2 volume := by
  have h := eLpNorm_two_le_of_fourier (c := 1) hf hf2 (integrable_lpLow hc hf)
    (memLp_two_lpLow hc hf hft) fun ξ => by
      rw [fourier_lpLow hc hf, norm_mul, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_bumpF_le _)
  rwa [ENNReal.ofReal_one, one_mul] at h

/-- `‖f − f_{≤c}‖₂ ≤ ‖f‖₂`. -/
theorem eLpNorm_sub_lpLow_two_le {c : ℝ} (hc : 0 < c) {f : R3 → ℂ} (hf : Integrable f)
    (hf2 : MemLp f 2 volume) (hft : eLpNorm f ⊤ volume ≠ ⊤) :
    eLpNorm (f - lpLow c f) 2 volume ≤ eLpNorm f 2 volume := by
  have h := eLpNorm_two_le_of_fourier (c := 1) hf hf2 (hf.sub (integrable_lpLow hc hf))
    (hf2.sub (memLp_two_lpLow hc hf hft)) fun ξ => by
      rw [fourier_sub_lpLow hc hf, norm_mul, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_one_sub_bumpF_le _)
  rwa [ENNReal.ofReal_one, one_mul] at h

theorem norm_le_sum_abs (ξ : R3) : ‖ξ‖ ≤ ∑ i, |ξ i| := by
  have h2 := norm_sq_eq_sum ξ
  rw [Fin.sum_univ_three] at h2 ⊢
  have a0 := abs_nonneg (ξ 0); have a1 := abs_nonneg (ξ 1); have a2 := abs_nonneg (ξ 2)
  have hs : ‖ξ‖ ^ 2 ≤ (|ξ 0| + |ξ 1| + |ξ 2|) ^ 2 := by
    rw [h2]; nlinarith [sq_abs (ξ 0), sq_abs (ξ 1), sq_abs (ξ 2), mul_nonneg a0 a1,
      mul_nonneg a1 a2, mul_nonneg a0 a2]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hs

/-- `‖b − b_{≤c}‖₂ ≤ c⁻¹ ‖∇b‖₂` (Plancherel). -/
theorem eLpNorm_sub_lpLow_two_le_deriv {c : ℝ} (hc : 0 < c) {b : R3 → ℂ} (hb : Integrable b)
    (hbd : Differentiable ℝ b) (hb' : Integrable (fderiv ℝ b))
    (hb2 : MemLp (fderiv ℝ b) 2 volume) {B : ℝ} (hB : ∀ x, ‖b x‖ ≤ B)
    {db : Fin 3 → R3 → ℂ} (hdb : ∀ i, db i = fun x => fderiv ℝ b x (habE i)) :
    eLpNorm (b - lpLow c b) 2 volume ≤ ENNReal.ofReal c⁻¹ * eLpNorm (fderiv ℝ b) 2 volume := by
  set h := b - lpLow c b
  set D := eLpNorm (fderiv ℝ b) 2 volume
  have hbE : ∀ x, ‖b x‖ₑ ≤ ENNReal.ofReal B := fun x => by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hB x)
  have hbt : eLpNorm b ⊤ volume ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := B)) ?_
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall hB)
    exact hb.aestronglyMeasurable
  have hb2' : MemLp b 2 volume := memLp_two_of_bdd hb hbE ENNReal.ofReal_ne_top
  have hh : Integrable h := hb.sub (integrable_lpLow hc hb)
  have hh2 : MemLp h 2 volume := hb2'.sub (memLp_two_lpLow hc hb hbt)
  have hpt : ∀ i x, ‖db i x‖ ≤ ‖fderiv ℝ b x‖ := fun i x => by
    rw [hdb i]
    exact ((fderiv ℝ b x).le_opNorm _).trans (by rw [norm_habE, mul_one])
  have hdb2 : ∀ i, MemLp (db i) 2 volume := fun i =>
    hb2.of_le (integrable_db hb' hdb i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => hpt i x)
  have hdbD : ∀ i, eLpNorm (𝓕 (db i)) 2 volume ≤ D := fun i => by
    rw [eLpNorm_fourier_two_eq (integrable_db hb' hdb i) (hdb2 i)]
    exact eLpNorm_mono (integrable_db hb' hdb i).aestronglyMeasurable fun x => hpt i x
  have hHm : ∀ i, AEStronglyMeasurable (𝓕 (db i)) volume := fun i =>
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) (integrable_db hb' hdb i)).aestronglyMeasurable
  have hH : ∀ i ξ, ‖𝓕 (db i) ξ‖ = 2 * π * |ξ i| * ‖𝓕 b ξ‖ := by
    intro i ξ
    rw [fourier_db hb hbd hb' hdb i ξ, dMul, inner_habE]
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg pi_pos.le, Real.norm_eq_abs]
  have hptF : ∀ ξ, ‖𝓕 h ξ‖ ≤ (2 * π * c)⁻¹ * ‖∑ i, (‖𝓕 (db i) ξ‖ : ℂ)‖ := by
    intro ξ
    have hsum : ‖∑ i, (‖𝓕 (db i) ξ‖ : ℂ)‖ = 2 * π * (∑ i, |ξ i|) * ‖𝓕 b ξ‖ := by
      rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg
        (Finset.sum_nonneg fun i _ => norm_nonneg _)]
      simp only [hH, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hsum, fourier_sub_lpLow hc hb, norm_mul]
    by_cases hξ : ‖ξ‖ ≤ c
    · rw [bumpF_eq_one (by
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hc).le, inv_mul_le_iff₀ hc, mul_one]
        exact hξ), sub_self, norm_zero, zero_mul]
      have := pi_pos
      positivity
    · push Not at hξ
      have hs := norm_le_sum_abs ξ
      calc ‖1 - bumpF (c⁻¹ • ξ)‖ * ‖𝓕 b ξ‖ ≤ 1 * ‖𝓕 b ξ‖ :=
            mul_le_mul_of_nonneg_right (norm_one_sub_bumpF_le _) (norm_nonneg _)
        _ ≤ (‖ξ‖ / c) * ‖𝓕 b ξ‖ := by
            gcongr; rw [le_div_iff₀ hc, one_mul]; exact hξ.le
        _ ≤ ((∑ i, |ξ i|) / c) * ‖𝓕 b ξ‖ := by gcongr
        _ = _ := by field_simp
  have hF : eLpNorm (𝓕 h) 2 volume ≤ ENNReal.ofReal (2 * π * c)⁻¹ *
      eLpNorm (fun ξ => ∑ i, (‖𝓕 (db i) ξ‖ : ℂ)) 2 volume :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (by exact continuous_inner) hh).aestronglyMeasurable
      (Filter.Eventually.of_forall hptF) 2
  have hS : eLpNorm (fun ξ => ∑ i, (‖𝓕 (db i) ξ‖ : ℂ)) 2 volume ≤ ∑ _i : Fin 3, D := by
    have e : (fun ξ => ∑ i, (‖𝓕 (db i) ξ‖ : ℂ)) = ∑ i, fun ξ => (‖𝓕 (db i) ξ‖ : ℂ) := by
      funext ξ; simp
    rw [e]
    refine (eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun i _ => ?_)
    refine le_trans (le_of_eq ?_) (hdbD i)
    refine eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (hHm i).norm) (hHm i) (Filter.Eventually.of_forall fun ξ => ?_)
    simp
  rw [← eLpNorm_fourier_two_eq hh hh2]
  refine hF.trans ?_
  calc ENNReal.ofReal (2 * π * c)⁻¹ * eLpNorm (fun ξ => ∑ i, (‖𝓕 (db i) ξ‖ : ℂ)) 2 volume
      ≤ ENNReal.ofReal (2 * π * c)⁻¹ * (3 * D) := by
        gcongr; refine hS.trans (le_of_eq ?_); simp [Finset.sum_const]
    _ = ENNReal.ofReal ((2 * π * c)⁻¹ * 3) * D := by
        rw [ENNReal.ofReal_mul (by positivity), show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num]
        ring
    _ ≤ ENNReal.ofReal c⁻¹ * D := by
        gcongr
        have hπ : 3 < π := pi_gt_three
        rw [mul_inv, mul_comm, ← mul_assoc]
        refine mul_le_of_le_one_left (by positivity) ?_
        rw [mul_inv, ← mul_assoc]
        have : 3 * (2 : ℝ)⁻¹ * π⁻¹ ≤ 1 := by
          rw [mul_inv_le_iff₀ pi_pos]; linarith
        exact this

/-! ### Fourier-support vanishing against the low-modulation part of `v` -/

/-- If `a` lives in `‖p‖ ≤ R` and `𝓕h` vanishes on `‖ξ‖ ≤ R + τ/2`, then
`∫ h · 𝓕⁻a · conj(v_l) = 0` (the frequencies of `v_l` are at most `τ/2`). -/
theorem tri_eq_zero_of_support {τ R : ℝ} (hτ : 0 < τ) (F : HabFrame) {h a : R3 → ℂ}
    (hh : Integrable h) (ha : Integrable a) (ha0 : ∀ p, R < ‖p‖ → a p = 0)
    (hh0 : ∀ ξ, ‖ξ‖ ≤ R + τ / 2 → 𝓕 h ξ = 0) (v : 𝓢(R3, ℂ)) :
    tri h (𝓕⁻ a) (vCut (habLow τ F) v) = 0 := by
  have hS := measurableSet_habLow τ F
  have hw := ((𝓕 v : 𝓢(R3, ℂ)).integrable (μ := volume)).indicator hS
  rw [tri, vCut, integral_mul_fourierInv_conj hh ha hw]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun p => ?_)
  by_cases h1 : R < ‖p.1‖
  · simp [ha0 _ h1]
  · by_cases h2 : p.2 ∈ habLow τ F
    · have hd : ‖p.2 - p.1‖ ≤ R + τ / 2 := by
        have := norm_sub_le p.2 p.1
        linarith [norm_le_of_mem_habLow hτ F h2]
      simp [hh0 _ hd]
    · simp [Set.indicator_of_notMem h2]

theorem fourier_sub_lpLow_eq_zero {N : ℝ} (hN : 0 < N) {f : R3 → ℂ} (hf : Integrable f) {ξ : R3}
    (hξ : ‖ξ‖ ≤ N) : 𝓕 (f - lpLow N f) ξ = 0 := by
  rw [fourier_sub_lpLow hN hf, bumpF_eq_one, sub_self, zero_mul]
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hN).le, inv_mul_le_iff₀ hN, mul_one]; exact hξ

/-- **Vanishing**: for `N ≥ τ`, `∫ (f − f_{≤N}) u_{≤N/4} conj(v_l) = 0`. -/
theorem tri_sub_lpLow_eq_zero {τ N : ℝ} (hτ : 0 < τ) (hN : τ ≤ N) (F : HabFrame) {f u : R3 → ℂ}
    (hf : Integrable f) (hu : Integrable u) (v : 𝓢(R3, ℂ)) :
    tri (f - lpLow N f) (lpLow (N / 4) u) (vCut (habLow τ F) v) = 0 := by
  have hN0 : 0 < N := hτ.trans_le hN
  have h4 : 0 < N / 4 := by positivity
  refine tri_eq_zero_of_support (R := N / 2) hτ F (hf.sub (integrable_lpLow hN0 hf))
    (integrable_piece h4 lpBump hu) (fun p hp => ?_) (fun ξ hξ => ?_) v
  · simp only [lpBump_apply]
    rw [bumpF_eq_zero, zero_mul]
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 h4).le, le_inv_mul_iff₀ h4]; linarith
  · exact fourier_sub_lpLow_eq_zero hN0 hf (by linarith)

theorem tri_comm (f β w : R3 → ℂ) : tri f β w = tri β f w := by
  simp only [tri]; congr 1; funext x; ring

/-- **Vanishing**, the other order: `∫ u_{≤N/4} (f − f_{≤N}) conj(v_l) = 0`. -/
theorem tri_lpLow_sub_eq_zero {τ N : ℝ} (hτ : 0 < τ) (hN : τ ≤ N) (F : HabFrame) {f u : R3 → ℂ}
    (hf : Integrable f) (hu : Integrable u) (v : 𝓢(R3, ℂ)) :
    tri (lpLow (N / 4) u) (f - lpLow N f) (vCut (habLow τ F) v) = 0 := by
  rw [tri_comm]; exact tri_sub_lpLow_eq_zero hτ hN F hf hu v

/-! ### The factors of `HH` -/

/-- The constant of the high tail `‖f − f_{≤c}‖₃ ≤ kH c^{-t} D_t(f)^{1/3}`. -/
def kH (t : ℝ) : ℝ≥0∞ := kerW t (𝓕⁻ (lpBump : R3 → ℂ)) ^ (2 / 3 : ℝ)

theorem kH_ne_top {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : kH t ≠ ⊤ := by
  unfold kH
  exact kerW_schwartz_ne_top ht0 ht1 _

theorem eLpNorm_high_le {t c : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hc : 0 < c) {f : R3 → ℂ}
    (hf : Integrable f) :
    eLpNorm (f - lpLow c f) 3 volume ≤ kH t * ENNReal.ofReal (c ^ (-t)) * slobNorm t f :=
  (eLpNorm_sub_lpLow_le (by linarith) ht1 hc hf).trans
    (mul_le_mul' le_rfl (slobD_rpow_le_slobNorm t f))

theorem eLpNorm_self_le_slobNorm (t : ℝ) (f : R3 → ℂ) : eLpNorm f 3 volume ≤ slobNorm t f :=
  le_self_add

theorem eLpNorm_vLow_six_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (v : 𝓢(R3, ℂ)) :
    eLpNorm (vCut (habLow τ F) v) 6 volume ≤ habLowConst * habX τ F (1 / 2) v ^ (1 / 2 : ℝ) :=
  eLpNorm_habLowPart_six_le hτ F v

theorem eLpNorm_vLowD_six_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (v : 𝓢(R3, ℂ)) (i : Fin 3) :
    eLpNorm (vCutD (habLow τ F) v i) 6 volume ≤
      ENNReal.ofReal (τ / 2) * habKB * habLowConst * habX τ F (1 / 2) v ^ (1 / 2 : ℝ) := by
  refine (eLpNorm_habLowPart_deriv_six_le hτ F v (habE i)).trans ?_
  rw [mul_assoc (ENNReal.ofReal (τ / 2) * habKB)]
  exact mul_le_mul' (mul_le_mul' le_rfl (eLpNorm_habBernKer_le_habKB i))
    (eLpNorm_habLowPart_six_le hτ F v)

/-- `tri f β w − tri f' β' w = tri f (β − β') w + tri (f − f') β' w`. -/
theorem tri_sub_tri {f f' β β' w : R3 → ℂ} (hf : Integrable f) (hf' : Integrable f')
    (hβ : MemLp β ⊤ volume) (hβ' : MemLp β' ⊤ volume) (hw : MemLp w ⊤ volume) :
    tri f β w - tri f' β' w = tri f (β - β') w + tri (f - f') β' w := by
  unfold tri
  rw [← integral_sub (integrable_tri hf hβ hw) (integrable_tri hf' hβ' hw),
    ← integral_add (integrable_tri hf (hβ.sub hβ') hw) (integrable_tri (hf.sub hf') hβ' hw)]
  congr 1; funext x; simp only [Pi.sub_apply]; ring

/-- `tri f β w = tri (f − f_{≤c}) β w + tri f_{≤c} β w`. -/
theorem tri_split_left {c : ℝ} (hc : 0 < c) {f β w : R3 → ℂ} (hf : Integrable f)
    (hβ : MemLp β ⊤ volume) (hw : MemLp w ⊤ volume) :
    tri f β w = tri (f - lpLow c f) β w + tri (lpLow c f) β w := by
  unfold tri
  rw [← integral_add (integrable_tri (hf.sub (integrable_lpLow hc hf)) hβ hw)
    (integrable_tri (integrable_lpLow hc hf) hβ hw)]
  congr 1; funext x; simp only [Pi.sub_apply]; ring

/-- `tri f β_{≤N} w = tri f β_{≤c} w + tri f β_{[c,N]} w`. -/
theorem tri_split_mid {c N : ℝ} (hc : 0 < c) (hN : 0 < N) {f b w : R3 → ℂ} (hf : Integrable f)
    (hb : Integrable b) (hw : MemLp w ⊤ volume) :
    tri f (lpLow N b) w = tri f (lpLow c b) w + tri f (bBand c N b) w := by
  rw [← tri_add_mid hf (memLp_top_lpLow hc hb) (memLp_top_bBand hc hN hb) hw]
  congr 1; funext x; simp [bBand]

theorem real_rpow_div_four_le {N t : ℝ} (hN : 0 < N) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ENNReal.ofReal ((N / 4) ^ (-t)) ≤ 4 * ENNReal.ofReal (N ^ (-t)) := by
  rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.div_rpow hN.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
    div_eq_mul_inv, inv_inv, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc (4 : ℝ) ^ t ≤ 4 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ht1
    _ = 4 := Real.rpow_one 4

theorem real_inv_le_rpow {N t : ℝ} (hN : 1 ≤ N) (ht1 : t ≤ 1) :
    ENNReal.ofReal N⁻¹ ≤ ENNReal.ofReal (N ^ (-t)) := by
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)

/-! ### The three kinds of terms of `HH` -/

theorem aqHH_eq (τ : ℝ) (F : HabFrame) (K : ℕ) (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ)
    (b : R3 → ℂ) (db : Fin 3 → R3 → ℂ) (v : 𝓢(R3, ℂ)) :
    aqHH τ F K g0 g b db v =
      (tri g0 b (vCut (habLow τ F) v) -
        tri (lpLow ((2 : ℝ) ^ K) g0) (lpLow ((2 : ℝ) ^ K) b) (vCut (habLow τ F) v)) -
      ∑ i, ((tri (g i) (db i) (vCut (habLow τ F) v) -
          tri (lpLow ((2 : ℝ) ^ K) (g i)) (lpLow ((2 : ℝ) ^ K) (db i)) (vCut (habLow τ F) v)) +
        (tri (g i) b (vCutD (habLow τ F) v i) -
          tri (lpLow ((2 : ℝ) ^ K) (g i)) (lpLow ((2 : ℝ) ^ K) b) (vCutD (habLow τ F) v i))) := by
  simp only [aqHH, aqP]
  have e : ∀ i, (tri (g i) (db i) (vCut (habLow τ F) v) -
          tri (lpLow ((2 : ℝ) ^ K) (g i)) (lpLow ((2 : ℝ) ^ K) (db i)) (vCut (habLow τ F) v)) +
        (tri (g i) b (vCutD (habLow τ F) v i) -
          tri (lpLow ((2 : ℝ) ^ K) (g i)) (lpLow ((2 : ℝ) ^ K) b) (vCutD (habLow τ F) v i)) =
      (tri (g i) (db i) (vCut (habLow τ F) v) + tri (g i) b (vCutD (habLow τ F) v i)) -
        (tri (lpLow ((2 : ℝ) ^ K) (g i)) (lpLow ((2 : ℝ) ^ K) (db i)) (vCut (habLow τ F) v) +
          tri (lpLow ((2 : ℝ) ^ K) (g i)) (lpLow ((2 : ℝ) ^ K) b) (vCutD (habLow τ F) v i)) :=
    fun i => by ring
  simp only [e, Finset.sum_sub_distrib]
  ring

theorem memLp_top_of_bdd {f : R3 → ℂ} (hf : Integrable f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) :
    MemLp f ⊤ volume :=
  memLp_top_of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall hB)

theorem eLpNorm_top_ne_top_of_bdd {f : R3 → ℂ} (hf : Integrable f) {B : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) : eLpNorm f ⊤ volume ≠ ⊤ :=
  (memLp_top_of_bdd hf hB).eLpNorm_lt_top.ne

theorem ampNorm_ge_top (τ : ℝ) (b : R3 → ℂ) : eLpNorm b ⊤ volume ≤ ampNorm τ b :=
  le_self_add.trans (le_self_add.trans le_self_add)

theorem ampNorm_ge_two (τ : ℝ) (b : R3 → ℂ) : eLpNorm (fderiv ℝ b) 2 volume ≤ ampNorm τ b :=
  le_add_self

/-- The zero-order term `∫ g₀ b v̄_l − ∫ g₀_{≤N} b_{≤N} v̄_l`. -/
theorem hh0_le {t τ N ρ : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hτ : 1 ≤ τ) (hN : τ ≤ N)
    (F : HabFrame) (hρ : ρ ≤ 1) {f : R3 → ℂ} (hf : Integrable f) {b : R3 → ℂ}
    (hb : Integrable b) (hbd : Differentiable ℝ b) (hb' : Integrable (fderiv ℝ b))
    (hb2 : MemLp (fderiv ℝ b) 2 volume) {B : ℝ} (hB : ∀ x, ‖b x‖ ≤ B)
    (hsb : Function.support b ⊆ Metric.closedBall 0 ρ) {db : Fin 3 → R3 → ℂ}
    (hdb : ∀ i, db i = fun x => fderiv ℝ b x (habE i)) (v : 𝓢(R3, ℂ)) :
    ‖tri f b (vCut (habLow τ F) v) - tri (lpLow N f) (lpLow N b) (vCut (habLow τ F) v)‖ₑ ≤
      (habLowConst + kH t * c6) * (ENNReal.ofReal (N ^ (-t)) * slobNorm t f * ampNorm τ b *
        habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  have hτ0 : 0 < τ := by linarith
  have hN0 : 0 < N := by linarith
  set w := vCut (habLow τ F) v
  set Q := ENNReal.ofReal (N ^ (-t))
  set S := slobNorm t f
  set A := ampNorm τ b
  set Xh := habX τ F (1 / 2) v ^ (1 / 2 : ℝ)
  have hS := measurableSet_habLow τ F
  have hw : MemLp w ⊤ volume := memLp_top_vCut hS v
  rw [tri_sub_tri hf (integrable_lpLow hN0 hf) (memLp_top_of_bdd hb hB) (memLp_top_lpLow hN0 hb)
    hw]
  have h1 : ‖tri f (b - lpLow N b) w‖ₑ ≤ habLowConst * (Q * S * A * Xh) := by
    refine (tri_le' hf.aestronglyMeasurable (hb.sub (integrable_lpLow hN0 hb)).aestronglyMeasurable
      hw.aestronglyMeasurable).trans ?_
    have e1 : eLpNorm (b - lpLow N b) 2 volume ≤ Q * A :=
      (eLpNorm_sub_lpLow_two_le_deriv hN0 hb hbd hb' hb2 hB hdb).trans
        (mul_le_mul' (real_inv_le_rpow (by linarith) ht1) (ampNorm_ge_two τ b))
    calc eLpNorm f 3 volume * (eLpNorm (b - lpLow N b) 2 volume * eLpNorm w 6 volume)
        ≤ S * (Q * A * (habLowConst * Xh)) :=
          mul_le_mul' (eLpNorm_self_le_slobNorm t f) (mul_le_mul' e1 (eLpNorm_vLow_six_le hτ0 F v))
      _ = _ := by ring
  have h2 : ‖tri (f - lpLow N f) (lpLow N b) w‖ₑ ≤ kH t * c6 * (Q * S * A * Xh) := by
    refine (tri_le (hf.sub (integrable_lpLow hN0 hf)).aestronglyMeasurable
      (integrable_lpLow hN0 hb).aestronglyMeasurable hw.aestronglyMeasurable).trans ?_
    have e2 : eLpNorm w 2 volume ≤ Xh := by
      refine (eLpNorm_vCut_two_le hτ0 F hS v).trans ?_
      refine mul_le_of_le_one_left zero_le ?_
      refine ENNReal.rpow_le_one ?_ (by norm_num)
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ hτ)
    calc eLpNorm (f - lpLow N f) 3 volume * (eLpNorm (lpLow N b) 6 volume * eLpNorm w 2 volume)
        ≤ (kH t * Q * S) * ((c6 * A) * Xh) :=
          mul_le_mul' (eLpNorm_high_le ht0 ht1 hN0 hf)
            (mul_le_mul' ((eLpNorm_lpLow_six_le hN0 hρ hb hsb).trans
              (mul_le_mul' le_rfl (ampNorm_ge_top τ b))) e2)
      _ = _ := by ring
  calc ‖tri f (b - lpLow N b) w + tri (f - lpLow N f) (lpLow N b) w‖ₑ
      ≤ ‖tri f (b - lpLow N b) w‖ₑ + ‖tri (f - lpLow N f) (lpLow N b) w‖ₑ := eNorm_add_le _ _
    _ ≤ habLowConst * (Q * S * A * Xh) + kH t * c6 * (Q * S * A * Xh) := add_le_add h1 h2
    _ = _ := by ring

/-- The derivative-of-`b` term `∫ gᵢ ∂ᵢb v̄_l − ∫ gᵢ_{≤N} (∂ᵢb)_{≤N} v̄_l`. -/
theorem hh1_le {t τ N : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hτ : 1 ≤ τ) (hN : τ ≤ N)
    (F : HabFrame) {f : R3 → ℂ} (hf : Integrable f) {d : R3 → ℂ} (hd : Integrable d)
    (hd2 : MemLp d 2 volume) {B : ℝ} (hB : ∀ x, ‖d x‖ ≤ B) (v : 𝓢(R3, ℂ)) :
    ‖tri f d (vCut (habLow τ F) v) - tri (lpLow N f) (lpLow N d) (vCut (habLow τ F) v)‖ₑ ≤
      5 * kH t * habLowConst * (ENNReal.ofReal (N ^ (-t)) * slobNorm t f * eLpNorm d 2 volume *
        habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  have hτ0 : 0 < τ := by linarith
  have hN0 : 0 < N := by linarith
  have h4 : 0 < N / 4 := by positivity
  set w := vCut (habLow τ F) v
  set Q := ENNReal.ofReal (N ^ (-t))
  set S := slobNorm t f
  set Dd := eLpNorm d 2 volume
  set Xh := habX τ F (1 / 2) v ^ (1 / 2 : ℝ)
  have hS := measurableSet_habLow τ F
  have hw : MemLp w ⊤ volume := memLp_top_vCut hS v
  have hdt := eLpNorm_top_ne_top_of_bdd hd hB
  have hw6 := eLpNorm_vLow_six_le hτ0 F v
  rw [tri_sub_tri hf (integrable_lpLow hN0 hf) (memLp_top_of_bdd hd hB) (memLp_top_lpLow hN0 hd)
    hw, tri_split_left h4 hf ((memLp_top_of_bdd hd hB).sub (memLp_top_lpLow hN0 hd)) hw,
    tri_lpLow_sub_eq_zero hτ0 hN F hd hf v, add_zero]
  have h1 : ‖tri (f - lpLow (N / 4) f) (d - lpLow N d) w‖ₑ ≤
      4 * kH t * habLowConst * (Q * S * Dd * Xh) := by
    refine (tri_le' (hf.sub (integrable_lpLow h4 hf)).aestronglyMeasurable
      (hd.sub (integrable_lpLow hN0 hd)).aestronglyMeasurable hw.aestronglyMeasurable).trans ?_
    calc eLpNorm (f - lpLow (N / 4) f) 3 volume *
          (eLpNorm (d - lpLow N d) 2 volume * eLpNorm w 6 volume)
        ≤ (kH t * (4 * Q) * S) * (Dd * (habLowConst * Xh)) :=
          mul_le_mul' ((eLpNorm_high_le ht0 ht1 h4 hf).trans (mul_le_mul'
            (mul_le_mul' le_rfl (real_rpow_div_four_le hN0 ht0 ht1)) le_rfl))
            (mul_le_mul' (eLpNorm_sub_lpLow_two_le hN0 hd hd2 hdt) hw6)
      _ = _ := by ring
  have h2 : ‖tri (f - lpLow N f) (lpLow N d) w‖ₑ ≤ kH t * habLowConst * (Q * S * Dd * Xh) := by
    refine (tri_le' (hf.sub (integrable_lpLow hN0 hf)).aestronglyMeasurable
      (integrable_lpLow hN0 hd).aestronglyMeasurable hw.aestronglyMeasurable).trans ?_
    calc eLpNorm (f - lpLow N f) 3 volume * (eLpNorm (lpLow N d) 2 volume * eLpNorm w 6 volume)
        ≤ (kH t * Q * S) * (Dd * (habLowConst * Xh)) :=
          mul_le_mul' (eLpNorm_high_le ht0 ht1 hN0 hf)
            (mul_le_mul' (eLpNorm_lpLow_two_le hN0 hd hd2 hdt) hw6)
      _ = _ := by ring
  calc ‖tri (f - lpLow (N / 4) f) (d - lpLow N d) w + tri (f - lpLow N f) (lpLow N d) w‖ₑ
      ≤ ‖tri (f - lpLow (N / 4) f) (d - lpLow N d) w‖ₑ + ‖tri (f - lpLow N f) (lpLow N d) w‖ₑ :=
        eNorm_add_le _ _
    _ ≤ 4 * kH t * habLowConst * (Q * S * Dd * Xh) + kH t * habLowConst * (Q * S * Dd * Xh) :=
        add_le_add h1 h2
    _ = _ := by
        rw [show (5 : ℝ≥0∞) = 4 + 1 by norm_num]; ring

theorem real_inv_mul_half_le {N τ c : ℝ} (hc : 0 < c) (hN : τ ≤ N) (hτ : 0 < τ) :
    ENNReal.ofReal (N / c)⁻¹ * ENNReal.ofReal (τ / 2) ≤ ENNReal.ofReal (c / 2) := by
  have hN0 : 0 < N := hτ.trans_le hN
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [inv_div, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- The derivative-of-`v` term `∫ gᵢ b ∂ᵢv̄_l − ∫ gᵢ_{≤N} b_{≤N} ∂ᵢv̄_l`. -/
theorem hh2_le {t τ N : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hτ : 1 ≤ τ) (hN : τ ≤ N)
    (F : HabFrame) {f : R3 → ℂ} (hf : Integrable f) {b : R3 → ℂ}
    (hb : Integrable b) (hbd : Differentiable ℝ b) (hb' : Integrable (fderiv ℝ b))
    (hb2 : MemLp (fderiv ℝ b) 2 volume) {B : ℝ} (hB : ∀ x, ‖b x‖ ≤ B) {db : Fin 3 → R3 → ℂ}
    (hdb : ∀ i, db i = fun x => fderiv ℝ b x (habE i)) (v : 𝓢(R3, ℂ)) (i : Fin 3) :
    ‖tri f b (vCutD (habLow τ F) v i) -
        tri (lpLow N f) (lpLow N b) (vCutD (habLow τ F) v i)‖ₑ ≤
      6 * kH t * habKB * habLowConst * (ENNReal.ofReal (N ^ (-t)) * slobNorm t f *
        ampNorm τ b * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  have hτ0 : 0 < τ := by linarith
  have hN0 : 0 < N := by linarith
  have h4 : 0 < N / 4 := by positivity
  set dw := vCutD (habLow τ F) v i
  set Q := ENNReal.ofReal (N ^ (-t))
  set S := slobNorm t f
  set A := ampNorm τ b
  set D := eLpNorm (fderiv ℝ b) 2 volume
  set Xh := habX τ F (1 / 2) v ^ (1 / 2 : ℝ)
  set W := ENNReal.ofReal (τ / 2) * habKB * habLowConst * Xh
  have hS := measurableSet_habLow τ F
  have hdw : MemLp dw ⊤ volume := memLp_top_vCut hS _
  have hdw6 : eLpNorm dw 6 volume ≤ W := eLpNorm_vLowD_six_le hτ0 F v i
  have edw : dw = vCut (habLow τ F) (∂_{habE i} v) := rfl
  have hbt := memLp_top_of_bdd hb hB
  rw [tri_sub_tri hf (integrable_lpLow hN0 hf) hbt (memLp_top_lpLow hN0 hb) hdw,
    tri_split_left h4 hf (hbt.sub (memLp_top_lpLow hN0 hb)) hdw, edw,
    tri_lpLow_sub_eq_zero hτ0 hN F hb hf _, add_zero,
    tri_split_mid h4 hN0 (hf.sub (integrable_lpLow hN0 hf)) hb (memLp_top_vCut hS _),
    tri_sub_lpLow_eq_zero hτ0 hN F hf hb _, zero_add, ← edw]
  have h1 : ‖tri (f - lpLow (N / 4) f) (b - lpLow N b) dw‖ₑ ≤
      4 * kH t * habKB * habLowConst * (Q * S * A * Xh) := by
    refine (tri_le' (hf.sub (integrable_lpLow h4 hf)).aestronglyMeasurable
      (hb.sub (integrable_lpLow hN0 hb)).aestronglyMeasurable hdw.aestronglyMeasurable).trans ?_
    have hr := real_inv_mul_half_le (c := 1) one_pos hN hτ0
    rw [div_one] at hr
    calc eLpNorm (f - lpLow (N / 4) f) 3 volume *
          (eLpNorm (b - lpLow N b) 2 volume * eLpNorm dw 6 volume)
        ≤ (kH t * (4 * Q) * S) * ((ENNReal.ofReal N⁻¹ * D) * W) :=
          mul_le_mul' ((eLpNorm_high_le ht0 ht1 h4 hf).trans (mul_le_mul'
            (mul_le_mul' le_rfl (real_rpow_div_four_le hN0 ht0 ht1)) le_rfl))
            (mul_le_mul' (eLpNorm_sub_lpLow_two_le_deriv hN0 hb hbd hb' hb2 hB hdb) hdw6)
      _ = 4 * kH t * habKB * habLowConst * (Q * S * D * Xh) *
            (ENNReal.ofReal N⁻¹ * ENNReal.ofReal (τ / 2)) := by simp only [W]; ring
      _ ≤ 4 * kH t * habKB * habLowConst * (Q * S * A * Xh) * ENNReal.ofReal (1 / 2) := by
          gcongr; exact ampNorm_ge_two τ b
      _ ≤ 4 * kH t * habKB * habLowConst * (Q * S * A * Xh) * 1 := by
          gcongr; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
      _ = _ := mul_one _
  have h2 : ‖tri (f - lpLow N f) (bBand (N / 4) N b) dw‖ₑ ≤
      2 * kH t * habKB * habLowConst * (Q * S * A * Xh) := by
    refine (tri_le' (hf.sub (integrable_lpLow hN0 hf)).aestronglyMeasurable
      (memLp_top_bBand h4 hN0 hb).aestronglyMeasurable hdw.aestronglyMeasurable).trans ?_
    have hr := real_inv_mul_half_le (c := 4) (by norm_num) hN hτ0
    calc eLpNorm (f - lpLow N f) 3 volume *
          (eLpNorm (bBand (N / 4) N b) 2 volume * eLpNorm dw 6 volume)
        ≤ (kH t * Q * S) * ((ENNReal.ofReal (N / 4)⁻¹ * D) * W) :=
          mul_le_mul' (eLpNorm_high_le ht0 ht1 hN0 hf)
            (mul_le_mul' (eLpNorm_bBand_two_le h4 (by linarith) hb hbd hb' hb2 hdb) hdw6)
      _ = kH t * habKB * habLowConst * (Q * S * D * Xh) *
            (ENNReal.ofReal (N / 4)⁻¹ * ENNReal.ofReal (τ / 2)) := by simp only [W]; ring
      _ ≤ kH t * habKB * habLowConst * (Q * S * A * Xh) * ENNReal.ofReal (4 / 2) := by
          gcongr; exact ampNorm_ge_two τ b
      _ = _ := by
          rw [show (4 : ℝ) / 2 = 2 by norm_num, show ENNReal.ofReal 2 = 2 by norm_num]; ring
  calc ‖tri (f - lpLow (N / 4) f) (b - lpLow N b) dw + tri (f - lpLow N f) (bBand (N / 4) N b) dw‖ₑ
      ≤ ‖tri (f - lpLow (N / 4) f) (b - lpLow N b) dw‖ₑ +
          ‖tri (f - lpLow N f) (bBand (N / 4) N b) dw‖ₑ := eNorm_add_le _ _
    _ ≤ 4 * kH t * habKB * habLowConst * (Q * S * A * Xh) +
          2 * kH t * habKB * habLowConst * (Q * S * A * Xh) := add_le_add h1 h2
    _ = _ := by rw [show (6 : ℝ≥0∞) = 4 + 2 by norm_num]; ring

/-! ### Piece `HH` -/

/-- **Piece `HH` on every frame**: for `N = 2^K ≥ τ`, rate `τ^{-t}` (`0 < t ≤ 1`). -/
theorem aqHH_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 1 ≤ τ → ∀ (F : HabFrame) {ρ : ℝ}, ρ ≤ 1 → ∀ (K : ℕ),
      τ ≤ (2 : ℝ) ^ K → ∀ {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} {b : R3 → ℂ}
      {db : Fin 3 → R3 → ℂ}, Integrable g0 → (∀ i, Integrable (g i)) → Integrable b →
      Differentiable ℝ b → Integrable (fderiv ℝ b) → MemLp (fderiv ℝ b) 2 volume →
      Function.support b ⊆ Metric.closedBall 0 ρ → ∀ {B B' : ℝ}, (∀ x, ‖b x‖ ≤ B) →
      (∀ x, ‖fderiv ℝ b x‖ ≤ B') → (∀ i, db i = fun x => fderiv ℝ b x (habE i)) →
      ∀ v : 𝓢(R3, ℂ),
      ‖aqHH τ F K g0 g b db v‖ₑ ≤ C * ENNReal.ofReal (τ ^ (-t)) * dataNorm t g0 g *
        ampNorm τ b * habX τ F (1 / 2) v ^ (1 / 2 : ℝ) := by
  set C0 := habLowConst + kH t * c6
  set C1 := 5 * kH t * habLowConst
  set C2 := 6 * kH t * habKB * habLowConst
  have hC0 : C0 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨habLowConst_ne_top,
    ENNReal.mul_ne_top (kH_ne_top ht0 ht1) c6_ne_top⟩
  have hC1 : C1 ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
    (kH_ne_top ht0 ht1)) habLowConst_ne_top
  have hC2 : C2 ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
    (kH_ne_top ht0 ht1)) habKB_ne_top) habLowConst_ne_top
  refine ⟨C0 + (C1 + C2), ENNReal.add_ne_top.2 ⟨hC0, ENNReal.add_ne_top.2 ⟨hC1, hC2⟩⟩, ?_⟩
  intro τ hτ F ρ hρ K hK g0 g b db hg0 hg hb hbd hb' hb2 hsb B B' hB hB' hdb v
  have hτ0 : 0 < τ := by linarith
  set N : ℝ := (2 : ℝ) ^ K
  set Q := ENNReal.ofReal (N ^ (-t))
  set A := ampNorm τ b
  set D := eLpNorm (fderiv ℝ b) 2 volume
  set Xh := habX τ F (1 / 2) v ^ (1 / 2 : ℝ)
  have hpt : ∀ i x, ‖db i x‖ ≤ ‖fderiv ℝ b x‖ := fun i x => by
    rw [hdb i]
    exact ((fderiv ℝ b x).le_opNorm _).trans (by rw [norm_habE, mul_one])
  have hdb2 : ∀ i, MemLp (db i) 2 volume := fun i =>
    hb2.of_le (integrable_db hb' hdb i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => hpt i x)
  have hdbD : ∀ i, eLpNorm (db i) 2 volume ≤ A := fun i =>
    (eLpNorm_mono (integrable_db hb' hdb i).aestronglyMeasurable fun x => hpt i x).trans
      (ampNorm_ge_two τ b)
  have h0 := hh0_le ht0 ht1 hτ hK F hρ hg0 hb hbd hb' hb2 hB hsb hdb v
  have h1 : ∀ i, ‖tri (g i) (db i) (vCut (habLow τ F) v) -
      tri (lpLow N (g i)) (lpLow N (db i)) (vCut (habLow τ F) v)‖ₑ ≤
        C1 * (Q * slobNorm t (g i) * A * Xh) := fun i =>
    (hh1_le ht0 ht1 hτ hK F (hg i) (integrable_db hb' hdb i) (hdb2 i)
      (fun x => (hpt i x).trans (hB' x)) v).trans (by gcongr; exact hdbD i)
  have h2 : ∀ i, ‖tri (g i) b (vCutD (habLow τ F) v i) -
      tri (lpLow N (g i)) (lpLow N b) (vCutD (habLow τ F) v i)‖ₑ ≤
        C2 * (Q * slobNorm t (g i) * A * Xh) := fun i =>
    hh2_le ht0 ht1 hτ hK F (hg i) hb hbd hb' hb2 hB hdb v i
  have hQ : Q ≤ ENNReal.ofReal (τ ^ (-t)) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hτ0 hK (by linarith))
  rw [aqHH_eq]
  calc _ ≤ ‖tri g0 b (vCut (habLow τ F) v) -
          tri (lpLow N g0) (lpLow N b) (vCut (habLow τ F) v)‖ₑ +
        ∑ i, (‖tri (g i) (db i) (vCut (habLow τ F) v) -
          tri (lpLow N (g i)) (lpLow N (db i)) (vCut (habLow τ F) v)‖ₑ +
        ‖tri (g i) b (vCutD (habLow τ F) v i) -
          tri (lpLow N (g i)) (lpLow N b) (vCutD (habLow τ F) v i)‖ₑ) :=
        eNorm_sub_le.trans (add_le_add le_rfl ((eNorm_sum_le _ _).trans
          (Finset.sum_le_sum fun i _ => eNorm_add_le _ _)))
    _ ≤ C0 * (Q * slobNorm t g0 * A * Xh) +
        ∑ i, (C1 * (Q * slobNorm t (g i) * A * Xh) + C2 * (Q * slobNorm t (g i) * A * Xh)) :=
        add_le_add h0 (Finset.sum_le_sum fun i _ => add_le_add (h1 i) (h2 i))
    _ ≤ (C0 + (C1 + C2)) * (Q * slobNorm t g0 * A * Xh) +
        ∑ i, (C0 + (C1 + C2)) * (Q * slobNorm t (g i) * A * Xh) := by
        gcongr
        · exact le_self_add
        · rw [← add_mul]; exact mul_le_mul' le_add_self le_rfl
    _ = (C0 + (C1 + C2)) * Q * dataNorm t g0 g * A * Xh := by
        simp only [dataNorm, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := by gcongr

end MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieceHH3D
