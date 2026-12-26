/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeSpec3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeFourier3D
public import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-!
# The gauged difference `H' = H − ∇ψ`: curl data, `L²` bound, MS7 inputs (MS8 rung G6b)

Rung G6b of MS8 (`haberman-mag-stab-3d/ms8/HANDOFF_MS8.md` §1). Wording: Theorem A is **possibly
new**; this file packages the gauge for MS7, it does not prove the theorem.

For a real field `H` and a real smooth compactly supported `ψ` (in use `ψ = habGaugeR S H`):
* (iv) `curlHm1Sq_sub_pdR`: `curlHm1Sq (H − ∇ψ) = curlHm1Sq H` (`𝓕(∂ⱼψ) = 2πi kⱼ 𝓕ψ`, `fourier_pd`;
  the directional-derivative lemma is copied from `MatchedSpaceMandache3D`, where it is private);
* `habPerpSq_eq`, `lintegral_habPerpSq_eq_curlHm1Sq`: the perpendicular part used in G1b is the curl
  data, `∫ |Ĥ_⊥|² = curlHm1Sq H`;
* (iii) `exists_habGauge_L2_le`: for `H ∈ L¹ ∩ L²` vanishing off `closedBall 0 (1/2)` and every
  `η > 0` there is `S` with `‖H − ∇ψ‖²_{L²} ≤ C (2 curlHm1Sq H + η)`, one `C` for all `H`;
* MS7 inputs for a real field `G` (in use `G = A₁ − A₂' = H − ∇ψ`): `measurable_fourier_ofReal`,
  `sum_norm_fourier_sq_le` (`K = Σⱼ ‖Gⱼ‖₁`), `exists_lintegral_moment_sum_le` (`B`, from G5b, with
  `s' < s` in place of `s`), and `integrable_sub_pdR`, `measurable_sub_pdR`,
  `sub_pdR_habGaugeR_eq_zero` (support in `closedBall 0 (4/5)`).
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

open MeasureTheory Set Filter Metric
open scoped ENNReal ContDiff FourierTransform
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D

theorem integrable_fourierChar_smul' {f : R3 → ℂ} (hf : Integrable f) (k : R3) :
    Integrable (fun x => Real.fourierChar (-inner ℝ x k) • f x) := by
  refine hf.norm.mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact ((Real.continuous_fourierChar.comp
      (continuous_id.inner continuous_const).neg).aestronglyMeasurable).smul hf.aestronglyMeasurable
  · change ‖(Real.fourierChar (-inner ℝ x k) : ℂ) • f x‖ ≤ _
    rw [norm_smul, Circle.norm_coe, one_mul]

theorem fourier_sub_apply {f g : R3 → ℂ} (hf : Integrable f) (hg : Integrable g) (k : R3) :
    𝓕 (fun x => f x - g x) k = 𝓕 f k - 𝓕 g k := by
  rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, ← integral_sub
    (integrable_fourierChar_smul' hf k) (integrable_fourierChar_smul' hg k)]
  simp_rw [smul_sub]

/-- Fourier transform of a directional derivative (as in `MatchedSpaceMandache3D`, where it is
private). -/
theorem fourier_fderiv_apply' {h : R3 → ℂ} (hh : Integrable h volume)
    (hdiff : Differentiable ℝ h) (hh' : Integrable (fderiv ℝ h) volume) (v ξ : R3) :
    𝓕 (fun x => fderiv ℝ h x v) ξ =
      (2 * Real.pi * Complex.I * (inner ℝ ξ v : ℂ)) * 𝓕 h ξ := by
  have hcomm : 𝓕 (fun x => fderiv ℝ h x v) ξ = (𝓕 (fderiv ℝ h) ξ) v := by
    rw [Real.fourier_eq, Real.fourier_eq]
    have hint_char : Integrable (fun x => Real.fourierChar (-inner ℝ x ξ) • fderiv ℝ h x)
        volume := by
      refine hh'.norm.mono' ?_ ?_
      · exact ((Real.continuous_fourierChar.comp
          (continuous_id.inner continuous_const).neg).aestronglyMeasurable).smul
          hh'.aestronglyMeasurable
      · exact Eventually.of_forall fun x => by
          change ‖(Real.fourierChar (-inner ℝ x ξ) : ℂ) • fderiv ℝ h x‖ ≤ _
          rw [norm_smul, Circle.norm_coe, one_mul]
    rw [ContinuousLinearMap.integral_apply hint_char v]
    rfl
  rw [hcomm, Real.fourier_fderiv hh hdiff hh']
  simp only [VectorFourier.fourierSMulRight_apply, neg_apply,
    innerSL_apply_apply ℝ, Complex.real_smul, smul_eq_mul, Complex.ofReal_neg]
  ring

/-- `𝓕(∂ⱼφ)(k) = 2πi kⱼ 𝓕φ(k)` for smooth compactly supported `φ`. -/
theorem fourier_pd {φ : R3 → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (j : Fin 3)
    (k : R3) : 𝓕 (pd j φ) k = 2 * Real.pi * Complex.I * (k j : ℂ) * 𝓕 φ k := by
  have h1 : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hc
  have h2 : Integrable (fderiv ℝ φ) :=
    (hφ.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hc.fderiv (𝕜 := ℝ))
  have := fourier_fderiv_apply' h1 (hφ.differentiable (by simp)) h2
    (EuclideanSpace.single j 1) k
  unfold pd
  rw [this]
  simp [EuclideanSpace.inner_single_right]

/-- `𝓕` of `H − ∇ψ`, componentwise. -/
theorem fourier_sub_pdR {H : Fin 3 → R3 → ℝ} (hH : ∀ j, Integrable (H j)) {ψ : R3 → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (j : Fin 3) (k : R3) :
    𝓕 (fun x => ((H j x - pdR j ψ x : ℝ) : ℂ)) k =
      𝓕 (fun x => (H j x : ℂ)) k -
        2 * Real.pi * Complex.I * (k j : ℂ) * 𝓕 (fun x => (ψ x : ℂ)) k := by
  have hψc : ContDiff ℝ ∞ (fun x => (ψ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hψ
  have hcc : HasCompactSupport (fun x => (ψ x : ℂ)) := hc.comp_left Complex.ofReal_zero
  have e : (fun x => ((H j x - pdR j ψ x : ℝ) : ℂ)) =
      fun x => (H j x : ℂ) - pd j (fun y => (ψ y : ℂ)) x := by
    funext x
    rw [pd_ofReal (hψ.differentiable (by simp)), Complex.ofReal_sub]
  have hpd : Integrable (pd j (fun y => (ψ y : ℂ))) :=
    ((hψc.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hcc.fderiv_apply (𝕜 := ℝ) _)
  rw [e, fourier_sub_apply (f := fun x => (H j x : ℂ)) (g := pd j fun y => (ψ y : ℂ))
    (hH j).ofReal hpd, fourier_pd hψc hcc]

/-- **(iv) The gauge does not change the curl data**: `curlHm1Sq (H − ∇ψ) = curlHm1Sq H`. -/
theorem curlHm1Sq_sub_pdR {H : Fin 3 → R3 → ℝ} (hH : ∀ j, Integrable (H j)) {ψ : R3 → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    curlHm1Sq (fun j x => H j x - pdR j ψ x) = curlHm1Sq H := by
  unfold curlHm1Sq
  refine lintegral_congr fun k => ?_
  simp only [fourier_sub_pdR hH hψ hc]
  congr 3 <;> ring_nf

/-! ## The perpendicular part is the curl data -/

theorem norm_sq_R3 (ξ : R3) : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

theorem habPerpSq_eq (a : Fin 3 → ℂ) {ξ : R3} (hξ : ξ ≠ 0) :
    habPerpSq a ξ = (‖(ξ 1 : ℂ) * a 2 - (ξ 2 : ℂ) * a 1‖ ^ 2 +
      ‖(ξ 2 : ℂ) * a 0 - (ξ 0 : ℂ) * a 2‖ ^ 2 + ‖(ξ 0 : ℂ) * a 1 - (ξ 1 : ℂ) * a 0‖ ^ 2) /
        ‖ξ‖ ^ 2 := by
  have hN0 : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hξ)
  have hN := norm_sq_R3 ξ
  unfold habPerpSq habP
  simp only [Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  rw [eq_div_iff hN0]
  field_simp
  rw [hN]
  ring

/-! ## (iii) The `L²` bound by the curl data -/

theorem lintegral_habPerpSq_eq_curlHm1Sq (H : Fin 3 → R3 → ℝ) :
    ∫⁻ ξ, ENNReal.ofReal (habPerpSq (fun l => 𝓕 (habC H l) ξ) ξ) = curlHm1Sq H := by
  have h0 : ∀ᵐ ξ ∂(volume : Measure R3), ξ ≠ 0 := by
    rw [ae_iff]; simp
  unfold curlHm1Sq
  refine lintegral_congr_ae ?_
  filter_upwards [h0] with ξ hξ
  have hpos : 0 < ‖ξ‖ ^ 2 := by positivity
  rw [habPerpSq_eq _ hξ, ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_add (by positivity)
    (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rfl

/-- **(iii)** For `H` real, in `L¹ ∩ L²`, vanishing off `closedBall 0 (1/2)`: for every `η > 0`
there is a scale set `S` with `‖H − ∇ψ‖²_{L²} ≤ C (2 ‖curl H‖²_{Ḣ^{-1}} + η)`, `ψ = habGaugeR S H`,
one `C < ∞` for all `H`. -/
theorem exists_habGauge_L2_le :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ H : Fin 3 → R3 → ℝ, (∀ l, Integrable (H l)) → (∀ l, MemLp (H l) 2) →
      (∀ l, Measurable (H l)) → (∀ l x, 1 / 2 < ‖x‖ → H l x = 0) → ∀ η : ℝ≥0∞, 0 < η →
        ∃ S : Finset ℤ, ∫⁻ x, ∑ j, ‖((H j x - pdR j (habGaugeR S H) x : ℝ) : ℂ)‖ₑ ^ 2 ≤
          C * (2 * curlHm1Sq H + η) := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_sub_pd_habPsi_le
  refine ⟨C, hC, fun H hH hH2 hHm hHs η hη => ?_⟩
  obtain ⟨n, hn⟩ :=
    exists_habS_le (H := habC H) (integrable_habC hH) (fun l => (hH2 l).ofReal) hη
  refine ⟨habS n, ?_⟩
  have e : ∀ x, ∑ j, ‖((H j x - pdR j (habGaugeR (habS n) H) x : ℝ) : ℂ)‖ₑ ^ 2 =
      ∑ j, ‖habC H j x - pd j (habPsi (habS n) (habC H)) x‖ₑ ^ 2 := by
    intro x
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_sub, ofReal_pdR_habGaugeR (habS n) hH]
    rfl
  rw [lintegral_congr e, ← lintegral_habPerpSq_eq_curlHm1Sq]
  exact (h (habS n) (habC H) (integrable_habC hH) (fun l => Complex.measurable_ofReal.comp (hHm l))
    (fun l x hx => by simp [habC, hHs l x hx])).trans (by gcongr)

/-! ## MS7 inputs for a real field of bounded support -/

theorem measurable_fourier_ofReal {G : R3 → ℝ} (hG : Integrable G) :
    Measurable (𝓕 (fun x => (G x : ℂ))) :=
  (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (continuous_inner (𝕜 := ℝ)) hG.ofReal).measurable

/-- MS7's `K`: `Σⱼ |𝓕Gⱼ(k)|² ≤ (Σⱼ ‖Gⱼ‖₁)²`. -/
theorem sum_norm_fourier_sq_le (G : Fin 3 → R3 → ℝ) (k : R3) :
    ∑ j, ‖𝓕 (fun x => (G j x : ℂ)) k‖ ^ 2 ≤ (∑ j, ∫ x, ‖G j x‖) ^ 2 := by
  have h1 : ∀ j, ‖𝓕 (fun x => (G j x : ℂ)) k‖ ≤ ∫ x, ‖G j x‖ := fun j => by
    refine (Real.norm_fourier_le_integral_norm _ k).trans (le_of_eq ?_)
    simp
  have h0 : ∀ j, 0 ≤ ‖𝓕 (fun x => (G j x : ℂ)) k‖ := fun j => norm_nonneg _
  have hI : ∀ j, 0 ≤ ∫ x, ‖G j x‖ := fun j => integral_nonneg fun _ => norm_nonneg _
  simp only [Fin.sum_univ_three] at *
  nlinarith [h1 0, h1 1, h1 2, h0 0, h0 1, h0 2, hI 0, hI 1, hI 2,
    mul_le_mul (h1 0) (h1 0) (h0 0) (hI 0), mul_le_mul (h1 1) (h1 1) (h0 1) (hI 1),
    mul_le_mul (h1 2) (h1 2) (h0 2) (hI 2)]

/-- MS7's `B`: `∫ |k|^{2s'} Σⱼ |𝓕Gⱼ|² ≤ C Σⱼ ‖Gⱼ‖²_{W^{s,3}}` for `0 < s' < s`, `s' < 1`, `G` real,
measurable, integrable, vanishing off `closedBall 0 R`. -/
theorem exists_lintegral_moment_sum_le {s s' : ℝ} (hs' : 0 < s') (hss : s' < s) (hs'1 : s' < 1)
    (R : ℝ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ G : Fin 3 → R3 → ℝ, (∀ j, Measurable (G j)) →
      (∀ j, Integrable (G j)) → (∀ j x, R < ‖x‖ → G j x = 0) →
        ∫⁻ k, ENNReal.ofReal (‖k‖ ^ (2 * s')) *
            ENNReal.ofReal (∑ j, ‖𝓕 (fun x => (G j x : ℂ)) k‖ ^ 2) ≤
          C * ∑ j, slobNorm s (fun x => (G j x : ℂ)) ^ (2 : ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_moment_le hs' hss hs'1 R
  refine ⟨C, hC, fun G hGm hG hGs => ?_⟩
  have e : ∀ k, ENNReal.ofReal (‖k‖ ^ (2 * s')) *
      ENNReal.ofReal (∑ j, ‖𝓕 (fun x => (G j x : ℂ)) k‖ ^ 2) =
      ∑ j, ENNReal.ofReal (‖k‖ ^ (2 * s')) * ‖𝓕 (fun x => (G j x : ℂ)) k‖ₑ ^ (2 : ℝ) := by
    intro k
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [enorm_rpow_two]
  rw [lintegral_congr e, lintegral_finsetSum' (f := fun j k => ENNReal.ofReal (‖k‖ ^ (2 * s')) *
      ‖𝓕 (fun x => (G j x : ℂ)) k‖ₑ ^ (2 : ℝ)) _ fun j _ =>
    ((measurable_norm.pow_const _).ennreal_ofReal.mul
      ((measurable_fourier_ofReal (hG j)).eNorm.pow_const _)).aemeasurable, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => h _ (Complex.measurable_ofReal.comp (hGm j)) (hG j).ofReal
    (fun x hx => by simp [hGs j x hx])

/-- `H − ∇ψ` is integrable. -/
theorem integrable_sub_pdR {G : R3 → ℝ} (hG : Integrable G) {ψ : R3 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (j : Fin 3) : Integrable (fun x => G x - pdR j ψ x) :=
  hG.sub (((hψ.continuous_fderiv (by simp)).clm_apply
    continuous_const).integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) _))

theorem measurable_sub_pdR {G : R3 → ℝ} (hG : Measurable G) {ψ : R3 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (j : Fin 3) : Measurable (fun x => G x - pdR j ψ x) :=
  hG.sub ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).measurable

/-- The gauged difference vanishes off `closedBall 0 (4/5)` if `H` vanishes off `closedBall 0 ρ`,
`ρ ≤ 4/5`. -/
theorem sub_pdR_habGaugeR_eq_zero (S : Finset ℤ) {H : Fin 3 → R3 → ℝ} {ρ : ℝ} (hρ : ρ ≤ 4 / 5)
    (hH : ∀ l x, ρ < ‖x‖ → H l x = 0) (j : Fin 3) {x : R3} (hx : 4 / 5 < ‖x‖) :
    H j x - pdR j (habGaugeR S H) x = 0 := by
  rw [hH j x (by linarith), pdR_habGaugeR_eq_zero S H j hx, sub_zero]

end MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
