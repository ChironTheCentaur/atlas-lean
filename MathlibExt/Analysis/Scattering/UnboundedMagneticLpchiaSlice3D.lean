/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaA3Term3D

/-!
# Height slices and slice ellipticity (rung A2-3d-4a of Lemma lpchia)

Plan: `haberman-mag-stab-3d/a2/LPCHIA_D4.md` (tool (E)). Theorem A is **possibly new**; this file is
one step of Lemma lpchia (arXiv 1512.01580), not the theorem.

`sl G h : E2 → ℂ` is the slice of `G` at height `h`. On slices: the plane derivatives and plane
convolutions are 2D Fourier multipliers, Plancherel holds, and a plane kernel whose symbol is
`≤ c |η₁ + i η₂|` satisfies `∫ |K ∗ F|² ≤ (c / 2π)² ∫ |∂̄F|²` (`slice_elliptic`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

open MeasureTheory Real FourierTransform
open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open scoped ENNReal ContDiff

local notation "R3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- plane embedding of `E2`. -/
def embL : E2 →L[ℝ] R3 :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (ev 0) +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (ev 1)

theorem embL_apply (z : E2) : embL z = z 0 • ev 0 + z 1 • ev 1 := by
  simp [embL]

theorem embL_single (a : Fin 2) : embL (EuclideanSpace.single a 1) = ev (Fin.castSucc a) := by
  fin_cases a <;> simp [embL_apply, ev]

theorem norm_embL (z : E2) : ‖embL z‖ = ‖z‖ := by
  rw [embL_apply, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [ev, Fin.sum_univ_three, Fin.sum_univ_two]

def sl (G : R3 → ℂ) (h : ℝ) (z : E2) : ℂ := G (hgt h + embL z)

theorem hasCompactSupport_sl {G : R3 → ℂ} (hG : HasCompactSupport G) (h : ℝ) :
    HasCompactSupport (sl G h) := by
  have hi : Isometry fun z : E2 => hgt h + embL z := by
    refine Isometry.of_dist_eq fun z w => ?_
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, norm_embL]
  exact hG.comp_isClosedEmbedding hi.isClosedEmbedding

theorem contDiff_sl {G : R3 → ℂ} (hG : ContDiff ℝ ∞ G) (h : ℝ) : ContDiff ℝ ∞ (sl G h) :=
  hG.comp (contDiff_const.add embL.contDiff)

theorem sl_pd {G : R3 → ℂ} (hG : ContDiff ℝ ∞ G) (h : ℝ) (a : Fin 2) (z : E2) :
    sl (pd (Fin.castSucc a) G) h z = fderiv ℝ (sl G h) z (EuclideanSpace.single a 1) := by
  have hd : HasFDerivAt (sl G h) ((fderiv ℝ G (hgt h + embL z)).comp embL) z := by
    have h1 : HasFDerivAt (fun z : E2 => hgt h + embL z) embL z :=
      (embL.hasFDerivAt).const_add _
    exact ((hG.differentiable (by simp)) _).hasFDerivAt.comp z h1
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, embL_single]; rfl

theorem fourier_fderiv_apply2 {h : E2 → ℂ} (hh : Integrable h volume)
    (hdiff : Differentiable ℝ h) (hh' : Integrable (fderiv ℝ h) volume) (v ξ : E2) :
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
      · exact Filter.Eventually.of_forall fun x => by
          change ‖(Real.fourierChar (-inner ℝ x ξ) : ℂ) • fderiv ℝ h x‖ ≤ _
          rw [norm_smul, Circle.norm_coe, one_mul]
    rw [ContinuousLinearMap.integral_apply hint_char v]
    rfl
  rw [hcomm, Real.fourier_fderiv hh hdiff hh']
  simp only [VectorFourier.fourierSMulRight_apply, neg_apply,
    innerSL_apply_apply ℝ, Complex.real_smul, smul_eq_mul, Complex.ofReal_neg]
  ring

/-- **Kill 1**: slice derivative on the 2D Fourier side. -/
theorem fourier_sl_pd {G : R3 → ℂ} (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G) (h : ℝ)
    (a : Fin 2) (η : E2) :
    𝓕 (sl (pd (Fin.castSucc a) G) h) η = 2 * π * Complex.I * (η a : ℂ) * 𝓕 (sl G h) η := by
  have hs := contDiff_sl hG h
  have hsc := hasCompactSupport_sl hc h
  have h1 : Integrable (sl G h) := hs.continuous.integrable_of_hasCompactSupport hsc
  have h2 : Integrable (fderiv ℝ (sl G h)) :=
    (hs.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hsc.fderiv (𝕜 := ℝ))
  have := fourier_fderiv_apply2 h1 (hs.differentiable (by simp)) h2 (EuclideanSpace.single a 1) η
  have e : sl (pd (Fin.castSucc a) G) h =
      fun z => fderiv ℝ (sl G h) z (EuclideanSpace.single a 1) :=
    funext (sl_pd hG h a)
  rw [e, this]
  simp [EuclideanSpace.inner_single_right]

def ofPl : ℝ × ℝ →L[ℝ] E2 :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1)

theorem embL_ofPl (y : ℝ × ℝ) : embL (ofPl y) = pl y := by
  simp [ofPl, embL_apply, pl]

def planeConv2 (K : ℝ × ℝ → ℂ) (F : E2 → ℂ) (z : E2) : ℂ :=
  ∫ y, K y * F (z - ofPl y)

theorem sl_planeConv (K : ℝ × ℝ → ℂ) (G : R3 → ℂ) (h : ℝ) :
    sl (planeConv K G) h = planeConv2 K (sl G h) := by
  funext z
  simp only [sl, planeConv, planeConv2, map_sub, embL_ofPl, add_sub_assoc]

theorem inner_ofPl (y : ℝ × ℝ) (η : E2) : inner ℝ (ofPl y) η = y.1 * η 0 + y.2 * η 1 := by
  simp [ofPl, inner_add_left, inner_smul_left, EuclideanSpace.inner_single_left]

/-- **Kill 2**: the plane convolution on the 2D Fourier side. -/
theorem fourier_planeConv2 {K : ℝ × ℝ → ℂ} (hK : Integrable K) (hKm : Measurable K)
    {f : E2 → ℂ} (hf : Integrable f) (hfm : Measurable f) (ξ : E2) :
    𝓕 (planeConv2 K f) ξ = (∫ y, (𝐞 (-inner ℝ (ofPl y) ξ) : ℂ) * K y) * 𝓕 f ξ := by
  have hm : Measurable (fun p : E2 × (ℝ × ℝ) => K p.2 * f (p.1 - ofPl p.2)) :=
    (hKm.comp measurable_snd).mul
      (hfm.comp (measurable_fst.sub (ofPl.continuous.measurable.comp measurable_snd)))
  have hint : Integrable (fun p : E2 × (ℝ × ℝ) => K p.2 * f (p.1 - ofPl p.2))
      (volume.prod volume) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2
      ⟨Filter.Eventually.of_forall fun t => ?_, ?_⟩
    · exact (hf.comp_sub_right (ofPl t)).const_mul (K t)
    · simp_rw [norm_mul]
      have : ∀ t : ℝ × ℝ, ∫ x, ‖K t‖ * ‖f (x - ofPl t)‖ = ‖K t‖ * ∫ x, ‖f x‖ := fun t => by
        rw [integral_const_mul, integral_sub_right_eq_self (fun x => ‖f x‖)]
      simp_rw [this]
      exact hK.norm.mul_const _
  have hint' : Integrable (fun p : E2 × (ℝ × ℝ) =>
      (𝐞 (-inner ℝ p.1 ξ) : ℂ) • (K p.2 * f (p.1 - ofPl p.2))) (volume.prod volume) := by
    refine hint.mono ?_ (Filter.Eventually.of_forall fun p => by simp)
    have hc : Measurable (fun p : E2 × (ℝ × ℝ) => (𝐞 (-inner ℝ p.1 ξ) : ℂ)) := by
      have := Real.continuous_fourierChar
      exact (by fun_prop : Continuous (fun p : E2 × (ℝ × ℝ) => (𝐞 (-inner ℝ p.1 ξ) : ℂ))).measurable
    exact (hc.smul hm).aestronglyMeasurable
  calc 𝓕 (planeConv2 K f) ξ
      = ∫ x, ∫ t, (𝐞 (-inner ℝ x ξ) : ℂ) • (K t * f (x - ofPl t)) := by
        rw [Real.fourier_eq]
        congr 1; ext x
        simp_rw [planeConv2, Circle.smul_def, integral_smul]
    _ = ∫ t, ∫ x, (𝐞 (-inner ℝ x ξ) : ℂ) • (K t * f (x - ofPl t)) :=
        integral_integral_swap
          (f := fun x t => (𝐞 (-inner ℝ x ξ) : ℂ) • (K t * f (x - ofPl t))) hint'
    _ = ∫ t, (𝐞 (-inner ℝ (ofPl t) ξ) : ℂ) * K t * 𝓕 f ξ := by
        congr 1; ext t
        have := integral_add_right_eq_self
          (fun x => (𝐞 (-inner ℝ x ξ) : ℂ) • (K t * f (x - ofPl t))) (ofPl t) (μ := volume)
        rw [← this, Real.fourier_eq, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [add_sub_cancel_right, inner_add_left, neg_add,
          AddChar.map_add_eq_mul, Circle.smul_def, smul_eq_mul, Circle.coe_mul]
        ring
    _ = _ := by rw [integral_mul_const]

open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2 in
theorem lintegral_sq_eq_fourier {f : E2 → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    ∫⁻ z, ‖f z‖ₑ ^ 2 = ∫⁻ η, ‖𝓕 f η‖ₑ ^ 2 := by
  have h := eLpNorm_two_fourier hf1 hf2
  have e : ∀ g : E2 → ℂ, AEStronglyMeasurable g → eLpNorm g 2 volume ^ (2 : ℝ) = ∫⁻ z, ‖g z‖ₑ ^ 2 :=
    fun g hg => by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg,
        ← ENNReal.rpow_mul]
      norm_num
  rw [← e f hf1.aestronglyMeasurable, ← e _ (memLp_two_fourier hf1 hf2).aestronglyMeasurable, h]

/-- the plane `∂̄` of a slice (standard frame). -/
def dbarS (F : E2 → ℂ) (z : E2) : ℂ :=
  fderiv ℝ F z (EuclideanSpace.single 0 1) + Complex.I * fderiv ℝ F z (EuclideanSpace.single 1 1)

theorem fourier_dbarS {F : E2 → ℂ} (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) (η : E2) :
    𝓕 (dbarS F) η = 2 * π * Complex.I * ((η 0 : ℂ) + Complex.I * η 1) * 𝓕 F η := by
  have h1 : Integrable F := hF.continuous.integrable_of_hasCompactSupport hFc
  have h2 : Integrable (fderiv ℝ F) :=
    (hF.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hFc.fderiv (𝕜 := ℝ))
  have hv : ∀ v : E2, Integrable fun z => fderiv ℝ F z v := fun v =>
    (ContinuousLinearMap.apply ℝ ℂ v).integrable_comp h2
  have a0 := fourier_fderiv_apply2 h1 (hF.differentiable (by simp)) h2 (EuclideanSpace.single 0 1) η
  have a1 := fourier_fderiv_apply2 h1 (hF.differentiable (by simp)) h2 (EuclideanSpace.single 1 1) η
  have e : 𝓕 (dbarS F) η = 𝓕 (fun z => fderiv ℝ F z (EuclideanSpace.single 0 1)) η +
      Complex.I * 𝓕 (fun z => fderiv ℝ F z (EuclideanSpace.single 1 1)) η := by
    have i0 := (Real.fourierIntegral_convergent_iff η).2 (hv (EuclideanSpace.single 0 1))
    have i1 := (Real.fourierIntegral_convergent_iff η).2 (hv (EuclideanSpace.single 1 1))
    have hfun : (fun z => (𝐞 (-inner ℝ z η) : ℂ) • dbarS F z) = fun z =>
        (𝐞 (-inner ℝ z η) : ℂ) • fderiv ℝ F z (EuclideanSpace.single 0 1) +
          Complex.I * ((𝐞 (-inner ℝ z η) : ℂ) • fderiv ℝ F z (EuclideanSpace.single 1 1)) := by
      funext z; simp only [dbarS, smul_eq_mul]; ring
    have i0' : Integrable fun z =>
        (𝐞 (-inner ℝ z η) : ℂ) • fderiv ℝ F z (EuclideanSpace.single 0 1) :=
      i0.congr (Filter.Eventually.of_forall fun z => by simp [Circle.smul_def])
    have i1' : Integrable fun z =>
        (𝐞 (-inner ℝ z η) : ℂ) • fderiv ℝ F z (EuclideanSpace.single 1 1) :=
      i1.congr (Filter.Eventually.of_forall fun z => by simp [Circle.smul_def])
    rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
    simp_rw [Circle.smul_def]
    rw [hfun, integral_add i0' (i1'.const_mul _), integral_const_mul]
  rw [e, a0, a1]
  simp [EuclideanSpace.inner_single_right]
  ring

/-- **Kill 3: slice ellipticity.** If the plane symbol of `K` is `≤ c |η₁ + i η₂|`, then on every
slice `‖K ∗ F‖₂ ≤ (c / 2π) ‖∂̄F‖₂`. -/
theorem slice_elliptic {K : ℝ × ℝ → ℂ} (hK : Integrable K) (hKm : Measurable K) {c : ℝ}
    (hm : ∀ η : E2,
      ‖∫ y, (𝐞 (-inner ℝ (ofPl y) η) : ℂ) * K y‖ ≤ c * ‖(η 0 : ℂ) + Complex.I * η 1‖)
    {F : E2 → ℂ} (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F)
    (hP1 : Integrable (planeConv2 K F)) (hP2 : MemLp (planeConv2 K F) 2) :
    ∫⁻ z, ‖planeConv2 K F z‖ₑ ^ 2 ≤
      ENNReal.ofReal ((c / (2 * π)) ^ 2) * ∫⁻ z, ‖dbarS F z‖ₑ ^ 2 := by
  have h1 : Integrable F := hF.continuous.integrable_of_hasCompactSupport hFc
  have hDc : Continuous (dbarS F) := by
    have := hF.continuous_fderiv (n := ∞) (by simp)
    unfold dbarS; fun_prop
  have hDs : HasCompactSupport (dbarS F) := by
    have hfd := hFc.fderiv (𝕜 := ℝ)
    refine HasCompactSupport.mono' hfd ?_
    intro z hz
    by_contra hn
    have h0 : fderiv ℝ F z = 0 := image_eq_zero_of_notMem_tsupport hn
    exact hz (by simp [dbarS, h0])
  have hD1 : Integrable (dbarS F) := hDc.integrable_of_hasCompactSupport hDs
  have hD2 : MemLp (dbarS F) 2 := hDc.memLp_of_hasCompactSupport hDs
  rw [lintegral_sq_eq_fourier hP1 hP2, lintegral_sq_eq_fourier hD1 hD2, ← lintegral_const_mul']
  swap; exact ENNReal.ofReal_ne_top
  refine lintegral_mono fun η => ?_
  rw [fourier_planeConv2 hK hKm h1 hF.continuous.measurable, fourier_dbarS hF hFc]
  have hpi : 0 < 2 * π := by positivity
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
  have hI : ‖(2 : ℂ) * π * Complex.I‖ = 2 * π := by
    simp [abs_of_pos Real.pi_pos]
  rw [show ‖(2 : ℂ)‖ * ‖(π : ℂ)‖ * ‖Complex.I‖ = 2 * π by
    rw [← norm_mul, ← norm_mul, hI]]
  have := hm η
  calc (‖∫ y, (𝐞 (-inner ℝ (ofPl y) η) : ℂ) * K y‖ * ‖𝓕 F η‖) ^ 2
      ≤ (c * ‖(η 0 : ℂ) + Complex.I * η 1‖ * ‖𝓕 F η‖) ^ 2 := by gcongr
    _ = (c / (2 * π)) ^ 2 * (2 * π * ‖(η 0 : ℂ) + Complex.I * η 1‖ * ‖𝓕 F η‖) ^ 2 := by
        field_simp

theorem ofPl_eq (y : ℝ × ℝ) :
    ofPl y = WithLp.toLp 2 ((MeasurableEquiv.finTwoArrow).symm y) := by
  ext i; fin_cases i <;> simp [ofPl, MeasurableEquiv.finTwoArrow]

theorem measurePreserving_ofPl : MeasurePreserving ofPl := by
  have := (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  convert this using 1
  funext y; exact ofPl_eq y

/-- the slice `L²` mass is the `sliceP 2` of the height. -/
theorem lintegral_sl_eq_sliceP {G : R3 → ℂ} (hG : Measurable G) (h : ℝ) :
    ∫⁻ z, ‖sl G h z‖ₑ ^ (2 : ℝ) = sliceP 2 G (hgt h) := by
  have hneg : MeasurePreserving (fun y : ℝ × ℝ => -ofPl y) :=
    (Measure.measurePreserving_neg (volume : Measure E2)).comp measurePreserving_ofPl
  have hm : Measurable fun z => ‖sl G h z‖ₑ ^ (2 : ℝ) :=
    (hG.comp (measurable_const.add embL.continuous.measurable)).eNorm.pow_const _
  unfold sliceP
  rw [← hneg.lintegral_comp hm]
  congr 1; ext y; simp [sl, map_neg, embL_ofPl, sub_eq_add_neg]

theorem integrable_planeConv2 {K : ℝ × ℝ → ℂ} (hK : Integrable K) (hKm : Measurable K)
    {f : E2 → ℂ} (hf : Integrable f) (hfm : Measurable f) : Integrable (planeConv2 K f) := by
  have hm : Measurable (fun p : E2 × (ℝ × ℝ) => K p.2 * f (p.1 - ofPl p.2)) :=
    (hKm.comp measurable_snd).mul
      (hfm.comp (measurable_fst.sub (ofPl.continuous.measurable.comp measurable_snd)))
  have hint : Integrable (fun p : E2 × (ℝ × ℝ) => K p.2 * f (p.1 - ofPl p.2))
      (volume.prod volume) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2
      ⟨Filter.Eventually.of_forall fun t => ?_, ?_⟩
    · exact (hf.comp_sub_right (ofPl t)).const_mul (K t)
    · simp_rw [norm_mul]
      have : ∀ t : ℝ × ℝ, ∫ x, ‖K t‖ * ‖f (x - ofPl t)‖ = ‖K t‖ * ∫ x, ‖f x‖ := fun t => by
        rw [integral_const_mul, integral_sub_right_eq_self (fun x => ‖f x‖)]
      simp_rw [this]
      exact hK.norm.mul_const _
  exact hint.integral_prod_left

theorem norm_planeConv2_le {K : ℝ × ℝ → ℂ} (hK : Integrable K) {f : E2 → ℂ} {M : ℝ}
    (hM : ∀ z, ‖f z‖ ≤ M) (z : E2) : ‖planeConv2 K f z‖ ≤ (∫ y, ‖K y‖) * M := by
  unfold planeConv2
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_mul_const]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => norm_nonneg _)
    (hK.norm.mul_const M) (Filter.Eventually.of_forall fun y => ?_)
  simp only [norm_mul]
  exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)

theorem memLp_planeConv2 {K : ℝ × ℝ → ℂ} (hK : Integrable K) (hKm : Measurable K)
    {f : E2 → ℂ} (hf : Integrable f) (hfm : Measurable f) {M : ℝ} (hM : ∀ z, ‖f z‖ ≤ M) :
    MemLp (planeConv2 K f) 2 := by
  have h1 := integrable_planeConv2 hK hKm hf hfm
  rw [memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable]
  refine (h1.norm.mul_const ((∫ y, ‖K y‖) * M)).mono' (h1.aestronglyMeasurable.norm.pow 2)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sq]
  exact mul_le_mul_of_nonneg_left (norm_planeConv2_le hK hM x) (norm_nonneg _)

/-- **Slice ellipticity**, unconditional form for smooth compactly supported slices. -/
theorem slice_elliptic' {K : ℝ × ℝ → ℂ} (hK : Integrable K) (hKm : Measurable K) {c : ℝ}
    (hm : ∀ η : E2,
      ‖∫ y, (𝐞 (-inner ℝ (ofPl y) η) : ℂ) * K y‖ ≤ c * ‖(η 0 : ℂ) + Complex.I * η 1‖)
    {F : E2 → ℂ} (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) :
    ∫⁻ z, ‖planeConv2 K F z‖ₑ ^ 2 ≤
      ENNReal.ofReal ((c / (2 * π)) ^ 2) * ∫⁻ z, ‖dbarS F z‖ₑ ^ 2 := by
  have h1 : Integrable F := hF.continuous.integrable_of_hasCompactSupport hFc
  obtain ⟨M, hM⟩ := hF.continuous.bounded_above_of_compact_support hFc
  exact slice_elliptic hK hKm hm hF hFc
    (integrable_planeConv2 hK hKm h1 hF.continuous.measurable)
    (memLp_planeConv2 hK hKm h1 hF.continuous.measurable hM)

end MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
