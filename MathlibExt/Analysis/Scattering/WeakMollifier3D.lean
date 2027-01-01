/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-!
# Mollifying a compactly supported weak potential on `ℝ³` in `L¹`

For `w : ℝ³ → V` with a weak gradient `Gr` on the ball `‖z‖ < R`, both vanishing a.e. off the
closed ball `‖z‖ ≤ R₀` with `R₀ < R` and integrable on it, this file gives, for every `ε > 0`, a
`C¹` (indeed `C^∞`) `φ` with `tsupport φ` in the ball `‖z‖ < R` and
`∫ ‖φ − w‖ + ∫ ‖Dφ − Gr‖ ≤ ε` (`exists_smooth_approx`). The mollifier is a normed bump `ρ`:
`φ = ρ ⋆ w`, and `Dφ = ρ ⋆ Gr` by the weak-gradient identity tested on `ρ(x − ·)`.

* `lintegral_conv_le`: Young's inequality in `L¹` for a normed bump, `∫ ‖ρ ⋆ h‖ ≤ ∫ ‖h‖`.
* `exists_rOut_lintegral_conv_sub_le`: `ρ ⋆ h → h` in `L¹` as the bump shrinks (density of
  continuous compactly supported functions, then uniform continuity).
* `fderiv_conv_eq`: `D(ρ ⋆ w) = ρ ⋆ Gr` pointwise.

The weak-gradient hypothesis has the shape of `KillingWeakRegularity3D.HasWeakGradOn`.
No mathematical novelty is claimed: this is the standard Friedrichs mollifier argument.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.WeakMollifier3D

open MeasureTheory Set Filter Topology Metric ContinuousLinearMap
open scoped ENNReal Convolution ContDiff Pointwise

/-- Euclidean `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- The mollification `ρ ⋆ h` by the normed bump `ρ = φ.normed`. -/
abbrev moll (φ : ContDiffBump (0 : E3)) (h : E3 → W) : E3 → W :=
  φ.normed volume ⋆[lsmul ℝ ℝ, volume] h

omit [CompleteSpace W] in
/-- **Young's inequality in `L¹`** for a normed bump. -/
theorem lintegral_conv_le (φ : ContDiffBump (0 : E3)) {h : E3 → W}
    (hh : AEStronglyMeasurable h volume) :
    ∫⁻ x, ‖moll φ h x‖ₑ ≤ ∫⁻ x, ‖h x‖ₑ := by
  have hφm : AEStronglyMeasurable (φ.normed volume) volume :=
    (φ.continuous_normed).aestronglyMeasurable
  have hint := (hφm.convolution_integrand (lsmul ℝ ℝ) hh (μ := volume) (ν := volume)).eNorm
  calc ∫⁻ x, ‖moll φ h x‖ₑ
      ≤ ∫⁻ x, ∫⁻ t, ‖lsmul ℝ ℝ (φ.normed volume t) (h (x - t))‖ₑ :=
        lintegral_mono fun x => eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ t, ∫⁻ x, ‖lsmul ℝ ℝ (φ.normed volume t) (h (x - t))‖ₑ :=
        lintegral_lintegral_swap hint
    _ = ∫⁻ t, ENNReal.ofReal (φ.normed volume t) * ∫⁻ x, ‖h x‖ₑ := by
        congr 1; ext t
        simp only [lsmul_apply, eNorm_smul]
        rw [lintegral_const_mul' _ _ eNorm_ne_top,
          lintegral_sub_right_eq_self (fun x => ‖h x‖ₑ) t,
          Real.eNorm_of_nonneg (φ.nonneg_normed t)]
    _ = ∫⁻ x, ‖h x‖ₑ := by
        rw [lintegral_mul_const _ φ.continuous_normed.measurable.ennreal_ofReal,
          ← ofReal_integral_eq_lintegral_ofReal φ.integrable_normed
            (Eventually.of_forall φ.nonneg_normed), φ.integral_normed, ENNReal.ofReal_one,
          one_mul]

/-- **`ρ ⋆ h → h` in `L¹`** as the bump shrinks: for every `ε > 0` there is `δ > 0` such that every
normed bump of outer radius at most `δ` mollifies `h` to within `ε` in `L¹`. -/
theorem exists_rOut_lintegral_conv_sub_le {h : E3 → W} (hh : Integrable h) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) : ∃ δ > 0, ∀ φ : ContDiffBump (0 : E3), φ.rOut ≤ δ →
      ∫⁻ x, ‖moll φ h x - h x‖ₑ ≤ ε := by
  have hε3 : ε / 3 ≠ 0 := by simpa using hε
  obtain ⟨c, hcs, hhc, hcc, hci⟩ := hh.exists_hasCompactSupport_lintegral_sub_le hε3
  set K := tsupport c + closedBall (0 : E3) 1
  have hK : IsCompact K := hcs.isCompact.add (isCompact_closedBall 0 1)
  obtain ⟨η, hη0, hηK⟩ := ENNReal.exists_nnreal_pos_mul_lt (hK.measure_lt_top (μ := volume)).ne hε3
  obtain ⟨δ₁, hδ₁, hδ₁c⟩ := Metric.uniformContinuous_iff.1
    (hcs.uniformContinuous_of_continuous hcc) (η : ℝ) (by exact_mod_cast hη0)
  refine ⟨min δ₁ 1, lt_min hδ₁ one_pos, fun φ hφ => ?_⟩
  have hcf := φ.hasCompactSupport_normed (μ := volume)
  have hφc := φ.continuous_normed (μ := volume)
  -- additivity of the convolution
  have hsplit : moll φ h = moll φ (h - c) + moll φ c := by
    have := (hcf.convolutionExists_left (lsmul ℝ ℝ) hφc (hh.sub hci).locallyIntegrable).distrib_add
      (hcf.convolutionExists_left (lsmul ℝ ℝ) hφc hci.locallyIntegrable)
    simpa using this
  -- the middle term is small and supported in `K`
  have hmid : ∀ x, ‖moll φ c x - c x‖ₑ ≤ K.indicator (fun _ => (η : ℝ≥0∞)) x := by
    intro x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, ← eDist_eq_eNorm_sub, edist_dist, ← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal (φ.dist_normed_convolution_le hcc.aestronglyMeasurable
        fun y hy => (hδ₁c ?_).le)
      exact lt_of_lt_of_le (mem_ball.1 hy) (hφ.trans (min_le_left _ _))
    · have hc0 : c x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx
        (subset_add_left _ (by simp) h)
      have hm0 : moll φ c x = 0 := by
        by_contra hne
        have h1 := support_convolution_subset (lsmul ℝ ℝ) (μ := volume) hne
        rw [φ.support_normed_eq] at h1
        obtain ⟨a, ha, b, hb, rfl⟩ := h1
        refine hx ⟨b, subset_tsupport _ hb, a, ?_, add_comm _ _⟩
        have : ‖a‖ < φ.rOut := by simpa using ha
        simpa using (this.le.trans (hφ.trans (min_le_right _ _)))
      simp [hc0, hm0]
  -- the three terms
  have hm1 : AEMeasurable (fun x => ‖moll φ (h - c) x‖ₑ) volume :=
    (hcf.continuous_convolution_left (lsmul ℝ ℝ) hφc
      (hh.sub hci).locallyIntegrable).eNorm.measurable.aemeasurable
  have hm2 : AEMeasurable (fun x => ‖moll φ c x - c x‖ₑ) volume :=
    ((hcf.continuous_convolution_left (lsmul ℝ ℝ) hφc
      hci.locallyIntegrable).sub hcc).eNorm.measurable.aemeasurable
  calc ∫⁻ x, ‖moll φ h x - h x‖ₑ
      ≤ ∫⁻ x, (‖moll φ (h - c) x‖ₑ + ‖moll φ c x - c x‖ₑ + ‖h x - c x‖ₑ) := by
        refine lintegral_mono fun x => ?_
        rw [hsplit, Pi.add_apply]
        calc ‖moll φ (h - c) x + moll φ c x - h x‖ₑ
            = ‖moll φ (h - c) x + (moll φ c x - c x) + (c x - h x)‖ₑ := by congr 1; abel
          _ ≤ _ := by
            refine (eNorm_add_le _ _).trans ?_
            rw [eNorm_sub_rev (c x)]
            gcongr
            exact eNorm_add_le _ _
    _ = (∫⁻ x, ‖moll φ (h - c) x‖ₑ) + (∫⁻ x, ‖moll φ c x - c x‖ₑ) + ∫⁻ x, ‖h x - c x‖ₑ := by
        rw [lintegral_add_left' (f := fun x => ‖moll φ (h - c) x‖ₑ + ‖moll φ c x - c x‖ₑ)
          (hm1.add hm2), lintegral_add_left' hm1]
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by
        refine add_le_add (add_le_add ?_ ?_) hhc
        · exact (lintegral_conv_le φ (hh.sub hci).aestronglyMeasurable).trans (by simpa using hhc)
        · calc ∫⁻ x, ‖moll φ c x - c x‖ₑ ≤ ∫⁻ x, K.indicator (fun _ => (η : ℝ≥0∞)) x :=
                lintegral_mono hmid
            _ = η * volume K := by
                rw [lintegral_indicator_const hK.measurableSet]
            _ ≤ ε / 3 := hηK.le
    _ = ε := ENNReal.add_thirds ε

/-- **The weak-gradient identity on `U`**, in the shape of `KillingWeakRegularity3D.HasWeakGradOn`
(with `E := ℝ³`). -/
def WeakGradOn (w : E3 → W) (Gr : E3 → E3 →L[ℝ] W) (U : Set E3) : Prop :=
  ∀ ψ : E3 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U → ∀ e : E3,
    ∫ x, fderiv ℝ ψ x e • w x = -∫ x, ψ x • Gr x e

omit [CompleteSpace W] in
/-- **`D(ρ ⋆ w) = ρ ⋆ Gr`**: for `w`, `Gr` integrable, vanishing where `R₀ < ‖z‖`, with `Gr` the
weak gradient of `w` on the ball `‖z‖ < R`, and a bump with `R₀ + 2 rOut < R`. -/
theorem fderiv_moll_eq {R₀ R : ℝ} {w : E3 → W} {Gr : E3 → E3 →L[ℝ] W} (hw : Integrable w)
    (hG : Integrable Gr) (hw0 : ∀ z : E3, R₀ < ‖z‖ → w z = 0)
    (hG0 : ∀ z : E3, R₀ < ‖z‖ → Gr z = 0) (hweak : WeakGradOn w Gr (ball 0 R))
    (φ : ContDiffBump (0 : E3)) (hφ : R₀ + 2 * φ.rOut < R) (x : E3) :
    fderiv ℝ (moll φ w) x = moll φ Gr x := by
  set ρ := φ.normed volume
  have hcf : HasCompactSupport ρ := φ.hasCompactSupport_normed
  have hρ1 : ContDiff ℝ 1 ρ := φ.contDiff_normed
  have hd := hcf.hasFDerivAt_convolution_left (lsmul ℝ ℝ) hρ1 hw.locallyIntegrable x
  rw [hd.fderiv]
  ext1 e
  have hex1 := (hcf.fderiv ℝ).convolutionExists_left ((lsmul ℝ ℝ).precompL E3)
    (hρ1.continuous_fderiv one_ne_zero) hw.locallyIntegrable x
  have hex2 := hcf.convolutionExists_left (lsmul ℝ ℝ) φ.continuous_normed hG.locallyIntegrable x
  rw [convolution_def]
  change _ = (∫ t, lsmul ℝ ℝ (ρ t) (Gr (x - t)) : E3 →L[ℝ] W) e
  rw [integral_apply hex1, integral_apply hex2]
  simp only [precompL_apply, lsmul_apply, smul_apply]
  have hsupp : ∀ t, t ∉ closedBall (0 : E3) φ.rOut → ρ t = 0 ∧ fderiv ℝ ρ t = 0 := by
    intro t ht
    have ht' : t ∉ tsupport ρ := by rwa [φ.tsupport_normed_eq]
    exact ⟨image_eq_zero_of_notMem_tsupport ht', fderiv_of_notMem_tsupport (𝕜 := ℝ) ht'⟩
  by_cases hx : ‖x‖ + φ.rOut < R
  · -- the test function `ψ = ρ(x − ·)` lies in the ball
    set ψ : E3 → ℝ := fun y => ρ (x - y)
    have hψs : ∀ y, y ∉ closedBall x φ.rOut → ψ y = 0 := fun y hy =>
      (hsupp _ (by simpa [dist_eq_norm, norm_sub_rev] using hy)).1
    have hψc : ContDiff ℝ ∞ ψ :=
      (φ.contDiff_normed (n := ⊤)).comp (contDiff_const.sub contDiff_id)
    have hψk : HasCompactSupport ψ :=
      HasCompactSupport.intro (isCompact_closedBall x φ.rOut) hψs
    have hψt : tsupport ψ ⊆ ball 0 R := by
      refine (closure_minimal (s := Function.support ψ) (t := closedBall x φ.rOut)
        (fun y (hy : ψ y ≠ 0) => ?_) isClosed_closedBall).trans fun y hy => ?_
      · by_contra h; exact hy (hψs y h)
      · rw [mem_closedBall, dist_eq_norm] at hy
        rw [mem_ball_zero_iff]
        calc ‖y‖ = ‖x - (x - y)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
          _ < R := by rw [norm_sub_rev]; linarith
    have hdψ : ∀ y, fderiv ℝ ψ y e = -fderiv ℝ ρ (x - y) e := by
      intro y
      have h1 : HasFDerivAt (fun y : E3 => x - y) (0 - ContinuousLinearMap.id ℝ E3) y :=
        (hasFDerivAt_const x y).sub (hasFDerivAt_id y)
      have h2 : HasFDerivAt ψ ((fderiv ℝ ρ (x - y)).comp (0 - ContinuousLinearMap.id ℝ E3)) y :=
        ((hρ1.differentiable one_ne_zero (x - y)).hasFDerivAt).comp y h1
      rw [h2.fderiv]
      simp
    have hW := hweak ψ hψc hψk hψt e
    simp only [hdψ, neg_smul, integral_neg, neg_inj] at hW
    rw [← integral_sub_left_eq_self _ volume x] at hW
    conv_rhs at hW => rw [← integral_sub_left_eq_self _ volume x]
    simpa [ψ, sub_sub_cancel] using hW
  · -- far from the ball both integrands vanish
    push Not at hx
    have hfar : ∀ t : E3, t ∈ closedBall (0 : E3) φ.rOut → R₀ < ‖x - t‖ := by
      intro t ht
      rw [mem_closedBall_zero_iff] at ht
      have := norm_sub_norm_le x t
      linarith
    have h1 : ∀ t, fderiv ℝ ρ t e • w (x - t) = 0 := by
      intro t
      by_cases ht : t ∈ closedBall (0 : E3) φ.rOut
      · simp [hw0 _ (hfar t ht)]
      · simp [(hsupp t ht).2]
    have h2 : ∀ t, ρ t • Gr (x - t) e = 0 := by
      intro t
      by_cases ht : t ∈ closedBall (0 : E3) φ.rOut
      · simp [hG0 _ (hfar t ht)]
      · simp [(hsupp t ht).1]
    simp [h1, h2]

/-- **Smooth approximation of a compactly supported weak potential in `L¹`.** -/
theorem exists_smooth_approx {R₀ R : ℝ} (hR : R₀ < R) {w : E3 → W} {Gr : E3 → E3 →L[ℝ] W}
    (h0 : ∀ᵐ z ∂volume, z ∉ closedBall (0 : E3) R₀ → w z = 0 ∧ Gr z = 0)
    (hwi : IntegrableOn w (closedBall 0 R₀)) (hGi : IntegrableOn Gr (closedBall 0 R₀))
    (hweak : WeakGradOn w Gr (ball 0 R)) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ φ : E3 → W, ContDiff ℝ 1 φ ∧ tsupport φ ⊆ ball 0 R ∧
      (∫⁻ z, ‖φ z - w z‖ₑ) + ∫⁻ z, ‖fderiv ℝ φ z - Gr z‖ₑ ≤ ε := by
  set B := closedBall (0 : E3) R₀
  set wt := B.indicator w
  set Gt := B.indicator Gr
  have hwt : wt =ᵐ[volume] w := by
    filter_upwards [h0] with z hz
    by_cases hzB : z ∈ B
    · simp [wt, indicator_of_mem hzB]
    · simp [wt, indicator_of_notMem hzB, (hz hzB).1]
  have hGt : Gt =ᵐ[volume] Gr := by
    filter_upwards [h0] with z hz
    by_cases hzB : z ∈ B
    · simp [Gt, indicator_of_mem hzB]
    · simp [Gt, indicator_of_notMem hzB, (hz hzB).2]
  have hwti : Integrable wt := (integrable_indicator_iff measurableSet_closedBall).2 hwi
  have hGti : Integrable Gt := (integrable_indicator_iff measurableSet_closedBall).2 hGi
  have hw0 : ∀ z : E3, R₀ < ‖z‖ → wt z = 0 := fun z hz =>
    indicator_of_notMem (by simpa [B] using hz) _
  have hG0 : ∀ z : E3, R₀ < ‖z‖ → Gt z = 0 := fun z hz =>
    indicator_of_notMem (by simpa [B] using hz) _
  have hweakt : WeakGradOn wt Gt (ball 0 R) := by
    intro ψ h1 h2 h3 e
    have e1 : ∫ x, fderiv ℝ ψ x e • wt x = ∫ x, fderiv ℝ ψ x e • w x :=
      integral_congr_ae (hwt.mono fun z hz => by simp only [hz])
    have e2 : ∫ x, ψ x • Gt x e = ∫ x, ψ x • Gr x e :=
      integral_congr_ae (hGt.mono fun z hz => by simp only [hz])
    rw [e1, e2]
    exact hweak ψ h1 h2 h3 e
  have hε2 : ε / 2 ≠ 0 := by simpa using hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_rOut_lintegral_conv_sub_le hwti hε2
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_rOut_lintegral_conv_sub_le hGti hε2
  set δ := min (min δ₁ δ₂) ((R - R₀) / 3)
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (by linarith)
  set φb : ContDiffBump (0 : E3) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  have hrO : φb.rOut = δ := rfl
  have hδ3 : δ ≤ (R - R₀) / 3 := min_le_right _ _
  have hcf : HasCompactSupport (φb.normed volume) := φb.hasCompactSupport_normed
  refine ⟨moll φb wt, hcf.contDiff_convolution_left (lsmul ℝ ℝ) φb.contDiff_normed
    hwti.locallyIntegrable, ?_, ?_⟩
  · -- the support
    have hs : Function.support (moll φb wt) ⊆ closedBall 0 (R₀ + δ) := by
      refine (support_convolution_subset (lsmul ℝ ℝ) (μ := volume)).trans ?_
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [φb.support_normed_eq, mem_ball_zero_iff, hrO] at ha
      have hb' : b ∈ B := Set.support_indicator_subset hb
      rw [mem_closedBall_zero_iff] at hb' ⊢
      calc ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le _ _
        _ ≤ R₀ + δ := by linarith
    refine (closure_minimal hs isClosed_closedBall).trans fun y hy => ?_
    rw [mem_closedBall_zero_iff] at hy
    rw [mem_ball_zero_iff]; linarith
  · -- the two errors
    have hd : ∀ z, fderiv ℝ (moll φb wt) z = moll φb Gt z := fun z =>
      fderiv_moll_eq hwti hGti hw0 hG0 hweakt φb (by rw [hrO]; linarith) z
    have e1 : ∫⁻ z, ‖moll φb wt z - w z‖ₑ = ∫⁻ z, ‖moll φb wt z - wt z‖ₑ :=
      lintegral_congr_ae (hwt.mono fun z hz => by simp only [hz])
    have e2 : ∫⁻ z, ‖fderiv ℝ (moll φb wt) z - Gr z‖ₑ = ∫⁻ z, ‖moll φb Gt z - Gt z‖ₑ :=
      lintegral_congr_ae (hGt.mono fun z hz => by simp only [hd, hz])
    rw [e1, e2, ← ENNReal.add_halves ε]
    exact add_le_add (h₁ φb (hrO.le.trans ((min_le_left _ _).trans (min_le_left _ _))))
      (h₂ φb (hrO.le.trans ((min_le_left _ _).trans (min_le_right _ _))))

end MathlibExt.Analysis.Scattering.WeakMollifier3D
