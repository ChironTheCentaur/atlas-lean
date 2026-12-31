/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatPoincare3D

/-!
# The slab Poincaré estimate on `{x > η}` (tensor rigidity, collar constants CC3)

PARTIAL. #1703's scattering Poincaré estimate (`ScatPoincare3D.scat_poincare`) rerun with a weight
`θ` that is nondecreasing along `V₀` and constant along `V₁, V₂` (`SlabWeight`). The weight enters
the two commutator identities only through `V₀ θ ≥ 0`, which has the good sign, and `V_i θ = 0`:

* `re_integral_conj_frame_w`: `2 Re ∫ θ conj a · V_i a = -∫ (div_{μ_r}(V_i) θ + V_i θ) |a|²`;
* `step_zero_w`, `step_i_w`, `scat_poincare_w`: the steps of #1703 with every integral weighted
  by `θ`, and the same constants: `∫ θ ‖v‖² ≤ (100 / F²) ∫ θ ‖dsF v‖²` under `8 D ≤ F`,
  `348 G² ≤ F²`.

Not yet done: graph limits, the limit `θ ↑ 1_{x > η}`, and the class constants (`OuterPoincareDsF`).

No mathematical novelty is claimed; the method is #1703's (Stefanov–Uhlmann–Vasy).
-/

@[expose] public section

open MeasureTheory Set Filter Topology Real ComplexConjugate
open scoped ENNReal NNReal

noncomputable section

namespace MathlibExt.Analysis.Scattering.CollarSlabPoincare3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.ScatPoincare3D

variable {ch : ScatChart}

/-- A **slab weight**: `C¹` on the region, `0 ≤ θ ≤ 1`, `V₀ θ ≥ 0` and `V_i θ = 0` (`i ≠ 0`). -/
structure SlabWeight (ch : ScatChart) (θ : E3 → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 1 θ ch.region
  nonneg : ∀ z, 0 ≤ θ z
  le_one : ∀ z, θ z ≤ 1
  frame0 : ∀ z ∈ ch.region, 0 ≤ fderiv ℝ θ z (ch.frame z 0)
  framei : ∀ z ∈ ch.region, ∀ i, i ≠ 0 → fderiv ℝ θ z (ch.frame z i) = 0

variable {θ : E3 → ℝ}

lemma SlabWeight.continuousOn (hθ : SlabWeight ch θ) : ContinuousOn θ ch.region :=
  hθ.contDiffOn.continuousOn

lemma SlabWeight.continuousOn_frame (hθ : SlabWeight ch θ) (i : Fin 3) :
    ContinuousOn (fun z => fderiv ℝ θ z (ch.frame z i)) ch.region :=
  (hθ.contDiffOn.continuousOn_fderiv_of_isOpen ch.isOpen_region le_rfl).clm_apply
    (ch.contDiff_frame i).continuous.continuousOn

/-- The derivative of `θ · conj a` along `u`, on the region. -/
lemma fderiv_weight_conj (hθ : SlabWeight ch θ) {a : E3 → ℂ} (ha : ContDiff ℝ 1 a) {z : E3}
    (hz : z ∈ ch.region) (u : E3) :
    fderiv ℝ (fun z => (θ z : ℂ) * conj (a z)) z u =
      (fderiv ℝ θ z u : ℂ) * conj (a z) + (θ z : ℂ) * conj (fderiv ℝ a z u) := by
  have hθd : DifferentiableAt ℝ θ z :=
    (hθ.contDiffOn.differentiableOn one_ne_zero z hz).differentiableAt
      (ch.isOpen_region.mem_nhds hz)
  have h1 : HasFDerivAt (fun z => (θ z : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ θ z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hθd.hasFDerivAt
  have hcd : DifferentiableAt ℝ (fun z => conj (a z)) z :=
    ((Complex.conjCLE.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp ha).differentiable
      one_ne_zero z
  have h2 := hcd.hasFDerivAt
  rw [(h1.fun_mul h2).fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul,
    fderiv_conj_apply (ha.differentiable one_ne_zero z)]
  ring

/-- **The weighted commutator identity**:
`2 Re ∫ θ conj a · V_i a dμ_r = -∫ (div_{μ_r}(V_i) θ + V_i θ) |a|² dμ_r`. -/
theorem re_integral_conj_frame_w (hθ : SlabWeight ch θ) (r : ℝ) (i : Fin 3) {a : E3 → ℂ}
    (ha : ContDiff ℝ 1 a) (hac : HasCompactSupport a) (has : tsupport a ⊆ ch.region) :
    (∫ z, (θ z : ℂ) * (conj (a z) * fderiv ℝ a z (ch.frame z i)) ∂ch.measureF r).re =
      -(1 / 2) * ∫ z, (divW ch r i z * θ z + fderiv ℝ θ z (ch.frame z i)) * ‖a z‖ ^ 2
        ∂ch.measureF r := by
  have hK : IsCompact (tsupport a) := hac
  have hcb : ContDiff ℝ 1 fun z => conj (a z) :=
    (Complex.conjCLE.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp ha
  have hθC : ContDiffOn ℝ 1 (fun z => (θ z : ℂ)) ch.region :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hθ.contDiffOn
  have hb : ContDiffOn ℝ 1 (fun z => (θ z : ℂ) * conj (a z)) ch.region :=
    hθC.mul hcb.contDiffOn
  have hda : ContinuousOn (fun z => fderiv ℝ a z (ch.frame z i)) ch.region :=
    ((ha.continuous_fderiv one_ne_zero).clm_apply (ch.contDiff_frame i).continuous).continuousOn
  have h0 : ∀ z ∉ tsupport a, a z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  have hθc := hθ.continuousOn
  have hθf := hθ.continuousOn_frame i
  have hI1 : Integrable (fun z => (θ z : ℂ) * (conj (a z) * fderiv ℝ a z (ch.frame z i)))
      (ch.measureF r) :=
    integrable_measureF ch r hK has ((Complex.continuous_ofReal.comp_continuousOn hθc).mul
      (hcb.continuous.continuousOn.mul hda)) fun z hz => by simp [h0 z hz]
  have hI2 : Integrable (fun z => (θ z : ℂ) * (a z * conj (fderiv ℝ a z (ch.frame z i))))
      (ch.measureF r) :=
    integrable_measureF ch r hK has ((Complex.continuous_ofReal.comp_continuousOn hθc).mul
      (ha.continuous.continuousOn.mul (Complex.continuous_conj.comp_continuousOn hda)))
      fun z hz => by simp [h0 z hz]
  have hI3 : Integrable (fun z => (((divW ch r i z * θ z + fderiv ℝ θ z (ch.frame z i)) *
      ‖a z‖ ^ 2 : ℝ) : ℂ)) (ch.measureF r) :=
    integrable_measureF ch r hK has (Complex.continuous_ofReal.comp_continuousOn
      ((((continuousOn_divW ch r i).mul hθc).add hθf).mul
        (ha.continuous.norm.pow 2).continuousOn)) fun z hz => by simp [h0 z hz]
  have hibp := integral_frame_mul ch r i ha hac has hb
  have hrw : ∀ z, a z * (fderiv ℝ (fun z => (θ z : ℂ) * conj (a z)) z (ch.frame z i) +
      (divW ch r i z : ℂ) * ((θ z : ℂ) * conj (a z))) =
      (θ z : ℂ) * (a z * conj (fderiv ℝ a z (ch.frame z i))) +
        (((divW ch r i z * θ z + fderiv ℝ θ z (ch.frame z i)) * ‖a z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    by_cases hz : z ∈ ch.region
    · rw [fderiv_weight_conj hθ ha hz]
      have hm : a z * conj (a z) = ((‖a z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj']; push_cast; ring
      push_cast at hm ⊢
      linear_combination ((divW ch r i z : ℂ) * (θ z : ℂ) +
        (fderiv ℝ θ z (ch.frame z i) : ℂ)) * hm
    · have : a z = 0 := h0 z fun h => hz (has h)
      simp [this]
  simp_rw [hrw] at hibp
  rw [integral_add hI2 hI3, integral_complex_ofReal] at hibp
  have hX : ∫ z, fderiv ℝ a z (ch.frame z i) * ((θ z : ℂ) * conj (a z)) ∂ch.measureF r =
      ∫ z, (θ z : ℂ) * (conj (a z) * fderiv ℝ a z (ch.frame z i)) ∂ch.measureF r := by
    congr 1; funext z; ring
  have hc : ∫ z, (θ z : ℂ) * (a z * conj (fderiv ℝ a z (ch.frame z i))) ∂ch.measureF r =
      conj (∫ z, (θ z : ℂ) * (conj (a z) * fderiv ℝ a z (ch.frame z i)) ∂ch.measureF r) := by
    rw [← integral_conj]; congr 1; funext z; simp
  rw [hX, hc] at hibp
  have := congrArg Complex.re hibp
  simp only [Complex.neg_re, Complex.add_re, Complex.conj_re, Complex.ofReal_re] at this
  linarith

/-! ## The weighted steps -/

variable {v : E3 → Vec3C}

lemma SlabWeight.integrable (hθ : SlabWeight ch θ) (hv : ch.IsTestField v) (r : ℝ)
    {h : E3 → ℝ} (hh : ContinuousOn h ch.region) (h0 : ∀ z ∉ tsupport v, h z = 0) :
    Integrable (fun z => θ z * h z) (ch.measureF r) :=
  test_integrable hv r (hθ.continuousOn.mul hh) fun z hz => by simp [h0 z hz]

/-- **Weighted step 0**: `F² ∫ θ|v₀|² ≤ (F D / 2 + F² / 4) ∫ θ|v₀|² + 2 ∫ θ‖dsF v‖²
  + 6 G² ∫ θ‖v‖²`. The term `-½ ∫ V₀θ |v₀|²` is dropped: it is `≤ 0`. -/
theorem step_zero_w {r G D F : ℝ} (h : Aligned ch r G D) (hθ : SlabWeight ch θ) (hF : 0 < F)
    (hv : ch.IsTestField v) :
    F ^ 2 * ∫ z, θ z * ‖v z 0‖ ^ 2 ∂ch.measureF r ≤
      F * D / 2 * ∫ z, θ z * ‖v z 0‖ ^ 2 ∂ch.measureF r +
        F ^ 2 / 4 * ∫ z, θ z * ‖v z 0‖ ^ 2 ∂ch.measureF r +
        2 * ∫ z, θ z * ‖ch.dsF F v z‖ ^ 2 ∂ch.measureF r +
        6 * G ^ 2 * ∫ z, θ z * ‖v z‖ ^ 2 ∂ch.measureF r := by
  obtain ⟨hc, hcs, hsj⟩ := test_comp hv 0
  have hv1 := test_contDiff_one hv
  have h0 : ∀ z ∉ tsupport v, v z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  set μ := ch.measureF r
  set b : E3 → ℂ := fun z => unsym (ch.dsF F v z) 0 0 + Γt ch v 0 0 z with hb
  have hbC : ContinuousOn b ch.region :=
    ((ScatCollarPoincare3D.continuous_unsym 0 0).comp_continuousOn
      (ScatCollarPoincare3D.continuousOn_dsF ch F hv1)).add (continuous_finsetSum _ fun k _ =>
        (Complex.continuous_ofReal.comp (((ch.contDiff_Γ k 0 0).continuous.add
          (ch.contDiff_Γ k 0 0).continuous).div_const 2)).mul
            ((PiLp.continuous_apply 2 _ k).comp hv1.continuous)).continuousOn
  have hθC : ContinuousOn (fun z => (θ z : ℂ)) ch.region :=
    Complex.continuous_ofReal.comp_continuousOn hθ.continuousOn
  have hI1 : Integrable (fun z => (θ z : ℂ) * (conj (v z 0) * b z)) μ :=
    test_integrable hv r (hθC.mul ((Complex.continuous_conj.comp hc.continuous).continuousOn.mul
      hbC)) fun z hz => by simp [h0 z hz]
  have hIn0 : Integrable (fun z => θ z * ‖v z 0‖ ^ 2) μ :=
    hθ.integrable hv r (hc.continuous.norm.pow 2).continuousOn fun z hz => by simp [h0 z hz]
  have hIN : Integrable (fun z => θ z * ‖v z‖ ^ 2) μ :=
    hθ.integrable hv r (hv1.continuous.norm.pow 2).continuousOn fun z hz => by simp [h0 z hz]
  have hIS : Integrable (fun z => θ z * ‖ch.dsF F v z‖ ^ 2) μ :=
    hθ.integrable hv r ((ScatCollarPoincare3D.continuousOn_dsF ch F hv1).norm.pow 2) fun z hz => by
      simp [ch.dsF_eq_zero_of_notMem F hz]
  have hID : Integrable (fun z => (divW ch r 0 z * θ z + fderiv ℝ θ z (ch.frame z 0)) *
      ‖v z 0‖ ^ 2) μ :=
    test_integrable hv r ((((continuousOn_divW ch r 0).mul hθ.continuousOn).add
      (hθ.continuousOn_frame 0)).mul (hc.continuous.norm.pow 2).continuousOn)
      fun z hz => by simp [h0 z hz]
  have hIre : Integrable (fun z => θ z * (conj (v z 0) * b z).re) μ := by
    refine hI1.re.congr (Eventually.of_forall fun z => ?_)
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
  -- the pointwise identity `θ conj v₀ · V₀ v₀ = θ conj v₀ · b + θ F |v₀|²`
  have hpt : ∀ z, (θ z : ℂ) * (conj (v z 0) * fderiv ℝ (fun z => v z 0) z (ch.frame z 0)) =
      (θ z : ℂ) * (conj (v z 0) * b z) + ((F * (θ z * ‖v z 0‖ ^ 2) : ℝ) : ℂ) := by
    intro z
    by_cases hz : z ∈ ch.region
    · have h00 := h.dsF_00 F hz (hv1.differentiable one_ne_zero z)
      simp only [ScatChart.frameD] at h00
      have hcm := Complex.conj_mul' (v z 0)
      simp only [hb, h00]
      push_cast
      rw [← hcm]
      ring
    · simp [test_eq_zero hv hz]
  have hX := re_integral_conj_frame_w hθ r 0 hc hcs hsj
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_add hI1
    (by simpa using (hIn0.const_mul F).ofReal (𝕜 := ℂ)), Complex.add_re,
    integral_complex_ofReal, Complex.ofReal_re, integral_const_mul] at hX
  have hre : (∫ z, (θ z : ℂ) * (conj (v z 0) * b z) ∂μ).re =
      ∫ z, θ z * (conj (v z 0) * b z).re ∂μ := by
    have e := integral_re hI1
    simp only [RCLike.re_to_complex] at e
    rw [← e]
    congr 1; funext z
    simp only [Complex.re_ofReal_mul]
  rw [hre] at hX
  have hD1 : -(1 / 2) * ∫ z, (divW ch r 0 z * θ z + fderiv ℝ θ z (ch.frame z 0)) *
      ‖v z 0‖ ^ 2 ∂μ ≤ D / 2 * ∫ z, θ z * ‖v z 0‖ ^ 2 ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono (hID.const_mul _) (hIn0.const_mul _) fun z => ?_
    by_cases hz : z ∈ ch.region
    · have := h.divW_le z hz 0
      have hn := sq_nonneg ‖v z 0‖
      have ht := hθ.nonneg z
      have hf := hθ.frame0 z hz
      have hdv : -divW ch r 0 z * θ z ≤ D * θ z :=
        mul_le_mul_of_nonneg_right (by linarith [neg_abs_le (divW ch r 0 z)]) ht
      simp only
      nlinarith [mul_nonneg hf hn, mul_le_mul_of_nonneg_right hdv hn]
    · simp [test_eq_zero hv hz]
  have hB : ∫ z, -(F * (θ z * (conj (v z 0) * b z).re)) ∂μ ≤
      F ^ 2 / 4 * ∫ z, θ z * ‖v z 0‖ ^ 2 ∂μ + 2 * ∫ z, θ z * ‖ch.dsF F v z‖ ^ 2 ∂μ +
        6 * G ^ 2 * ∫ z, θ z * ‖v z‖ ^ 2 ∂μ := by
    rw [← integral_lin3 hIn0 hIS hIN]
    refine integral_mono (hIre.const_mul F).neg ((((hIn0.const_mul _).add (hIS.const_mul _)).add
      (hIN.const_mul _))) fun z => ?_
    by_cases hz : z ∈ ch.region
    · have hre := neg_re_conj_mul_le (v z 0) (b z)
      have hy := young F ‖v z 0‖ ‖b z‖ (c := 1 / 4) (by norm_num)
      have hbn : ‖b z‖ ≤ ‖ch.dsF F v z‖ + ‖Γt ch v 0 0 z‖ :=
        (norm_add_le _ _).trans (by gcongr; exact ScatCollarPoincare3D.norm_unsym_le _ 0 0)
      have hΓ := h.norm_Γt_sq v hz 0 0
      have hb0 := norm_nonneg (b z)
      have hs0 := norm_nonneg (ch.dsF F v z)
      have hg0 := norm_nonneg (Γt ch v 0 0 z)
      have hbsq : ‖b z‖ ^ 2 ≤ 2 * ‖ch.dsF F v z‖ ^ 2 + 2 * ‖Γt ch v 0 0 z‖ ^ 2 := by
        nlinarith [sq_nonneg (‖ch.dsF F v z‖ - ‖Γt ch v 0 0 z‖)]
      have hp : -(F * (conj (v z 0) * b z).re) ≤ F ^ 2 / 4 * ‖v z 0‖ ^ 2 +
          2 * ‖ch.dsF F v z‖ ^ 2 + 6 * G ^ 2 * ‖v z‖ ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hre hF.le]
      have ht := hθ.nonneg z
      have := mul_le_mul_of_nonneg_left hp ht
      simp only
      nlinarith
    · simp [test_eq_zero hv hz, ch.dsF_eq_zero_of_notMem F fun h' => hz (hv.2.2 h')]
  have hneg : ∫ z, -(F * (θ z * (conj (v z 0) * b z).re)) ∂μ =
      -(F * ∫ z, θ z * (conj (v z 0) * b z).re ∂μ) := by
    rw [integral_neg, integral_const_mul]
  rw [hneg] at hB
  have hFA : F * ∫ z, θ z * ‖v z 0‖ ^ 2 ∂μ = -(1 / 2) * ∫ z, (divW ch r 0 z * θ z +
      fderiv ℝ θ z (ch.frame z 0)) * ‖v z 0‖ ^ 2 ∂μ -
      ∫ z, θ z * (conj (v z 0) * b z).re ∂μ := by linarith
  have : F ^ 2 * ∫ z, θ z * ‖v z 0‖ ^ 2 ∂μ = F * (F * ∫ z, θ z * ‖v z 0‖ ^ 2 ∂μ) := by ring
  rw [this, hFA]
  have := mul_le_mul_of_nonneg_left hD1 hF.le
  nlinarith

/-- **Weighted step `i`** (`i = 1, 2`): #1703's `step_i` with every integral weighted by `θ`. The
cross term `θ V_i v₀ conj v_i` goes by parts along `V_i` exactly as there, because `V_i θ = 0`. -/
theorem step_i_w {r G D F : ℝ} (h : Aligned ch r G D) (hθ : SlabWeight ch θ) (hF : 0 < F)
    (hv : ch.IsTestField v) {i : Fin 3} (hi : i ≠ 0) :
    F ^ 2 * ∫ z, θ z * ‖v z i‖ ^ 2 ∂ch.measureF r ≤
      F * D / 2 * ∫ z, θ z * ‖v z i‖ ^ 2 ∂ch.measureF r +
        F ^ 2 / 8 * ∫ z, θ z * ‖v z i‖ ^ 2 ∂ch.measureF r +
        3 / 2 * D ^ 2 * ∫ z, θ z * ‖v z i‖ ^ 2 ∂ch.measureF r +
        F ^ 2 / 2 * ∫ z, θ z * ‖v z 0‖ ^ 2 ∂ch.measureF r +
        35 / 2 * ∫ z, θ z * ‖ch.dsF F v z‖ ^ 2 ∂ch.measureF r +
        105 / 2 * G ^ 2 * ∫ z, θ z * ‖v z‖ ^ 2 ∂ch.measureF r := by
  obtain ⟨hc, hcs, hsj⟩ := test_comp hv i
  obtain ⟨hc0, hcs0, hsj0⟩ := test_comp hv 0
  have hv1 := test_contDiff_one hv
  have h0 : ∀ z ∉ tsupport v, v z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  have hD0 := h.D_nonneg
  set μ := ch.measureF r
  have hΓC : ∀ a b : Fin 3, Continuous (Γt ch v a b) := fun a b =>
    continuous_finsetSum _ fun k _ => (Complex.continuous_ofReal.comp
      (((ch.contDiff_Γ k a b).continuous.add (ch.contDiff_Γ k b a).continuous).div_const 2)).mul
        ((PiLp.continuous_apply 2 _ k).comp hv1.continuous)
  have hsC : ∀ a b : Fin 3, ContinuousOn (fun z => unsym (ch.dsF F v z) a b) ch.region :=
    fun a b => (ScatCollarPoincare3D.continuous_unsym a b).comp_continuousOn
      (ScatCollarPoincare3D.continuousOn_dsF ch F hv1)
  set b : E3 → ℂ := fun z => 2 * (unsym (ch.dsF F v z) 0 i + Γt ch v 0 i z) with hb
  set c : E3 → ℂ := fun z => unsym (ch.dsF F v z) i i + Γt ch v i i z +
    (divW ch r i z : ℂ) * v z i with hcdef
  have hbC : ContinuousOn b ch.region :=
    continuousOn_const.mul ((hsC 0 i).add (hΓC 0 i).continuousOn)
  have hcC : ContinuousOn c ch.region :=
    ((hsC i i).add (hΓC i i).continuousOn).add ((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_divW ch r i)).mul hc.continuous.continuousOn)
  have hθC : ContinuousOn (fun z => (θ z : ℂ)) ch.region :=
    Complex.continuous_ofReal.comp_continuousOn hθ.continuousOn
  have hcj : Continuous fun z => conj (v z i) := Complex.continuous_conj.comp hc.continuous
  have hfi0 : Continuous fun z => fderiv ℝ (fun z => v z 0) z (ch.frame z i) :=
    (hc0.continuous_fderiv one_ne_zero).clm_apply (ch.contDiff_frame i).continuous
  -- integrable pieces
  have hIb : Integrable (fun z => (θ z : ℂ) * (conj (v z i) * b z)) μ :=
    test_integrable hv r (hθC.mul (hcj.continuousOn.mul hbC)) fun z hz => by simp [h0 z hz]
  have hIc : Integrable (fun z => (θ z : ℂ) * (v z 0 * conj (c z))) μ :=
    test_integrable hv r (hθC.mul (hc0.continuous.continuousOn.mul
      (Complex.continuous_conj.comp_continuousOn hcC))) fun z hz => by simp [h0 z hz]
  have hIfi0 : Integrable (fun z => (θ z : ℂ) *
      (fderiv ℝ (fun z => v z 0) z (ch.frame z i) * conj (v z i))) μ :=
    test_integrable hv r (hθC.mul (hfi0.mul hcj).continuousOn) fun z hz => by simp [h0 z hz]
  have hIn : ∀ j : Fin 3, Integrable (fun z => θ z * ‖v z j‖ ^ 2) μ := fun j =>
    hθ.integrable hv r ((test_comp hv j).1.continuous.norm.pow 2).continuousOn
      fun z hz => by simp [h0 z hz]
  have hIN : Integrable (fun z => θ z * ‖v z‖ ^ 2) μ :=
    hθ.integrable hv r (hv1.continuous.norm.pow 2).continuousOn fun z hz => by simp [h0 z hz]
  have hIS : Integrable (fun z => θ z * ‖ch.dsF F v z‖ ^ 2) μ :=
    hθ.integrable hv r ((ScatCollarPoincare3D.continuousOn_dsF ch F hv1).norm.pow 2)
      fun z hz => by simp [ch.dsF_eq_zero_of_notMem F hz]
  have hID : Integrable (fun z => (divW ch r 0 z * θ z + fderiv ℝ θ z (ch.frame z 0)) *
      ‖v z i‖ ^ 2) μ :=
    test_integrable hv r ((((continuousOn_divW ch r 0).mul hθ.continuousOn).add
      (hθ.continuousOn_frame 0)).mul (hc.continuous.norm.pow 2).continuousOn)
      fun z hz => by simp [h0 z hz]
  have hIFn : Integrable (fun z => F * (θ z * ‖v z i‖ ^ 2)) μ := (hIn i).const_mul F
  have hreW : ∀ {f : E3 → ℂ}, Integrable (fun z => (θ z : ℂ) * f z) μ →
      (∫ z, (θ z : ℂ) * f z ∂μ).re = ∫ z, θ z * (f z).re ∂μ := fun {f} hf => by
    have e := integral_re hf
    simp only [RCLike.re_to_complex] at e
    rw [← e]
    congr 1; funext z
    simp only [Complex.re_ofReal_mul]
  have hIbr : Integrable (fun z => θ z * (conj (v z i) * b z).re) μ :=
    hIb.re.congr (Eventually.of_forall fun z => by
      simp only [RCLike.re_to_complex, Complex.re_ofReal_mul])
  have hIcr : Integrable (fun z => θ z * (v z 0 * conj (c z)).re) μ :=
    hIc.re.congr (Eventually.of_forall fun z => by
      simp only [RCLike.re_to_complex, Complex.re_ofReal_mul])
  -- the pointwise identity for `θ conj v_i · V₀ v_i`
  have hpt : ∀ z, (θ z : ℂ) * (conj (v z i) * fderiv ℝ (fun z => v z i) z (ch.frame z 0)) =
      (θ z : ℂ) * (conj (v z i) * b z) + ((F * (θ z * ‖v z i‖ ^ 2) : ℝ) : ℂ) -
        (θ z : ℂ) * (fderiv ℝ (fun z => v z 0) z (ch.frame z i) * conj (v z i)) := by
    intro z
    by_cases hz : z ∈ ch.region
    · have h0i := h.dsF_0i F hz (hv1.differentiable one_ne_zero z) hi
      simp only [ScatChart.frameD] at h0i
      have hcm := Complex.conj_mul' (v z i)
      simp only [hb, h0i]
      push_cast
      rw [← hcm]
      ring
    · simp [test_eq_zero hv hz]
  have hX := re_integral_conj_frame_w hθ r 0 hc hcs hsj
  have hsplit : ∫ z, ((θ z : ℂ) * (conj (v z i) * b z) + ((F * (θ z * ‖v z i‖ ^ 2) : ℝ) : ℂ) -
      (θ z : ℂ) * (fderiv ℝ (fun z => v z 0) z (ch.frame z i) * conj (v z i))) ∂μ =
      ∫ z, (θ z : ℂ) * (conj (v z i) * b z) ∂μ + ((∫ z, F * (θ z * ‖v z i‖ ^ 2) ∂μ : ℝ) : ℂ) -
        ∫ z, (θ z : ℂ) * (fderiv ℝ (fun z => v z 0) z (ch.frame z i) * conj (v z i)) ∂μ := by
    have hIF' : Integrable (fun z => ((F * (θ z * ‖v z i‖ ^ 2) : ℝ) : ℂ)) μ := hIFn.ofReal
    rw [integral_sub (f := fun z => (θ z : ℂ) * (conj (v z i) * b z) +
      ((F * (θ z * ‖v z i‖ ^ 2) : ℝ) : ℂ)) (hIb.add hIF') hIfi0, integral_add hIb hIF',
      integral_complex_ofReal]
  rw [integral_congr_ae (Eventually.of_forall hpt), hsplit, Complex.sub_re, Complex.add_re,
    Complex.ofReal_re, integral_const_mul] at hX
  -- the cross term, by parts along `V_i`, with `V_i θ = 0`
  have hwb : ContDiffOn ℝ 1 (fun z => (θ z : ℂ) * conj (v z i)) ch.region :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hθ.contDiffOn).mul
      ((Complex.conjCLE.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp hc).contDiffOn
  have hY := integral_frame_mul ch r i hc0 hcs0 hsj0 hwb
  have hpt1 : ∀ z, fderiv ℝ (fun z => v z 0) z (ch.frame z i) * ((θ z : ℂ) * conj (v z i)) =
      (θ z : ℂ) * (fderiv ℝ (fun z => v z 0) z (ch.frame z i) * conj (v z i)) := fun z => by ring
  have hpt2 : ∀ z, v z 0 * (fderiv ℝ (fun z => (θ z : ℂ) * conj (v z i)) z (ch.frame z i) +
      (divW ch r i z : ℂ) * ((θ z : ℂ) * conj (v z i))) = (θ z : ℂ) * (v z 0 * conj (c z)) := by
    intro z
    by_cases hz : z ∈ ch.region
    · rw [fderiv_weight_conj hθ hc hz, hθ.framei z hz i hi]
      have hii := h.dsF_ii F hz (hv1.differentiable one_ne_zero z) hi
      simp only [ScatChart.frameD] at hii
      simp only [hcdef, hii, map_add, map_sub, map_mul, Complex.conj_ofReal]
      push_cast
      ring
    · simp [test_eq_zero hv hz]
  rw [integral_congr_ae (Eventually.of_forall hpt1),
    integral_congr_ae (Eventually.of_forall hpt2)] at hY
  rw [hY, Complex.neg_re, hreW hIb, hreW hIc] at hX
  -- hX : ∫ θ Re(conj v_i b) + F A_i - -(∫ θ Re(v₀ conj c)) = -(1/2) ∫ (D₀θ + V₀θ) |v_i|²
  have hD1 : -(1 / 2) * ∫ z, (divW ch r 0 z * θ z + fderiv ℝ θ z (ch.frame z 0)) *
      ‖v z i‖ ^ 2 ∂μ ≤ D / 2 * ∫ z, θ z * ‖v z i‖ ^ 2 ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono (hID.const_mul _) ((hIn i).const_mul _) fun z => ?_
    by_cases hz : z ∈ ch.region
    · have := h.divW_le z hz 0
      have hn := sq_nonneg ‖v z i‖
      have ht := hθ.nonneg z
      have hf := hθ.frame0 z hz
      have hdv : -divW ch r 0 z * θ z ≤ D * θ z :=
        mul_le_mul_of_nonneg_right (by linarith [neg_abs_le (divW ch r 0 z)]) ht
      simp only
      nlinarith [mul_nonneg hf hn, mul_le_mul_of_nonneg_right hdv hn]
    · simp [test_eq_zero hv hz]
  have hB1 : ∫ z, -(F * (θ z * (conj (v z i) * b z).re)) ∂μ ≤
      F ^ 2 / 8 * ∫ z, θ z * ‖v z i‖ ^ 2 ∂μ + 16 * ∫ z, θ z * ‖ch.dsF F v z‖ ^ 2 ∂μ +
        48 * G ^ 2 * ∫ z, θ z * ‖v z‖ ^ 2 ∂μ := by
    rw [← integral_lin3 (hIn i) hIS hIN]
    refine integral_mono (hIbr.const_mul F).neg ((((hIn i).const_mul _).add
      (hIS.const_mul _)).add (hIN.const_mul _)) fun z => ?_
    by_cases hz : z ∈ ch.region
    · have hre := neg_re_conj_mul_le (v z i) (b z)
      have hy := young F ‖v z i‖ ‖b z‖ (c := 1 / 8) (by norm_num)
      have hbn : ‖b z‖ ≤ 2 * (‖ch.dsF F v z‖ + ‖Γt ch v 0 i z‖) := by
        simp only [hb, norm_mul, Complex.norm_ofNat]
        gcongr
        exact (norm_add_le _ _).trans (by gcongr; exact ScatCollarPoincare3D.norm_unsym_le _ 0 i)
      have hΓ := h.norm_Γt_sq v hz 0 i
      have hb0 := norm_nonneg (b z)
      have hs0 := norm_nonneg (ch.dsF F v z)
      have hg0 := norm_nonneg (Γt ch v 0 i z)
      have hbsq : ‖b z‖ ^ 2 ≤ 8 * ‖ch.dsF F v z‖ ^ 2 + 8 * ‖Γt ch v 0 i z‖ ^ 2 := by
        nlinarith [sq_nonneg (‖ch.dsF F v z‖ - ‖Γt ch v 0 i z‖)]
      have e1 : -(F * (conj (v z i) * b z).re) ≤ F * ‖v z i‖ * ‖b z‖ := by
        have := mul_le_mul_of_nonneg_left hre hF.le
        linarith [mul_assoc F ‖v z i‖ ‖b z‖]
      have e2 : F * ‖v z i‖ * ‖b z‖ ≤ F ^ 2 / 8 * ‖v z i‖ ^ 2 + 2 * ‖b z‖ ^ 2 := by
        have : 1 / 8 * (F * ‖v z i‖) ^ 2 + ‖b z‖ ^ 2 / (4 * (1 / 8)) =
          F ^ 2 / 8 * ‖v z i‖ ^ 2 + 2 * ‖b z‖ ^ 2 := by ring
        linarith
      have hp : -(F * (conj (v z i) * b z).re) ≤ F ^ 2 / 8 * ‖v z i‖ ^ 2 +
          16 * ‖ch.dsF F v z‖ ^ 2 + 48 * G ^ 2 * ‖v z‖ ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left hp (hθ.nonneg z)
      calc -(F * (θ z * (conj (v z i) * b z).re)) = θ z * -(F * (conj (v z i) * b z).re) := by
            ring
        _ ≤ _ := this
        _ = _ := by ring
    · simp [test_eq_zero hv hz, ch.dsF_eq_zero_of_notMem F fun h' => hz (hv.2.2 h')]
  have hB2 : ∫ z, -(F * (θ z * (v z 0 * conj (c z)).re)) ∂μ ≤
      F ^ 2 / 2 * ∫ z, θ z * ‖v z 0‖ ^ 2 ∂μ + 3 / 2 * D ^ 2 * ∫ z, θ z * ‖v z i‖ ^ 2 ∂μ +
        3 / 2 * ∫ z, θ z * ‖ch.dsF F v z‖ ^ 2 ∂μ + 9 / 2 * G ^ 2 * ∫ z, θ z * ‖v z‖ ^ 2 ∂μ := by
    rw [← integral_lin4 (hIn 0) (hIn i) hIS hIN]
    refine integral_mono (hIcr.const_mul F).neg (((((hIn 0).const_mul _).add
      ((hIn i).const_mul _)).add (hIS.const_mul _)).add (hIN.const_mul _)) fun z => ?_
    by_cases hz : z ∈ ch.region
    · have hre := neg_re_mul_conj_le (v z 0) (c z)
      have hy := young F ‖v z 0‖ ‖c z‖ (c := 1 / 2) (by norm_num)
      have hDi := h.divW_le z hz i
      have hcn : ‖c z‖ ≤ ‖ch.dsF F v z‖ + ‖Γt ch v i i z‖ + D * ‖v z i‖ := by
        simp only [hcdef]
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (by
          gcongr; exact ScatCollarPoincare3D.norm_unsym_le _ i i)) ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hDi (norm_nonneg _)
      have hΓ := h.norm_Γt_sq v hz i i
      have hc0' := norm_nonneg (c z)
      have hs0 := norm_nonneg (ch.dsF F v z)
      have hg0 := norm_nonneg (Γt ch v i i z)
      have hn0 := norm_nonneg (v z i)
      have hcsq : ‖c z‖ ^ 2 ≤ 3 * ‖ch.dsF F v z‖ ^ 2 + 3 * ‖Γt ch v i i z‖ ^ 2 +
          3 * D ^ 2 * ‖v z i‖ ^ 2 := by
        have hDv : 0 ≤ D * ‖v z i‖ := mul_nonneg hD0 hn0
        nlinarith [sq_nonneg (‖ch.dsF F v z‖ - ‖Γt ch v i i z‖),
          sq_nonneg (‖ch.dsF F v z‖ - D * ‖v z i‖), sq_nonneg (‖Γt ch v i i z‖ - D * ‖v z i‖)]
      have e1 : -(F * (v z 0 * conj (c z)).re) ≤ F * ‖v z 0‖ * ‖c z‖ := by
        have := mul_le_mul_of_nonneg_left hre hF.le
        linarith [mul_assoc F ‖v z 0‖ ‖c z‖]
      have e2 : F * ‖v z 0‖ * ‖c z‖ ≤ F ^ 2 / 2 * ‖v z 0‖ ^ 2 + ‖c z‖ ^ 2 / 2 := by
        have : 1 / 2 * (F * ‖v z 0‖) ^ 2 + ‖c z‖ ^ 2 / (4 * (1 / 2)) =
          F ^ 2 / 2 * ‖v z 0‖ ^ 2 + ‖c z‖ ^ 2 / 2 := by ring
        linarith
      have hp : -(F * (v z 0 * conj (c z)).re) ≤
          F ^ 2 / 2 * ‖v z 0‖ ^ 2 + 3 / 2 * D ^ 2 * ‖v z i‖ ^ 2 +
          3 / 2 * ‖ch.dsF F v z‖ ^ 2 + 9 / 2 * G ^ 2 * ‖v z‖ ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left hp (hθ.nonneg z)
      calc -(F * (θ z * (v z 0 * conj (c z)).re)) = θ z * -(F * (v z 0 * conj (c z)).re) := by
            ring
        _ ≤ _ := this
        _ = _ := by ring
    · simp [test_eq_zero hv hz, ch.dsF_eq_zero_of_notMem F fun h' => hz (hv.2.2 h')]
  have hneg1 : ∫ z, -(F * (θ z * (conj (v z i) * b z).re)) ∂μ =
      -(F * ∫ z, θ z * (conj (v z i) * b z).re ∂μ) := by rw [integral_neg, integral_const_mul]
  have hneg2 : ∫ z, -(F * (θ z * (v z 0 * conj (c z)).re)) ∂μ =
      -(F * ∫ z, θ z * (v z 0 * conj (c z)).re ∂μ) := by rw [integral_neg, integral_const_mul]
  rw [hneg1] at hB1
  rw [hneg2] at hB2
  have hFA : F * ∫ z, θ z * ‖v z i‖ ^ 2 ∂μ = -(1 / 2) * ∫ z, (divW ch r 0 z * θ z +
      fderiv ℝ θ z (ch.frame z 0)) * ‖v z i‖ ^ 2 ∂μ -
      ∫ z, θ z * (conj (v z i) * b z).re ∂μ - ∫ z, θ z * (v z 0 * conj (c z)).re ∂μ := by
    linarith
  have : F ^ 2 * ∫ z, θ z * ‖v z i‖ ^ 2 ∂μ = F * (F * ∫ z, θ z * ‖v z i‖ ^ 2 ∂μ) := by ring
  rw [this, hFA]
  have := mul_le_mul_of_nonneg_left hD1 hF.le
  nlinarith

/-- `∫ θ ‖v‖² = Σ_j ∫ θ |v_j|²`. -/
lemma integral_w_norm_sq (hθ : SlabWeight ch θ) (hv : ch.IsTestField v) (r : ℝ) :
    ∫ z, θ z * ‖v z‖ ^ 2 ∂ch.measureF r = ∫ z, θ z * ‖v z 0‖ ^ 2 ∂ch.measureF r +
      ∫ z, θ z * ‖v z 1‖ ^ 2 ∂ch.measureF r + ∫ z, θ z * ‖v z 2‖ ^ 2 ∂ch.measureF r := by
  have hI : ∀ j : Fin 3, Integrable (fun z => θ z * ‖v z j‖ ^ 2) (ch.measureF r) := fun j =>
    hθ.integrable hv r ((test_comp hv j).1.continuous.norm.pow 2).continuousOn fun z hz => by
      simp [image_eq_zero_of_notMem_tsupport hz]
  have := integral_lin3 (hI 0) (hI 1) (hI 2) 1 1 1
  simp only [one_mul] at this
  rw [← this]
  congr 1; funext z
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  ring

/-- **The weighted scattering Poincaré estimate**: on an aligned chart, for a slab weight `θ`, a
test one-form `v` and `F > 0` with `8 D ≤ F` and `348 G² ≤ F²`,
`∫ θ ‖v‖² dμ_r ≤ (100 / F²) ∫ θ ‖dsF v‖² dμ_r` (#1703's constants). -/
theorem scat_poincare_w {r G D F : ℝ} (h : Aligned ch r G D) (hθ : SlabWeight ch θ) (hF : 0 < F)
    (hFD : 8 * D ≤ F) (hFG : 348 * G ^ 2 ≤ F ^ 2) (hv : ch.IsTestField v) :
    ∫ z, θ z * ‖v z‖ ^ 2 ∂ch.measureF r ≤
      100 / F ^ 2 * ∫ z, θ z * ‖ch.dsF F v z‖ ^ 2 ∂ch.measureF r := by
  have e0 := step_zero_w h hθ hF hv
  have e1 := step_i_w h hθ hF hv (i := 1) (by decide)
  have e2 := step_i_w h hθ hF hv (i := 2) (by decide)
  have hN := integral_w_norm_sq hθ hv r
  set A0 := ∫ z, θ z * ‖v z 0‖ ^ 2 ∂ch.measureF r
  set A1 := ∫ z, θ z * ‖v z 1‖ ^ 2 ∂ch.measureF r
  set A2 := ∫ z, θ z * ‖v z 2‖ ^ 2 ∂ch.measureF r
  set S := ∫ z, θ z * ‖ch.dsF F v z‖ ^ 2 ∂ch.measureF r
  set N := ∫ z, θ z * ‖v z‖ ^ 2 ∂ch.measureF r
  have hnn : ∀ f : E3 → ℝ, 0 ≤ ∫ z, θ z * f z ^ 2 ∂ch.measureF r := fun f =>
    integral_nonneg fun z => mul_nonneg (hθ.nonneg z) (sq_nonneg _)
  have hA0 : 0 ≤ A0 := hnn _
  have hA1 : 0 ≤ A1 := hnn _
  have hA2 : 0 ≤ A2 := hnn _
  have hS : 0 ≤ S := hnn _
  have hD0 := h.D_nonneg
  have hFD' : F * D ≤ F ^ 2 / 8 := by nlinarith
  have hDD : D ^ 2 ≤ F ^ 2 / 64 := by nlinarith
  have k0 : F * D * A0 ≤ F ^ 2 / 8 * A0 := mul_le_mul_of_nonneg_right hFD' hA0
  have k1 : F * D * A1 ≤ F ^ 2 / 8 * A1 := mul_le_mul_of_nonneg_right hFD' hA1
  have k2 : F * D * A2 ≤ F ^ 2 / 8 * A2 := mul_le_mul_of_nonneg_right hFD' hA2
  have l1 : D ^ 2 * A1 ≤ F ^ 2 / 64 * A1 := mul_le_mul_of_nonneg_right hDD hA1
  have l2 : D ^ 2 * A2 ≤ F ^ 2 / 64 * A2 := mul_le_mul_of_nonneg_right hDD hA2
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  have m : G ^ 2 * N ≤ F ^ 2 / 348 * N := mul_le_mul_of_nonneg_right (by linarith) hN0
  have key : F ^ 2 * N ≤ 100 * S := by
    rw [hN]
    rw [hN] at m
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

end MathlibExt.Analysis.Scattering.CollarSlabPoincare3D
