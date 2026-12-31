/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatCollarPoincare3D
public import MathlibExt.Analysis.Scattering.ScatKornPolarFeed3D

/-!
# The scattering Poincaré estimate (tensor rigidity, rung 3b)

For a test one-form `v` (smooth, compact support inside the region) on a scattering chart whose
frame is aligned with `x` (`V₀ x = x²`, `V_i x = 0` for `i = 1, 2`), with `|Γs| ≤ G` and the
`μ_r`-divergences of the frame bounded by `D`,

  `∫ ‖v‖² dμ_r ≤ (100 / F²) ∫ ‖dsF v‖² dμ_r`   whenever `8 D ≤ F` and `348 G² ≤ F²`,

that is `‖v‖_{L2F r} ≤ (10 / F) ‖dsF v‖_{L2F r}` (`scat_poincare`, `scat_poincare_norm`).

## Main results

* `scat_poincare`, `scat_poincare_norm`: the estimate on any `Aligned` chart (hypotheses above).
* `polar_aligned`, `polar_scat_poincare`: #1686's polar cap chart is aligned (under the same
  condition `hc` as `ScatKornPolarFeed3D.polar_Γs_uniform`), so there is `F₀ > 0` with the
  estimate for every `F ≥ F₀` and every test one-form.
* `witness_scat_poincare`: the same on #1686's witness chart.
* `flat_aligned`, `flat_scat_poincare`: the flat model chart, every `F > 0`.
* `poincare_fails_at_zero`: the planted control. At `F = 0` no constant works on the flat model
  chart: cut-off Killing fields `ψ((z - c_n)/n) e₀` have `‖v_n‖² ~ n³` but `‖dsF 0 v_n‖² ≲ n`.

Downstream (rung 5d) should use the squared form `∫ ‖v‖² ≤ (100 / F²) ∫ ‖dsF v‖²` of
`polar_scat_poincare`; `scat_poincare_norm` is the same bound in norms.

This is not the collar estimate `ScatCollarPoincare3D.collar_poincare` (#1684): that one bounds
`∫_A |v|²` over a collar `A ⊆ S₂` by `∫_{S₂} |dsF v|²` for `C¹` fields vanishing on `S₂ \ A`, by a
segment fundamental theorem of calculus over a `CollarGeom` covering, under a smallness hypothesis.
This one is the estimate over the whole chart region for test one-forms, from the commutator,
with explicit constants.

## Route

The commutator of `x² D_x + iF`: `V₀ - F` is the `(0,0)` entry of `dsF` up to `Γ`-terms, and
`2 Re ∫ conj w · V₀ w dμ_r = -∫ div_{μ_r}(V₀) |w|² dμ_r` (integration by parts along the frame), so
`F ‖w‖² ≤ |⟨(V₀ - F) w, w⟩| + (D / 2) ‖w‖²`. This controls `v₀` by the `(0,0)` entry; the `(0,i)`
entries then control `v_i` once the coupling `V_i v₀` is moved onto `v_i` by one more integration
by parts, where it meets the `(i,i)` entry. Everything is absorbed for `F` large.

The bound has the `C / F` form, so it absorbs the `F²`-growing `‖v‖` term of rung 3c's Korn
inequality (REVIEW_1679 Part 6): `9 (F + 3 G)² (C / F)²` stays bounded.

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145, Lemma 4.2/4.4) and G. Uhlmann, A. Vasy
(Invent. Math. 205 (2016)).
-/

@[expose] public section

open MeasureTheory Set Filter Topology Real ComplexConjugate
open scoped ENNReal NNReal

noncomputable section

namespace MathlibExt.Analysis.Scattering.ScatPoincare3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.ScatCollarPoincare3D (frameD_expMul norm_unsym_le
  continuousOn_dsF)

/-! ## Integrability -/

/-- A function continuous on an open set and zero off a compact subset of it is integrable. -/
theorem integrable_of_continuousOn {E : Type*} [NormedAddCommGroup E] {s K : Set E3}
    (hs : IsOpen s) (hK : IsCompact K) (hKs : K ⊆ s) {h : E3 → E} (hh : ContinuousOn h s)
    (h0 : ∀ z ∉ K, h z = 0) : Integrable h := by
  have hc : Continuous h := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ s
    · exact hh.continuousAt (hs.mem_nhds hz)
    · have hzK : z ∉ K := fun h => hz (hKs h)
      have : ∀ᶠ y in 𝓝 z, h y = 0 := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with y hy using h0 y hy
      exact (continuousAt_const (y := (0 : E))).congr (this.mono fun y hy => hy.symm)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.intro hK h0)

variable (ch : ScatChart)

/-- **Integrability for `μ_r`**: a function continuous on the region and zero off a compact subset
of it is `μ_r`-integrable. -/
theorem integrable_measureF {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ)
    {K : Set E3} (hK : IsCompact K) (hKs : K ⊆ ch.region) {h : E3 → E}
    (hh : ContinuousOn h ch.region) (h0 : ∀ z ∉ K, h z = 0) : Integrable h (ch.measureF r) := by
  rw [ScatChart.measureF, integrable_withDensity_iff_integrable_smul (ch.measurable_dens r)]
  refine integrable_of_continuousOn ch.isOpen_region hK hKs ?_ fun z hz => by simp [h0 z hz]
  have hw : ContinuousOn (fun z => ch.weight r z • h z) ch.region :=
    (ch.contDiffOn_weight r).continuousOn.smul hh
  refine hw.congr fun z hz => ?_
  simp only [ScatChart.dens, indicator_of_mem hz, NNReal.smul_def,
    Real.coe_toNNReal _ (ch.weight_pos r hz).le]

/-! ## Integration by parts along a frame vector for `μ_r` -/

/-- The divergence of the frame vector `V_i` for `μ_r = x^{2r-4} dz`:
`div V_i + V_i(x^{2r-4}) / x^{2r-4}`. -/
def divW (r : ℝ) (i : Fin 3) (z : E3) : ℝ :=
  divE (fun z => ch.frame z i) z + fderiv ℝ (ch.weight r) z (ch.frame z i) / ch.weight r z

lemma fderiv_eq_zero_of_notMem_tsupport {a : E3 → ℂ} {z : E3} (hz : z ∉ tsupport a) (u : E3) :
    fderiv ℝ a z u = 0 := by
  have : fderiv ℝ a z = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hz (tsupport_fderiv_subset ℝ h)
  simp [this]

/-- **Integration by parts along `V_i` for `μ_r`.** For a compactly supported `C¹` function `a`
with support in the region and `b` `C¹` on the region,
`∫ (V_i a) b dμ_r = -∫ a (V_i b + div_{μ_r}(V_i) b) dμ_r`. -/
theorem integral_frame_mul (r : ℝ) (i : Fin 3) {a b : E3 → ℂ} (ha : ContDiff ℝ 1 a)
    (hac : HasCompactSupport a) (has : tsupport a ⊆ ch.region) (hb : ContDiffOn ℝ 1 b ch.region) :
    ∫ z, fderiv ℝ a z (ch.frame z i) * b z ∂ch.measureF r =
      -∫ z, a z * (fderiv ℝ b z (ch.frame z i) + (divW ch r i z : ℂ) * b z) ∂ch.measureF r := by
  have hreg := ch.isOpen_region
  rw [ch.integral_measureF r (h := fun z => fderiv ℝ a z (ch.frame z i) * b z) fun z hz => by
      rw [fderiv_eq_zero_of_notMem_tsupport (fun h => hz (has h)), zero_mul],
    ch.integral_measureF r (h := fun z =>
      a z * (fderiv ℝ b z (ch.frame z i) + (divW ch r i z : ℂ) * b z)) fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hz (has h), zero_mul]]
  have hwc : ContDiffOn ℝ 1 (fun z => ((ch.weight r z : ℝ) : ℂ)) ch.region :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn ((ch.contDiffOn_weight r).of_le (by norm_num))
  have hg : ContDiffOn ℝ 1 (fun z => ((ch.weight r z : ℝ) : ℂ) * b z) ch.region := hwc.mul hb
  have key := integral_fderiv_mul_eq (V := fun z => ch.frame z i)
    ((ch.contDiff_frame i).of_le (by norm_num)) ha hac hreg has hg
  have hL : (fun z => ((ch.weight r z : ℝ) : ℂ) * (fderiv ℝ a z (ch.frame z i) * b z)) =
      fun z => fderiv ℝ a z (ch.frame z i) * (((ch.weight r z : ℝ) : ℂ) * b z) := by
    funext z; ring
  rw [hL, key, ← integral_neg, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  by_cases hz : z ∈ ch.region
  · have hwd : DifferentiableAt ℝ (ch.weight r) z :=
      ((ch.contDiffOn_weight r).differentiableOn (by norm_num) z hz).differentiableAt
        (hreg.mem_nhds hz)
    have hbd : DifferentiableAt ℝ b z :=
      (hb.differentiableOn one_ne_zero z hz).differentiableAt (hreg.mem_nhds hz)
    have hwC : HasFDerivAt (fun z => ((ch.weight r z : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ (ch.weight r) z)) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z hwd.hasFDerivAt
    have hprod := hwC.mul hbd.hasFDerivAt
    rw [show (fun z => ((ch.weight r z : ℝ) : ℂ) * b z) =
      ((fun z => ((ch.weight r z : ℝ) : ℂ)) * b) from rfl, hprod.fderiv]
    have hw0 : ch.weight r z ≠ 0 := (ch.weight_pos r hz).ne'
    have hw0' : ((ch.weight r z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hw0
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul, divW]
    push_cast
    field_simp
    ring
  · rw [image_eq_zero_of_notMem_tsupport fun h => hz (has h)]
    simp

/-- **The commutator identity**: `2 Re ∫ conj a · V_i a dμ_r = -∫ div_{μ_r}(V_i) |a|² dμ_r`. -/
theorem re_integral_conj_frame (r : ℝ) (i : Fin 3) {a : E3 → ℂ} (ha : ContDiff ℝ 1 a)
    (hac : HasCompactSupport a) (has : tsupport a ⊆ ch.region) :
    (∫ z, conj (a z) * fderiv ℝ a z (ch.frame z i) ∂ch.measureF r).re =
      -(1 / 2) * ∫ z, divW ch r i z * ‖a z‖ ^ 2 ∂ch.measureF r := by
  have hreg := ch.isOpen_region
  have hK : IsCompact (tsupport a) := hac
  have hcb : ContDiff ℝ 1 fun z => conj (a z) :=
    (Complex.conjCLE.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp ha
  have hda : ContinuousOn (fun z => fderiv ℝ a z (ch.frame z i)) ch.region :=
    ((ha.continuous_fderiv one_ne_zero).clm_apply (ch.contDiff_frame i).continuous).continuousOn
  have hD : ContinuousOn (divW ch r i) ch.region := by
    have h1 : ContinuousOn (fun z => divE (fun z => ch.frame z i) z) ch.region := by
      unfold divE
      refine continuousOn_finsetSum _ fun k _ => ?_
      have hk : ContDiff ℝ 1 fun z => ch.frame z i k :=
        ((EuclideanSpace.proj (𝕜 := ℝ) k : E3 →L[ℝ] ℝ).contDiff.comp
          ((ch.contDiff_frame i).of_le (by norm_num)))
      exact ((hk.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
    have h2 : ContinuousOn (fun z => fderiv ℝ (ch.weight r) z (ch.frame z i)) ch.region :=
      ((ch.contDiffOn_weight r).continuousOn_fderiv_of_isOpen hreg (by norm_num)).clm_apply
        (ch.contDiff_frame i).continuous.continuousOn
    exact h1.add (h2.div (ch.contDiffOn_weight r).continuousOn fun z hz =>
      (ch.weight_pos r hz).ne')
  have h0 : ∀ z ∉ tsupport a, a z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  -- integrable pieces
  have hI1 : Integrable (fun z => conj (a z) * fderiv ℝ a z (ch.frame z i)) (ch.measureF r) :=
    integrable_measureF ch r hK has (hcb.continuous.continuousOn.mul hda) fun z hz => by
      simp [h0 z hz]
  have hI2 : Integrable (fun z => a z * conj (fderiv ℝ a z (ch.frame z i))) (ch.measureF r) :=
    integrable_measureF ch r hK has (ha.continuous.continuousOn.mul
      (Complex.continuous_conj.comp_continuousOn hda)) fun z hz => by simp [h0 z hz]
  have hI3 : Integrable (fun z => ((divW ch r i z * ‖a z‖ ^ 2 : ℝ) : ℂ)) (ch.measureF r) :=
    integrable_measureF ch r hK has (Complex.continuous_ofReal.comp_continuousOn
      (hD.mul (ha.continuous.norm.pow 2).continuousOn)) fun z hz => by simp [h0 z hz]
  have hibp := integral_frame_mul ch r i ha hac has hcb.contDiffOn
  have hrw : ∀ z, a z * (fderiv ℝ (fun z => conj (a z)) z (ch.frame z i) +
      (divW ch r i z : ℂ) * conj (a z)) =
      a z * conj (fderiv ℝ a z (ch.frame z i)) + ((divW ch r i z * ‖a z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [fderiv_conj_apply (ha.differentiable one_ne_zero z), mul_add]
    congr 1
    rw [show a z * ((divW ch r i z : ℂ) * conj (a z)) = (divW ch r i z : ℂ) * (a z * conj (a z))
      by ring, Complex.mul_conj']
    push_cast; ring
  simp_rw [hrw] at hibp
  rw [integral_add hI2 hI3, integral_complex_ofReal] at hibp
  have hX : ∫ z, fderiv ℝ a z (ch.frame z i) * conj (a z) ∂ch.measureF r =
      ∫ z, conj (a z) * fderiv ℝ a z (ch.frame z i) ∂ch.measureF r := by
    congr 1; funext z; ring
  have hc : ∫ z, a z * conj (fderiv ℝ a z (ch.frame z i)) ∂ch.measureF r =
      conj (∫ z, conj (a z) * fderiv ℝ a z (ch.frame z i) ∂ch.measureF r) := by
    rw [← integral_conj]; congr 1; funext z; simp
  rw [hX, hc] at hibp
  have := congrArg Complex.re hibp
  simp only [Complex.neg_re, Complex.add_re, Complex.conj_re, Complex.ofReal_re] at this
  linarith


lemma continuousOn_divW (r : ℝ) (i : Fin 3) : ContinuousOn (divW ch r i) ch.region := by
  have h1 : ContinuousOn (fun z => divE (fun z => ch.frame z i) z) ch.region := by
    unfold divE
    refine continuousOn_finsetSum _ fun k _ => ?_
    have hk : ContDiff ℝ 1 fun z => ch.frame z i k :=
      ((EuclideanSpace.proj (𝕜 := ℝ) k : E3 →L[ℝ] ℝ).contDiff.comp
        ((ch.contDiff_frame i).of_le (by norm_num)))
    exact ((hk.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
  have h2 : ContinuousOn (fun z => fderiv ℝ (ch.weight r) z (ch.frame z i)) ch.region :=
    ((ch.contDiffOn_weight r).continuousOn_fderiv_of_isOpen ch.isOpen_region
      (by norm_num)).clm_apply (ch.contDiff_frame i).continuous.continuousOn
  exact h1.add (h2.div (ch.contDiffOn_weight r).continuousOn fun z hz =>
    (ch.weight_pos r hz).ne')

/-! ## The entries of `dsF` -/

/-- The connection term `Σ_k Γs_{kij} v_k` of `dsF`. -/
def Γt (v : E3 → Vec3C) (i j : Fin 3) (z : E3) : ℂ := ∑ k, (ch.Γs z k i j : ℂ) * v z k

/-- **The entries of the conjugated symmetric gradient**:
`(dsF v)_{ij} = (V_i v_j + V_j v_i) / 2 - F (V_i x / x²) v_j / 2 - F (V_j x / x²) v_i / 2
  - Σ_k Γs_{kij} v_k`. -/
theorem unsym_dsF (F : ℝ) {v : E3 → Vec3C} {z : E3} (hz : z ∈ ch.region)
    (hv : DifferentiableAt ℝ v z) (i j : Fin 3) :
    unsym (ch.dsF F v z) i j = (ch.frameD v z i j + ch.frameD v z j i) / 2 +
      (((F * -(fderiv ℝ ch.x z (ch.frame z i)) / ch.x z ^ 2 : ℝ) : ℂ) * v z j +
        ((F * -(fderiv ℝ ch.x z (ch.frame z j)) / ch.x z ^ 2 : ℝ) : ℂ) * v z i) / 2 -
      Γt ch v i j z := by
  have hsym : ∀ i j, ch.dsym (fun z => (rexp (F / ch.x z) : ℂ) • v z) z i j =
      ch.dsym (fun z => (rexp (F / ch.x z) : ℂ) • v z) z j i := fun i j =>
    ch.dsym_symm _ z i j
  have hexp : (rexp (-F / ch.x z) : ℂ) = (rexp (F / ch.x z) : ℂ)⁻¹ := by
    rw [neg_div, Real.exp_neg]; push_cast; rfl
  have he0 : (rexp (F / ch.x z) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  simp only [ScatChart.dsF, ScatCollarPoincare3D.unsym_smul, ScatTensorDefs3D.unsym_toSym6 hsym,
    ScatChart.dsym, ScatCollarPoincare3D.frameD_expMul ch F hz hv, Γt, hexp]
  generalize (rexp (F / ch.x z) : ℂ) = E at *
  simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  field_simp
  ring

/-! ## The aligned chart -/

/-- The hypotheses of the scattering Poincaré estimate on a chart: the frame is aligned with `x`
(`V₀ x = x²`, `V_i x = 0` for `i ≠ 0`), `|Γs| ≤ G`, and the `μ_r`-divergences of the frame are
at most `D`, all on the region. -/
structure Aligned (r G D : ℝ) : Prop where
  G_nonneg : 0 ≤ G
  D_nonneg : 0 ≤ D
  frame_x_zero : ∀ z ∈ ch.region, fderiv ℝ ch.x z (ch.frame z 0) = ch.x z ^ 2
  frame_x_ne : ∀ z ∈ ch.region, ∀ i, i ≠ 0 → fderiv ℝ ch.x z (ch.frame z i) = 0
  Γs_le : ∀ z ∈ ch.region, ∀ k i j, |ch.Γs z k i j| ≤ G
  divW_le : ∀ z ∈ ch.region, ∀ i, |divW ch r i z| ≤ D

variable {ch}

theorem Aligned.dsF_00 {r G D : ℝ} (h : Aligned ch r G D) (F : ℝ) {v : E3 → Vec3C} {z : E3}
    (hz : z ∈ ch.region) (hv : DifferentiableAt ℝ v z) :
    unsym (ch.dsF F v z) 0 0 = ch.frameD v z 0 0 - (F : ℂ) * v z 0 - Γt ch v 0 0 z := by
  have hx : ch.x z ≠ 0 := (ch.x_pos z hz).ne'
  rw [unsym_dsF ch F hz hv, h.frame_x_zero z hz]
  have : (F * -(ch.x z ^ 2) / ch.x z ^ 2 : ℝ) = -F := by field_simp
  rw [this]; push_cast; ring

theorem Aligned.dsF_0i {r G D : ℝ} (h : Aligned ch r G D) (F : ℝ) {v : E3 → Vec3C} {z : E3}
    (hz : z ∈ ch.region) (hv : DifferentiableAt ℝ v z) {i : Fin 3} (hi : i ≠ 0) :
    unsym (ch.dsF F v z) 0 i = (ch.frameD v z 0 i + ch.frameD v z i 0) / 2 -
      (F : ℂ) / 2 * v z i - Γt ch v 0 i z := by
  have hx : ch.x z ≠ 0 := (ch.x_pos z hz).ne'
  rw [unsym_dsF ch F hz hv, h.frame_x_zero z hz, h.frame_x_ne z hz i hi]
  have : (F * -(ch.x z ^ 2) / ch.x z ^ 2 : ℝ) = -F := by field_simp
  rw [this]; push_cast; ring

theorem Aligned.dsF_ii {r G D : ℝ} (h : Aligned ch r G D) (F : ℝ) {v : E3 → Vec3C} {z : E3}
    (hz : z ∈ ch.region) (hv : DifferentiableAt ℝ v z) {i : Fin 3} (hi : i ≠ 0) :
    unsym (ch.dsF F v z) i i = ch.frameD v z i i - Γt ch v i i z := by
  rw [unsym_dsF ch F hz hv, h.frame_x_ne z hz i hi]
  push_cast; ring

/-- `|Σ_k Γs_{kij} v_k|² ≤ 3 G² ‖v‖²`. -/
theorem Aligned.norm_Γt_sq {r G D : ℝ} (h : Aligned ch r G D) (v : E3 → Vec3C) {z : E3}
    (hz : z ∈ ch.region) (i j : Fin 3) : ‖Γt ch v i j z‖ ^ 2 ≤ 3 * G ^ 2 * ‖v z‖ ^ 2 := by
  have hk : ∀ k, ‖(ch.Γs z k i j : ℂ) * v z k‖ ≤ G * ‖v z k‖ := fun k => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (h.Γs_le z hz k i j) (norm_nonneg _)
  have h1 : ‖Γt ch v i j z‖ ≤ G * (‖v z 0‖ + ‖v z 1‖ + ‖v z 2‖) := by
    unfold Γt
    refine (norm_sum_le _ _).trans ?_
    simp only [Fin.sum_univ_three]
    nlinarith [hk 0, hk 1, hk 2]
  have hn : ‖v z‖ ^ 2 = ‖v z 0‖ ^ 2 + ‖v z 1‖ ^ 2 + ‖v z 2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have h0 : 0 ≤ ‖Γt ch v i j z‖ := norm_nonneg _
  have hG := h.G_nonneg
  have hs : (‖v z 0‖ + ‖v z 1‖ + ‖v z 2‖) ^ 2 ≤ 3 * ‖v z‖ ^ 2 := by
    rw [hn]
    nlinarith [sq_nonneg (‖v z 0‖ - ‖v z 1‖), sq_nonneg (‖v z 1‖ - ‖v z 2‖),
      sq_nonneg (‖v z 0‖ - ‖v z 2‖)]
  have hs0 : 0 ≤ ‖v z 0‖ + ‖v z 1‖ + ‖v z 2‖ := by positivity
  calc ‖Γt ch v i j z‖ ^ 2 ≤ (G * (‖v z 0‖ + ‖v z 1‖ + ‖v z 2‖)) ^ 2 :=
        pow_le_pow_left₀ h0 h1 2
    _ = G ^ 2 * (‖v z 0‖ + ‖v z 1‖ + ‖v z 2‖) ^ 2 := by ring
    _ ≤ G ^ 2 * (3 * ‖v z‖ ^ 2) := by gcongr
    _ = 3 * G ^ 2 * ‖v z‖ ^ 2 := by ring

/-! ## Pointwise algebra -/

/-- `-Re(conj a · b) ≤ ‖a‖ ‖b‖`. -/
lemma neg_re_conj_mul_le (a b : ℂ) : -(conj a * b).re ≤ ‖a‖ * ‖b‖ := by
  have := Complex.abs_re_le_norm (conj a * b)
  rw [norm_mul, Complex.norm_conj] at this
  linarith [neg_abs_le (conj a * b).re]

/-- `-Re(a · conj b) ≤ ‖a‖ ‖b‖`. -/
lemma neg_re_mul_conj_le (a b : ℂ) : -(a * conj b).re ≤ ‖a‖ * ‖b‖ := by
  have := Complex.abs_re_le_norm (a * conj b)
  rw [norm_mul, Complex.norm_conj] at this
  linarith [neg_abs_le (a * conj b).re]

/-- Young: `F x y ≤ c (F x)² + y² / (4c)`. -/
lemma young (F x y : ℝ) {c : ℝ} (hc : 0 < c) : F * x * y ≤ c * (F * x) ^ 2 + y ^ 2 / (4 * c) := by
  have h4 : 0 < 4 * c := by positivity
  have key : c * (F * x) ^ 2 + y ^ 2 / (4 * c) - F * x * y =
      (2 * c * (F * x) - y) ^ 2 / (4 * c) := by field_simp; ring
  nlinarith [div_nonneg (sq_nonneg (2 * c * (F * x) - y)) h4.le]

/-! ## Test fields -/

variable {v : E3 → Vec3C}

lemma test_contDiff_one (hv : ch.IsTestField v) : ContDiff ℝ 1 v :=
  hv.1.of_le (by exact_mod_cast le_top)

lemma test_comp (hv : ch.IsTestField v) (j : Fin 3) :
    ContDiff ℝ 1 (fun z => v z j) ∧ HasCompactSupport (fun z => v z j) ∧
      tsupport (fun z => v z j) ⊆ ch.region := by
  refine ⟨((EuclideanSpace.proj (𝕜 := ℂ) j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp
    (test_contDiff_one hv), HasCompactSupport.intro (hv.2.1 : IsCompact (tsupport v)) fun z hz => by
      simp [image_eq_zero_of_notMem_tsupport hz], ?_⟩
  exact (closure_mono fun z hz => Function.mem_support.2 fun h =>
    (Function.mem_support.1 hz) (by simp [h])).trans hv.2.2

lemma test_eq_zero (hv : ch.IsTestField v) {z : E3} (hz : z ∉ ch.region) : v z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hz (hv.2.2 h)

lemma test_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hv : ch.IsTestField v) (r : ℝ) {h : E3 → E} (hh : ContinuousOn h ch.region)
    (h0 : ∀ z ∉ tsupport v, h z = 0) : Integrable h (ch.measureF r) :=
  integrable_measureF ch r hv.2.1 hv.2.2 hh h0

/-- `∫ (a f + b g + c k) = a ∫ f + b ∫ g + c ∫ k`. -/
lemma integral_lin3 {μ : Measure E3} {f g k : E3 → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (hk : Integrable k μ) (a b c : ℝ) :
    ∫ z, (a * f z + b * g z + c * k z) ∂μ =
      a * ∫ z, f z ∂μ + b * ∫ z, g z ∂μ + c * ∫ z, k z ∂μ := by
  rw [integral_add (f := fun z => a * f z + b * g z) (g := fun z => c * k z)
    ((hf.const_mul a).add (hg.const_mul b)) (hk.const_mul c),
    integral_add (f := fun z => a * f z) (g := fun z => b * g z) (hf.const_mul a)
      (hg.const_mul b), integral_const_mul, integral_const_mul, integral_const_mul]

/-- `∫ (a f + b g + c k + d l) = a ∫ f + b ∫ g + c ∫ k + d ∫ l`. -/
lemma integral_lin4 {μ : Measure E3} {f g k l : E3 → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (hk : Integrable k μ) (hl : Integrable l μ) (a b c d : ℝ) :
    ∫ z, (a * f z + b * g z + c * k z + d * l z) ∂μ =
      a * ∫ z, f z ∂μ + b * ∫ z, g z ∂μ + c * ∫ z, k z ∂μ + d * ∫ z, l z ∂μ := by
  rw [integral_add (f := fun z => a * f z + b * g z + c * k z) (g := fun z => d * l z)
    (((hf.const_mul a).add (hg.const_mul b)).add (hk.const_mul c))
    (hl.const_mul d), integral_lin3 hf hg hk, integral_const_mul]

/-- `∫ ‖v‖² = Σ_j ∫ |v_j|²`. -/
lemma test_integral_norm_sq (hv : ch.IsTestField v) (r : ℝ) :
    ∫ z, ‖v z‖ ^ 2 ∂ch.measureF r = ∫ z, ‖v z 0‖ ^ 2 ∂ch.measureF r +
      ∫ z, ‖v z 1‖ ^ 2 ∂ch.measureF r + ∫ z, ‖v z 2‖ ^ 2 ∂ch.measureF r := by
  have hI : ∀ j : Fin 3, Integrable (fun z => ‖v z j‖ ^ 2) (ch.measureF r) := fun j =>
    test_integrable hv r ((test_comp hv j).1.continuous.norm.pow 2).continuousOn fun z hz => by
      simp [image_eq_zero_of_notMem_tsupport hz]
  have := integral_lin3 (hI 0) (hI 1) (hI 2) 1 1 1
  simp only [one_mul] at this
  rw [← this]
  congr 1; funext z
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

/-! ## The scattering Poincaré estimate -/

/-- **Step 0: the `(0,0)` entry controls `v₀`**:
`F² ∫ |v₀|² ≤ (F D / 2 + F² / 4) ∫ |v₀|² + 2 ∫ ‖dsF v‖² + 6 G² ∫ ‖v‖²`. -/
theorem step_zero {r G D F : ℝ} (h : Aligned ch r G D) (hF : 0 < F) (hv : ch.IsTestField v) :
    F ^ 2 * ∫ z, ‖v z 0‖ ^ 2 ∂ch.measureF r ≤
      F * D / 2 * ∫ z, ‖v z 0‖ ^ 2 ∂ch.measureF r + F ^ 2 / 4 * ∫ z, ‖v z 0‖ ^ 2 ∂ch.measureF r +
        2 * ∫ z, ‖ch.dsF F v z‖ ^ 2 ∂ch.measureF r + 6 * G ^ 2 * ∫ z, ‖v z‖ ^ 2 ∂ch.measureF r := by
  obtain ⟨hc, hcs, hsj⟩ := test_comp hv 0
  have hv1 := test_contDiff_one hv
  have h0 : ∀ z ∉ tsupport v, v z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  set μ := ch.measureF r
  set b : E3 → ℂ := fun z => unsym (ch.dsF F v z) 0 0 + Γt ch v 0 0 z with hb
  have hbC : ContinuousOn b ch.region :=
    ((ScatCollarPoincare3D.continuous_unsym 0 0).comp_continuousOn
      (continuousOn_dsF ch F hv1)).add (continuous_finsetSum _ fun k _ =>
        (Complex.continuous_ofReal.comp (((ch.contDiff_Γ k 0 0).continuous.add
          (ch.contDiff_Γ k 0 0).continuous).div_const 2)).mul
            ((PiLp.continuous_apply 2 _ k).comp hv1.continuous)).continuousOn
  have hfC : Continuous fun z => fderiv ℝ (fun z => v z 0) z (ch.frame z 0) :=
    (hc.continuous_fderiv one_ne_zero).clm_apply (ch.contDiff_frame 0).continuous
  -- integrable pieces
  have hI1 : Integrable (fun z => conj (v z 0) * b z) μ :=
    test_integrable hv r ((Complex.continuous_conj.comp hc.continuous).continuousOn.mul hbC)
      fun z hz => by simp [h0 z hz]
  have hIf : Integrable (fun z => conj (v z 0) * fderiv ℝ (fun z => v z 0) z (ch.frame z 0)) μ :=
    test_integrable hv r ((Complex.continuous_conj.comp hc.continuous).mul hfC).continuousOn
      fun z hz => by simp [h0 z hz]
  have hIn0 : Integrable (fun z => ‖v z 0‖ ^ 2) μ :=
    test_integrable hv r (hc.continuous.norm.pow 2).continuousOn fun z hz => by simp [h0 z hz]
  have hIN : Integrable (fun z => ‖v z‖ ^ 2) μ :=
    test_integrable hv r (hv1.continuous.norm.pow 2).continuousOn fun z hz => by simp [h0 z hz]
  have hIS : Integrable (fun z => ‖ch.dsF F v z‖ ^ 2) μ :=
    test_integrable hv r ((continuousOn_dsF ch F hv1).norm.pow 2) fun z hz => by
      simp [ch.dsF_eq_zero_of_notMem F hz]
  have hID : Integrable (fun z => divW ch r 0 z * ‖v z 0‖ ^ 2) μ :=
    test_integrable hv r ((continuousOn_divW ch r 0).mul (hc.continuous.norm.pow 2).continuousOn)
      fun z hz => by simp [h0 z hz]
  have hIre : Integrable (fun z => (conj (v z 0) * b z).re) μ := hI1.re
  -- the pointwise identity `conj v₀ · V₀ v₀ = conj v₀ · b + F |v₀|²`
  have hpt : ∀ z, conj (v z 0) * fderiv ℝ (fun z => v z 0) z (ch.frame z 0) =
      conj (v z 0) * b z + ((F * ‖v z 0‖ ^ 2 : ℝ) : ℂ) := by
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
  have hX := re_integral_conj_frame ch r 0 hc hcs hsj
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_add hI1
    (by simpa using (hIn0.const_mul F).ofReal (𝕜 := ℂ)), Complex.add_re,
    integral_complex_ofReal, Complex.ofReal_re, integral_const_mul] at hX
  have hre := integral_re hI1
  simp only [RCLike.re_to_complex] at hre
  rw [← hre] at hX
  -- hX : ∫ Re(conj v₀ b) + F A₀ = -(1/2) ∫ D₀ |v₀|²
  have hD1 : -(1 / 2) * ∫ z, divW ch r 0 z * ‖v z 0‖ ^ 2 ∂μ ≤ D / 2 * ∫ z, ‖v z 0‖ ^ 2 ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono (hID.const_mul _) (hIn0.const_mul _) fun z => ?_
    by_cases hz : z ∈ ch.region
    · have := h.divW_le z hz 0
      have hn := sq_nonneg ‖v z 0‖
      simp only
      nlinarith [neg_abs_le (divW ch r 0 z)]
    · simp [test_eq_zero hv hz]
  have hB : ∫ z, -(F * (conj (v z 0) * b z).re) ∂μ ≤
      F ^ 2 / 4 * ∫ z, ‖v z 0‖ ^ 2 ∂μ + 2 * ∫ z, ‖ch.dsF F v z‖ ^ 2 ∂μ +
        6 * G ^ 2 * ∫ z, ‖v z‖ ^ 2 ∂μ := by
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
      simp only
      nlinarith [mul_le_mul_of_nonneg_left hre hF.le]
    · simp [test_eq_zero hv hz, ch.dsF_eq_zero_of_notMem F fun h' => hz (hv.2.2 h')]
  have hneg : ∫ z, -(F * (conj (v z 0) * b z).re) ∂μ = -(F * ∫ z, (conj (v z 0) * b z).re ∂μ) := by
    rw [integral_neg, integral_const_mul]
  rw [hneg] at hB
  have hFA : F * ∫ z, ‖v z 0‖ ^ 2 ∂μ = -(1 / 2) * ∫ z, divW ch r 0 z * ‖v z 0‖ ^ 2 ∂μ -
      ∫ z, (conj (v z 0) * b z).re ∂μ := by linarith
  have : F ^ 2 * ∫ z, ‖v z 0‖ ^ 2 ∂μ = F * (F * ∫ z, ‖v z 0‖ ^ 2 ∂μ) := by ring
  rw [this, hFA]
  have := mul_le_mul_of_nonneg_left hD1 hF.le
  nlinarith

/-- **Step `i` (`i = 1, 2`): the `(0,i)` entry controls `v_i`**, the coupling `V_i v₀` being moved
onto `v_i` by parts, where it meets the `(i,i)` entry:
`F² ∫ |v_i|² ≤ (F D / 2 + F² / 8 + 3 D² / 2) ∫ |v_i|² + (F² / 2) ∫ |v₀|² + (35 / 2) ∫ ‖dsF v‖²
  + (105 / 2) G² ∫ ‖v‖²`. -/
theorem step_i {r G D F : ℝ} (h : Aligned ch r G D) (hF : 0 < F) (hv : ch.IsTestField v)
    {i : Fin 3} (hi : i ≠ 0) :
    F ^ 2 * ∫ z, ‖v z i‖ ^ 2 ∂ch.measureF r ≤
      F * D / 2 * ∫ z, ‖v z i‖ ^ 2 ∂ch.measureF r + F ^ 2 / 8 * ∫ z, ‖v z i‖ ^ 2 ∂ch.measureF r +
        3 / 2 * D ^ 2 * ∫ z, ‖v z i‖ ^ 2 ∂ch.measureF r +
        F ^ 2 / 2 * ∫ z, ‖v z 0‖ ^ 2 ∂ch.measureF r +
        35 / 2 * ∫ z, ‖ch.dsF F v z‖ ^ 2 ∂ch.measureF r +
        105 / 2 * G ^ 2 * ∫ z, ‖v z‖ ^ 2 ∂ch.measureF r := by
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
      (continuousOn_dsF ch F hv1)
  set b : E3 → ℂ := fun z => 2 * (unsym (ch.dsF F v z) 0 i + Γt ch v 0 i z) with hb
  set c : E3 → ℂ := fun z => unsym (ch.dsF F v z) i i + Γt ch v i i z +
    (divW ch r i z : ℂ) * v z i with hcdef
  have hbC : ContinuousOn b ch.region :=
    continuousOn_const.mul ((hsC 0 i).add (hΓC 0 i).continuousOn)
  have hcC : ContinuousOn c ch.region :=
    ((hsC i i).add (hΓC i i).continuousOn).add ((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_divW ch r i)).mul hc.continuous.continuousOn)
  have hcj : Continuous fun z => conj (v z i) := Complex.continuous_conj.comp hc.continuous
  have hf0i : Continuous fun z => fderiv ℝ (fun z => v z i) z (ch.frame z 0) :=
    (hc.continuous_fderiv one_ne_zero).clm_apply (ch.contDiff_frame 0).continuous
  have hfi0 : Continuous fun z => fderiv ℝ (fun z => v z 0) z (ch.frame z i) :=
    (hc0.continuous_fderiv one_ne_zero).clm_apply (ch.contDiff_frame i).continuous
  -- integrable pieces
  have hIb : Integrable (fun z => conj (v z i) * b z) μ :=
    test_integrable hv r (hcj.continuousOn.mul hbC) fun z hz => by simp [h0 z hz]
  have hIc : Integrable (fun z => v z 0 * conj (c z)) μ :=
    test_integrable hv r (hc0.continuous.continuousOn.mul
      (Complex.continuous_conj.comp_continuousOn hcC)) fun z hz => by simp [h0 z hz]
  have hIfi0 : Integrable (fun z => fderiv ℝ (fun z => v z 0) z (ch.frame z i) * conj (v z i)) μ :=
    test_integrable hv r (hfi0.mul hcj).continuousOn fun z hz => by simp [h0 z hz]
  have hIn : ∀ j : Fin 3, Integrable (fun z => ‖v z j‖ ^ 2) μ := fun j =>
    test_integrable hv r ((test_comp hv j).1.continuous.norm.pow 2).continuousOn
      fun z hz => by simp [h0 z hz]
  have hIN : Integrable (fun z => ‖v z‖ ^ 2) μ :=
    test_integrable hv r (hv1.continuous.norm.pow 2).continuousOn fun z hz => by simp [h0 z hz]
  have hIS : Integrable (fun z => ‖ch.dsF F v z‖ ^ 2) μ :=
    test_integrable hv r ((continuousOn_dsF ch F hv1).norm.pow 2) fun z hz => by
      simp [ch.dsF_eq_zero_of_notMem F hz]
  have hID : Integrable (fun z => divW ch r 0 z * ‖v z i‖ ^ 2) μ :=
    test_integrable hv r ((continuousOn_divW ch r 0).mul (hc.continuous.norm.pow 2).continuousOn)
      fun z hz => by simp [h0 z hz]
  have hIFn : Integrable (fun z => F * ‖v z i‖ ^ 2) μ := (hIn i).const_mul F
  -- the pointwise identity for `conj v_i · V₀ v_i`
  have hpt : ∀ z, conj (v z i) * fderiv ℝ (fun z => v z i) z (ch.frame z 0) =
      conj (v z i) * b z + ((F * ‖v z i‖ ^ 2 : ℝ) : ℂ) -
        fderiv ℝ (fun z => v z 0) z (ch.frame z i) * conj (v z i) := by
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
  have hX := re_integral_conj_frame ch r 0 hc hcs hsj
  have hsplit : ∫ z, (conj (v z i) * b z + ((F * ‖v z i‖ ^ 2 : ℝ) : ℂ) -
      fderiv ℝ (fun z => v z 0) z (ch.frame z i) * conj (v z i)) ∂μ =
      ∫ z, conj (v z i) * b z ∂μ + ((∫ z, F * ‖v z i‖ ^ 2 ∂μ : ℝ) : ℂ) -
        ∫ z, fderiv ℝ (fun z => v z 0) z (ch.frame z i) * conj (v z i) ∂μ := by
    have hIF' : Integrable (fun z => ((F * ‖v z i‖ ^ 2 : ℝ) : ℂ)) μ := hIFn.ofReal
    rw [integral_sub (f := fun z => conj (v z i) * b z + ((F * ‖v z i‖ ^ 2 : ℝ) : ℂ))
      (hIb.add hIF') hIfi0, integral_add hIb hIF', integral_complex_ofReal]
  rw [integral_congr_ae (Eventually.of_forall hpt), hsplit, Complex.sub_re, Complex.add_re,
    Complex.ofReal_re, integral_const_mul] at hX
  -- the cross term, by parts along `V_i`
  have hcb : ContDiffOn ℝ 1 (fun z => conj (v z i)) ch.region :=
    ((Complex.conjCLE.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp hc).contDiffOn
  have hY := integral_frame_mul ch r i hc0 hcs0 hsj0 hcb
  have hpt2 : ∀ z, v z 0 * (fderiv ℝ (fun z => conj (v z i)) z (ch.frame z i) +
      (divW ch r i z : ℂ) * conj (v z i)) = v z 0 * conj (c z) := by
    intro z
    rw [fderiv_conj_apply (hc.differentiable one_ne_zero z)]
    by_cases hz : z ∈ ch.region
    · have hii := h.dsF_ii F hz (hv1.differentiable one_ne_zero z) hi
      simp only [ScatChart.frameD] at hii
      simp only [hcdef, hii, map_add, map_sub, map_mul, Complex.conj_ofReal]
      ring
    · simp [test_eq_zero hv hz]
  rw [integral_congr_ae (Eventually.of_forall hpt2)] at hY
  rw [hY, Complex.neg_re] at hX
  have hre1 := integral_re hIb
  have hre2 := integral_re hIc
  simp only [RCLike.re_to_complex] at hre1 hre2
  rw [← hre1, ← hre2] at hX
  -- hX : ∫ Re(conj v_i b) + F A_i - -(∫ Re(v₀ conj c)) = -(1/2) ∫ D₀ |v_i|²
  have hD1 : -(1 / 2) * ∫ z, divW ch r 0 z * ‖v z i‖ ^ 2 ∂μ ≤ D / 2 * ∫ z, ‖v z i‖ ^ 2 ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono (hID.const_mul _) ((hIn i).const_mul _) fun z => ?_
    by_cases hz : z ∈ ch.region
    · have := h.divW_le z hz 0
      have hn := sq_nonneg ‖v z i‖
      simp only
      nlinarith [neg_abs_le (divW ch r 0 z)]
    · simp [test_eq_zero hv hz]
  have hB1 : ∫ z, -(F * (conj (v z i) * b z).re) ∂μ ≤
      F ^ 2 / 8 * ∫ z, ‖v z i‖ ^ 2 ∂μ + 16 * ∫ z, ‖ch.dsF F v z‖ ^ 2 ∂μ +
        48 * G ^ 2 * ∫ z, ‖v z‖ ^ 2 ∂μ := by
    rw [← integral_lin3 (hIn i) hIS hIN]
    refine integral_mono (hIb.re.const_mul F).neg ((((hIn i).const_mul _).add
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
      change -(F * (conj (v z i) * b z).re) ≤ F ^ 2 / 8 * ‖v z i‖ ^ 2 +
        16 * ‖ch.dsF F v z‖ ^ 2 + 48 * G ^ 2 * ‖v z‖ ^ 2
      nlinarith
    · simp [test_eq_zero hv hz, ch.dsF_eq_zero_of_notMem F fun h' => hz (hv.2.2 h')]
  have hB2 : ∫ z, -(F * (v z 0 * conj (c z)).re) ∂μ ≤
      F ^ 2 / 2 * ∫ z, ‖v z 0‖ ^ 2 ∂μ + 3 / 2 * D ^ 2 * ∫ z, ‖v z i‖ ^ 2 ∂μ +
        3 / 2 * ∫ z, ‖ch.dsF F v z‖ ^ 2 ∂μ + 9 / 2 * G ^ 2 * ∫ z, ‖v z‖ ^ 2 ∂μ := by
    rw [← integral_lin4 (hIn 0) (hIn i) hIS hIN]
    refine integral_mono (hIc.re.const_mul F).neg (((((hIn 0).const_mul _).add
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
      change -(F * (v z 0 * conj (c z)).re) ≤
        F ^ 2 / 2 * ‖v z 0‖ ^ 2 + 3 / 2 * D ^ 2 * ‖v z i‖ ^ 2 +
        3 / 2 * ‖ch.dsF F v z‖ ^ 2 + 9 / 2 * G ^ 2 * ‖v z‖ ^ 2
      nlinarith
    · simp [test_eq_zero hv hz]
  have hneg1 : ∫ z, -(F * (conj (v z i) * b z).re) ∂μ =
      -(F * ∫ z, (conj (v z i) * b z).re ∂μ) := by rw [integral_neg, integral_const_mul]
  have hneg2 : ∫ z, -(F * (v z 0 * conj (c z)).re) ∂μ =
      -(F * ∫ z, (v z 0 * conj (c z)).re ∂μ) := by rw [integral_neg, integral_const_mul]
  rw [hneg1] at hB1
  rw [hneg2] at hB2
  have hFA : F * ∫ z, ‖v z i‖ ^ 2 ∂μ = -(1 / 2) * ∫ z, divW ch r 0 z * ‖v z i‖ ^ 2 ∂μ -
      ∫ z, (conj (v z i) * b z).re ∂μ - ∫ z, (v z 0 * conj (c z)).re ∂μ := by linarith
  have : F ^ 2 * ∫ z, ‖v z i‖ ^ 2 ∂μ = F * (F * ∫ z, ‖v z i‖ ^ 2 ∂μ) := by ring
  rw [this, hFA]
  have := mul_le_mul_of_nonneg_left hD1 hF.le
  nlinarith

/-- **The scattering Poincaré estimate** (rung 3b; SUV Lemma 4.2/4.4). On an aligned chart
(`Aligned ch r G D`), for a test one-form `v` and `F > 0` with `8 D ≤ F` and `348 G² ≤ F²`,
`∫ ‖v‖² dμ_r ≤ (100 / F²) ∫ ‖dsF v‖² dμ_r`. -/
theorem scat_poincare {r G D F : ℝ} (h : Aligned ch r G D) (hF : 0 < F) (hFD : 8 * D ≤ F)
    (hFG : 348 * G ^ 2 ≤ F ^ 2) (hv : ch.IsTestField v) :
    ∫ z, ‖v z‖ ^ 2 ∂ch.measureF r ≤ 100 / F ^ 2 * ∫ z, ‖ch.dsF F v z‖ ^ 2 ∂ch.measureF r := by
  have e0 := step_zero h hF hv
  have e1 := step_i h hF hv (i := 1) (by decide)
  have e2 := step_i h hF hv (i := 2) (by decide)
  have hN := test_integral_norm_sq hv r
  set A0 := ∫ z, ‖v z 0‖ ^ 2 ∂ch.measureF r
  set A1 := ∫ z, ‖v z 1‖ ^ 2 ∂ch.measureF r
  set A2 := ∫ z, ‖v z 2‖ ^ 2 ∂ch.measureF r
  set S := ∫ z, ‖ch.dsF F v z‖ ^ 2 ∂ch.measureF r
  set N := ∫ z, ‖v z‖ ^ 2 ∂ch.measureF r
  have hA0 : 0 ≤ A0 := integral_nonneg fun z => sq_nonneg _
  have hA1 : 0 ≤ A1 := integral_nonneg fun z => sq_nonneg _
  have hA2 : 0 ≤ A2 := integral_nonneg fun z => sq_nonneg _
  have hS : 0 ≤ S := integral_nonneg fun z => sq_nonneg _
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

/-- **The scattering Poincaré estimate, norm form**:
`‖v‖_{L2F r} ≤ (10 / F) ‖dsF v‖_{L2F r}` (as square roots of the integrals). -/
theorem scat_poincare_norm {r G D F : ℝ} (h : Aligned ch r G D) (hF : 0 < F) (hFD : 8 * D ≤ F)
    (hFG : 348 * G ^ 2 ≤ F ^ 2) (hv : ch.IsTestField v) :
    √(∫ z, ‖v z‖ ^ 2 ∂ch.measureF r) ≤ 10 / F * √(∫ z, ‖ch.dsF F v z‖ ^ 2 ∂ch.measureF r) := by
  have := scat_poincare h hF hFD hFG hv
  have h10 : 10 / F = √(100 / F ^ 2) := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hF.le,
      show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h10, ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt this

/-! ## The polar cap chart is aligned -/

section Polar

open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (xc ρc s₀ polarCapChart ρc_eq ρc_pos Form3D
  x₀ norm_Ψ_add Ψ fderiv_xc fderiv_scale fderiv_frame scale frame e e_apply diagCoef
  fderiv_comp_zero hasDerivAt_xf contDiff_frame contDiff_scale)

variable {O : E3 ≃ₗᵢ[ℝ] E3} {rr d η η₂ : ℝ} {Gm : Form3D} {hs : 0 < s₀ rr d η}
  {hGm : ThinCapDefs3D.SmoothMetric Gm}

/-- The divergence constant of the polar cap chart: `(3 + |2r - 4|) (r_c + η₂ + ‖d x₀‖)`. -/
def polarD (O : E3 ≃ₗᵢ[ℝ] E3) (rr d η₂ r : ℝ) : ℝ := (3 + |2 * r - 4|) * (rr + η₂ + ‖d • x₀ O rr‖)

/-- On the region, `0 < x < r_c + η₂ + ‖d x₀‖`. -/
lemma polar_x_lt (hs : 0 < s₀ rr d η) {w : E3} (hw : w ∈ PolarCapScatChart3D.region O rr d η η₂) :
    xc rr d η w < rr + η₂ + ‖d • x₀ O rr‖ := by
  have hρ : ρc rr d η w < rr + η₂ + ‖d • x₀ O rr‖ := by
    rw [← norm_Ψ_add (O := O) hs]
    exact (norm_add_le _ _).trans_lt (by linarith [hw.2])
  have := ρc_eq (r := rr) (d := d) (η := η) w
  linarith

lemma polar_frame_zero_coord (w : E3) (i : Fin 3) :
    frame rr d η w i 0 = if i = 0 then scale rr d η w 0 else 0 := by
  by_cases hi : i = 0
  · subst hi; simp [frame, e_apply]
  · simp [frame, e_apply, Ne.symm hi, hi]

/-- `V₀ x = x²` on the polar cap chart. -/
lemma polar_x_frame_zero (hs : 0 < s₀ rr d η) (w : E3) :
    fderiv ℝ (xc rr d η) w (frame rr d η w 0) = xc rr d η w ^ 2 := by
  rw [fderiv_xc, polar_frame_zero_coord]
  simp only [ite_true, scale]
  field_simp [(ρc_pos hs w).ne']

/-- `V_i x = 0` (`i ≠ 0`) on the polar cap chart. -/
lemma polar_x_frame_ne (w : E3) {i : Fin 3} (hi : i ≠ 0) :
    fderiv ℝ (xc rr d η) w (frame rr d η w i) = 0 := by
  rw [fderiv_xc, polar_frame_zero_coord]; simp [hi]

/-- `div V_i = ∂_i a_i`: `2x - x²/ρ` for `i = 0`, `0` otherwise. -/
lemma polar_divE (hs : 0 < s₀ rr d η) {w : E3} (hx : 0 < xc rr d η w) (i : Fin 3) :
    divE (fun w => frame rr d η w i) w =
      if i = 0 then 2 * xc rr d η w - xc rr d η w ^ 2 / ρc rr d η w else 0 := by
  have hcomp : ∀ k u, fderiv ℝ (fun w => frame rr d η w i k) w u =
      fderiv ℝ (fun w => scale rr d η w i) w u * e i k := fun k u => by
    have hd : DifferentiableAt ℝ (fun w => frame rr d η w i) w :=
      (contDiff_frame (n := 1) hs i).differentiable one_ne_zero w
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) k : E3 →L[ℝ] ℝ).hasFDerivAt.comp w hd.hasFDerivAt)
    rw [show (fun w => frame rr d η w i k) =
      (EuclideanSpace.proj (𝕜 := ℝ) k : E3 →L[ℝ] ℝ) ∘ fun w => frame rr d η w i from rfl, h.fderiv]
    simp [fderiv_frame hs w u i]
  have hsum : divE (fun w => frame rr d η w i) w =
      fderiv ℝ (fun w => scale rr d η w i) w (e i) := by
    unfold divE
    simp only [hcomp, e_apply]
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
    simp [e]
  rw [hsum]
  have hρ := (ρc_pos hs w).ne'
  by_cases hi : i = 0
  · subst hi
    have h := fderiv_scale hs w (e 0) 0
    have hs0 : scale rr d η w 0 ≠ 0 := by
      simp only [scale, ite_true]; exact div_ne_zero (pow_ne_zero 2 hx.ne') hρ
    simp only [e_apply, ite_true, mul_one, diagCoef] at h
    simp only [ite_true]
    exact mul_right_cancel₀ hs0 h
  · simp only [scale, hi, ite_false, fderiv_xc, e_apply]
    simp [Ne.symm hi]

/-- `V_i(x^{2r-4}) / x^{2r-4}`: `(2r - 4) x` for `i = 0`, `0` otherwise. -/
lemma polar_weight_frame (hs : 0 < s₀ rr d η) {w : E3} (hx : 0 < xc rr d η w) (r : ℝ) (i : Fin 3) :
    fderiv ℝ (fun w => xc rr d η w ^ (2 * r - 4)) w (frame rr d η w i) /
        xc rr d η w ^ (2 * r - 4) = if i = 0 then (2 * r - 4) * xc rr d η w else 0 := by
  have hg := (hasDerivAt_xf (r := rr) (d := d) (η := η) (w 0)).rpow_const (p := 2 * r - 4)
    (Or.inl hx.ne')
  have h := fderiv_comp_zero hg (frame rr d η w i)
  rw [show (fun w : E3 => xc rr d η w ^ (2 * r - 4)) =
    fun w : E3 => (s₀ rr d η * (rexp (w 0) - 1)) ^ (2 * r - 4) from rfl, h,
    polar_frame_zero_coord]
  have hxp : 0 < xc rr d η w ^ (2 * r - 4) := Real.rpow_pos_of_pos hx _
  by_cases hi : i = 0
  · subst hi
    simp only [ite_true, scale]
    have hρ := ρc_pos hs w
    change s₀ rr d η * rexp (w 0) * (2 * r - 4) * xc rr d η w ^ (2 * r - 4 - 1) *
      (xc rr d η w ^ 2 / ρc rr d η w) / xc rr d η w ^ (2 * r - 4) = _
    rw [Real.rpow_sub_one hx.ne']
    rw [show s₀ rr d η * rexp (w 0) = ρc rr d η w from rfl]
    field_simp
  · simp [hi]

/-- **The polar cap chart is aligned** (rung 3a′'s chart, #1686): `V₀ x = x²`, `V_i x = 0`, one
`G` for `Γs` on the whole region (under `polar_Γs_uniform`'s `hc`), and the divergence constant
`polarD`. -/
theorem polar_aligned (hs : 0 < s₀ rr d η) (hd : 0 < d) (hr : 0 < rr) (hη₂ : 0 ≤ η₂)
    (hc : (rr + η₂) ^ 2 < s₀ rr d η ^ 2 + d ^ 2 * rr ^ 2) (r : ℝ) :
    ∃ G, Aligned (polarCapChart O rr d η η₂ Gm hs hGm) r G (polarD O rr d η₂ r) := by
  obtain ⟨Gb, hGb⟩ := ScatKornPolarFeed3D.polar_Γs_uniform (O := O) (Gm := Gm) (hGm := hGm) hs hd
    hr hη₂ hc
  have hX0 : 0 ≤ rr + η₂ + ‖d • x₀ O rr‖ := by positivity
  refine ⟨max Gb 0, le_max_right _ _, by unfold polarD; positivity, fun w _ =>
    polar_x_frame_zero hs w, fun w _ i hi => polar_x_frame_ne w hi,
    fun w hw k i j => (hGb w hw k i j).trans (le_max_left _ _), fun w hw i => ?_⟩
  have hx : 0 < xc rr d η w := hw.1
  have hxl := polar_x_lt (O := O) (η₂ := η₂) hs hw
  have hρ := ρc_pos hs w
  have hxρ : xc rr d η w < ρc rr d η w := by
    rw [ρc_eq]; linarith
  simp only [divW]
  change |divE (fun w => frame rr d η w i) w +
    fderiv ℝ (fun w => xc rr d η w ^ (2 * r - 4)) w (frame rr d η w i) /
      xc rr d η w ^ (2 * r - 4)| ≤ _
  rw [polar_divE hs hx, polar_weight_frame hs hx]
  unfold polarD
  by_cases hi : i = 0
  · simp only [hi, ite_true]
    have hq : 0 < xc rr d η w ^ 2 / ρc rr d η w := by positivity
    have hq' : xc rr d η w ^ 2 / ρc rr d η w ≤ xc rr d η w := by
      rw [div_le_iff₀ hρ]; nlinarith
    have habs : |(2 * r - 4) * xc rr d η w| ≤ |2 * r - 4| * xc rr d η w := by
      rw [abs_mul, abs_of_pos hx]
    calc |2 * xc rr d η w - xc rr d η w ^ 2 / ρc rr d η w + (2 * r - 4) * xc rr d η w|
        ≤ |2 * xc rr d η w - xc rr d η w ^ 2 / ρc rr d η w| + |(2 * r - 4) * xc rr d η w| :=
          abs_add_le _ _
      _ ≤ 3 * xc rr d η w + |2 * r - 4| * xc rr d η w := by
          gcongr
          rw [abs_le]; constructor <;> linarith
      _ = (3 + |2 * r - 4|) * xc rr d η w := by ring
      _ ≤ (3 + |2 * r - 4|) * (rr + η₂ + ‖d • x₀ O rr‖) := by gcongr
  · simp only [hi, ite_false, add_zero, abs_zero]; positivity

/-- **Rung 3b on the polar cap chart.** Under `hc`, there is `F₀` such that for every `F ≥ F₀` and
every test one-form `v` of the chart, `∫ ‖v‖² dμ_r ≤ (100 / F²) ∫ ‖dsF v‖² dμ_r`. -/
theorem polar_scat_poincare (hs : 0 < s₀ rr d η) (hd : 0 < d) (hr : 0 < rr) (hη₂ : 0 ≤ η₂)
    (hc : (rr + η₂) ^ 2 < s₀ rr d η ^ 2 + d ^ 2 * rr ^ 2) (r : ℝ) :
    ∃ F₀ > 0, ∀ F ≥ F₀, ∀ v : E3 → Vec3C,
      (polarCapChart O rr d η η₂ Gm hs hGm).IsTestField v →
      ∫ z, ‖v z‖ ^ 2 ∂(polarCapChart O rr d η η₂ Gm hs hGm).measureF r ≤
        100 / F ^ 2 * ∫ z, ‖(polarCapChart O rr d η η₂ Gm hs hGm).dsF F v z‖ ^ 2
          ∂(polarCapChart O rr d η η₂ Gm hs hGm).measureF r := by
  obtain ⟨G, hG⟩ := polar_aligned (O := O) (Gm := Gm) (hGm := hGm) hs hd hr hη₂ hc r
  have hG0 := hG.G_nonneg
  have hD0 := hG.D_nonneg
  refine ⟨1 + 8 * polarD O rr d η₂ r + 19 * G, by positivity, fun F hF v hv => ?_⟩
  have hFpos : 0 < F := by linarith
  have h19 : 19 * G ≤ F := by linarith
  exact scat_poincare hG hFpos (by linarith) (by nlinarith) hv

end Polar

/-- **Rung 3b on the witness chart** of #1686 (`O = id`, `r_c = d = 1`, `η = η₂ = 1/10`,
Euclidean metric). -/
theorem witness_scat_poincare (r : ℝ) :
    ∃ F₀ > 0, ∀ F ≥ F₀, ∀ v : E3 → Vec3C, PolarCapScatChart3D.witnessChart.IsTestField v →
      ∫ z, ‖v z‖ ^ 2 ∂PolarCapScatChart3D.witnessChart.measureF r ≤
        100 / F ^ 2 * ∫ z, ‖PolarCapScatChart3D.witnessChart.dsF F v z‖ ^ 2
          ∂PolarCapScatChart3D.witnessChart.measureF r :=
  polar_scat_poincare (O := LinearIsometryEquiv.refl ℝ E3) (Gm := fun _ => innerSL ℝ)
    (hGm := PolarCapScatChart3D.smoothMetric_euclid) PolarCapScatChart3D.s₀_witness one_pos
    one_pos (by norm_num) ScatKornPolarFeed3D.witness_hc r

/-! ## The control: at `F = 0` the estimate fails, on cut-off Killing fields -/

section Control

/-- `∫ h dμ_r = ∫ x^{2r-4} h` for a real `h` vanishing off the region. -/
lemma integral_measureF_real (ch : ScatChart) (r : ℝ) {h : E3 → ℝ}
    (h0 : ∀ z ∉ ch.region, h z = 0) : ∫ z, h z ∂ch.measureF r = ∫ z, ch.weight r z * h z := by
  rw [ScatChart.measureF, integral_withDensity_eq_integral_smul (ch.measurable_dens r)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ ch.region
  · simp only [ScatChart.dens, indicator_of_mem hz, NNReal.smul_def,
      Real.coe_toNNReal _ (ch.weight_pos r hz).le, smul_eq_mul]
  · simp [h0 z hz]

/-- `‖u‖² ≤ 9 M²` when every entry of the symmetric matrix of `u` is at most `M`. -/
lemma norm_sq_le_of_unsym (u : Sym6) {M : ℝ} (h : ∀ i j, ‖unsym u i j‖ ≤ M) :
    ‖u‖ ^ 2 ≤ 9 * M ^ 2 := by
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have h22 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hd : ∀ k : Fin 6, ∀ i j : Fin 3, unsym u i j = u k → ‖u k‖ ^ 2 ≤ M ^ 2 := fun k i j hk => by
    rw [← hk]; exact pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
  have ho : ∀ k : Fin 6, ∀ i j : Fin 3, unsym u i j = u k / √2 → ‖u k‖ ^ 2 ≤ 2 * M ^ 2 :=
    fun k i j hk => by
      have := h i j
      rw [hk, norm_div, Complex.norm_real, Real.norm_of_nonneg h2.le, div_le_iff₀ h2] at this
      have h0 : 0 ≤ ‖u k‖ := norm_nonneg _
      have : ‖u k‖ ^ 2 ≤ (M * √2) ^ 2 := pow_le_pow_left₀ h0 this 2
      nlinarith [h22]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_six]
  have e0 := hd 0 0 0 rfl
  have e1 := hd 1 1 1 rfl
  have e2 := hd 2 2 2 rfl
  have e3 := ho 3 0 1 rfl
  have e4 := ho 4 0 2 rfl
  have e5 := ho 5 1 2 rfl
  linarith

/-- The flat model chart (`modelChart 0 0 0`: `x = -1/z₀` on `z₀ < 0`, coordinate frame,
`Γ = 0`). -/
abbrev flatChart : ScatChart := modelChart 0 0 0

lemma flat_weight_two (z : E3) : flatChart.weight 2 z = 1 := by
  simp only [ScatChart.weight]; norm_num

lemma flat_Γs (z : E3) (k i j : Fin 3) : flatChart.Γs z k i j = 0 := by
  simp only [ScatChart.Γs, flatChart, modelChart, modelΓ, bendMat]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp

lemma flat_fderiv_x {z : E3} (hz : z 0 < 0) (u : E3) :
    fderiv ℝ flatChart.x z u = (z 0 ^ 2)⁻¹ * u 0 := by
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt (x := z)
  have h := ((hasDerivAt_inv (show z 0 ≠ 0 from hz.ne)).comp_hasFDerivAt z hp).neg
  have h' : HasFDerivAt flatChart.x
      (-(-(z 0 ^ 2)⁻¹ • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : E3 →L[ℝ] ℝ))) z := h
  rw [h'.fderiv]
  simp

/-- **The flat model chart is aligned**, with `G = D = 0` for `r = 2`. -/
theorem flat_aligned : Aligned flatChart 2 0 0 where
  G_nonneg := le_rfl
  D_nonneg := le_rfl
  frame_x_zero z hz := by
    have hz' : z 0 < 0 := hz
    rw [flat_fderiv_x hz']
    simp [flatChart, modelChart]
  frame_x_ne z hz i hi := by
    have hz' : z 0 < 0 := hz
    rw [flat_fderiv_x hz']
    simp [flatChart, modelChart, Ne.symm hi]
  Γs_le z _ k i j := by simp [flat_Γs]
  divW_le z _ i := by
    have hw : flatChart.weight 2 = fun _ => 1 := funext flat_weight_two
    simp only [divW, hw]
    simp [divE, flatChart, modelChart]

/-- On the flat model chart the estimate holds for every `F > 0`. -/
theorem flat_scat_poincare {F : ℝ} (hF : 0 < F) {v : E3 → Vec3C} (hv : flatChart.IsTestField v) :
    ∫ z, ‖v z‖ ^ 2 ∂flatChart.measureF 2 ≤
      100 / F ^ 2 * ∫ z, ‖flatChart.dsF F v z‖ ^ 2 ∂flatChart.measureF 2 :=
  scat_poincare flat_aligned hF (by linarith) (by nlinarith) hv

/-- The bump of the cut-off Killing fields: `1` on the unit ball, `0` outside radius `2`. -/
def killBump : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The centre `-3n e₀`. -/
def killCentre (n : ℝ) : E3 := (-3 * n) • EuclideanSpace.single 0 1

/-- The cut-off profile `ψ((z - c_n) / n)`. -/
def killProfile (n : ℝ) (z : E3) : ℝ := killBump (n⁻¹ • (z - killCentre n))

/-- **The cut-off Killing field** `v_n = ψ((z - c_n)/n) e₀`: on the ball of radius `n` about
`c_n` it is the Killing field `e₀` of the flat chart (`dsF 0 e₀ = 0` there); it is cut off
between radii `n` and `2n`, well inside `z₀ < 0`. -/
def killField (n : ℝ) (z : E3) : Vec3C :=
  ((killProfile n z : ℝ) : ℂ) • EuclideanSpace.single 0 (1 : ℂ)

lemma contDiff_killProfile (n : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (killProfile n) :=
  killBump.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul _)

lemma killProfile_eq_zero {n : ℝ} (hn : 0 < n) {z : E3} (hz : 2 * n ≤ ‖z - killCentre n‖) :
    killProfile n z = 0 := by
  refine killBump.zero_of_le_dist ?_
  rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hn.le]
  change (2 : ℝ) ≤ _
  rw [le_inv_mul_iff₀ hn]; linarith

lemma killField_apply (n : ℝ) (z : E3) (j : Fin 3) :
    killField n z j = if j = 0 then ((killProfile n z : ℝ) : ℂ) else 0 := by
  by_cases hj : j = 0 <;> simp [killField, hj]

lemma norm_killField (n : ℝ) (z : E3) : ‖killField n z‖ = |killProfile n z| := by
  simp [killField, norm_smul]

lemma killBall_subset {n : ℝ} (hn : 0 < n) :
    Metric.closedBall (killCentre n) (2 * n) ⊆ flatChart.region := by
  intro z hz
  have hz' : ‖z - killCentre n‖ ≤ 2 * n := by rwa [Metric.mem_closedBall, dist_eq_norm] at hz
  have h0 : |(z - killCentre n) 0| ≤ ‖z - killCentre n‖ := by
    simpa using PiLp.norm_apply_le (z - killCentre n) 0
  have hc : killCentre n 0 = -3 * n := by simp [killCentre]
  change z 0 < 0
  have : (z - killCentre n) 0 = z 0 - killCentre n 0 := rfl
  rw [this, hc] at h0
  linarith [le_abs_self (z 0 - -3 * n)]

lemma killField_zero_off {n : ℝ} (hn : 0 < n) {z : E3}
    (hz : z ∉ Metric.closedBall (killCentre n) (2 * n)) : killField n z = 0 := by
  have : 2 * n ≤ ‖z - killCentre n‖ := by
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hz; exact hz.le
  simp [killField, killProfile_eq_zero hn this]

theorem isTestField_killField {n : ℝ} (hn : 0 < n) : flatChart.IsTestField (killField n) := by
  refine ⟨(Complex.ofRealCLM.contDiff.comp (contDiff_killProfile n)).smul contDiff_const,
    HasCompactSupport.intro (isCompact_closedBall _ _) fun z hz => killField_zero_off hn hz, ?_⟩
  refine (closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall).trans (killBall_subset hn)
  by_contra h
  exact hz (killField_zero_off hn h)

lemma killProfile_zero_off_region {n : ℝ} (hn : 0 < n) {z : E3} (hz : z ∉ flatChart.region) :
    killProfile n z = 0 := by
  have : z ∉ Metric.closedBall (killCentre n) (2 * n) := fun h => hz (killBall_subset hn h)
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at this
  exact killProfile_eq_zero hn this.le

/-- `∫ ‖v_n‖² dμ₂ = n³ ∫ ψ²`. -/
theorem integral_killField {n : ℝ} (hn : 0 < n) :
    ∫ z, ‖killField n z‖ ^ 2 ∂flatChart.measureF 2 = n ^ 3 * ∫ y, killBump y ^ 2 := by
  rw [integral_measureF_real flatChart 2 fun z hz => by
    rw [norm_killField, killProfile_zero_off_region hn hz]; simp]
  simp only [flat_weight_two, one_mul, norm_killField, sq_abs, killProfile]
  rw [integral_sub_right_eq_self (fun y => killBump (n⁻¹ • y) ^ 2) (killCentre n),
    Measure.integral_comp_inv_smul_of_nonneg volume (fun y => killBump y ^ 2) hn.le]
  simp

lemma norm_fderiv_killProfile_le {n : ℝ} (hn : 0 < n) (z : E3) :
    ‖fderiv ℝ (killProfile n) z‖ ≤ n⁻¹ * ‖fderiv ℝ killBump (n⁻¹ • (z - killCentre n))‖ := by
  have hin : HasFDerivAt (fun z : E3 => n⁻¹ • (z - killCentre n))
      (n⁻¹ • ContinuousLinearMap.id ℝ E3) z :=
    ((hasFDerivAt_id z).sub_const _).const_smul n⁻¹
  have hb := (killBump.contDiff (n := 1)).differentiable one_ne_zero (n⁻¹ • (z - killCentre n))
  have h := hb.hasFDerivAt.comp z hin
  rw [show killProfile n = killBump ∘ fun z : E3 => n⁻¹ • (z - killCentre n) from rfl, h.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [mul_comm]
  gcongr
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hn.le]
  exact mul_le_of_le_one_right (inv_nonneg.2 hn.le) ContinuousLinearMap.norm_id_le

/-- `∫ ‖dsF 0 v_n‖² dμ₂ ≤ 9 n ∫ ‖ψ'‖²`: the Killing part costs nothing, only the cut-off. -/
theorem integral_dsF_killField_le {n : ℝ} (hn : 0 < n) :
    ∫ z, ‖flatChart.dsF 0 (killField n) z‖ ^ 2 ∂flatChart.measureF 2 ≤
      9 * n * ∫ y, ‖fderiv ℝ killBump y‖ ^ 2 := by
  have hv := isTestField_killField hn
  have hv1 := test_contDiff_one hv
  have hoff : ∀ z ∉ flatChart.region, flatChart.dsF 0 (killField n) z = 0 := fun z hz =>
    flatChart.dsF_eq_zero_of_notMem 0 fun h => hz (hv.2.2 h)
  rw [integral_measureF_real flatChart 2 fun z hz => by rw [hoff z hz]; simp]
  simp only [flat_weight_two, one_mul]
  -- the pointwise bound `‖dsF 0 v_n‖² ≤ 9 ‖∇ψ_n‖²`
  have hpt : ∀ z, ‖flatChart.dsF 0 (killField n) z‖ ^ 2 ≤
      9 * ‖fderiv ℝ (killProfile n) z‖ ^ 2 := by
    intro z
    by_cases hz : z ∈ flatChart.region
    · refine norm_sq_le_of_unsym _ fun i j => ?_
      rw [unsym_dsF flatChart 0 hz (hv1.differentiable one_ne_zero z)]
      have hΓ : Γt flatChart (killField n) i j z = 0 := by simp [Γt, flat_Γs]
      have hfd : ∀ a b : Fin 3, ‖flatChart.frameD (killField n) z a b‖ ≤
          ‖fderiv ℝ (killProfile n) z‖ := fun a b => by
        simp only [ScatChart.frameD, killField_apply]
        by_cases hb : b = 0
        · simp only [hb, ite_true]
          have hd := ((contDiff_killProfile (n := n)).differentiable (by simp) z).hasFDerivAt
          have h := (Complex.ofRealCLM.hasFDerivAt).comp z hd
          rw [show (fun z => ((killProfile n z : ℝ) : ℂ)) = Complex.ofRealCLM ∘ killProfile n
            from rfl, h.fderiv]
          simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real,
            Real.norm_eq_abs]
          refine ((fderiv ℝ (killProfile n) z).le_opNorm _).trans ?_
          simp [flatChart, modelChart]
        · simp [hb]
      rw [hΓ, sub_zero]
      simp only [zero_mul, zero_div, Complex.ofReal_zero, add_zero]
      calc ‖(flatChart.frameD (killField n) z i j + flatChart.frameD (killField n) z j i) / 2‖
          ≤ (‖flatChart.frameD (killField n) z i j‖ +
              ‖flatChart.frameD (killField n) z j i‖) / 2 := by
            rw [norm_div, Complex.norm_ofNat]; gcongr; exact norm_add_le _ _
        _ ≤ ‖fderiv ℝ (killProfile n) z‖ := by linarith [hfd i j, hfd j i]
    · rw [hoff z hz, norm_zero, zero_pow two_ne_zero]; positivity
  -- integrability of the majorant and the scaling
  have hG : Integrable fun y => ‖fderiv ℝ killBump y‖ ^ 2 :=
    Continuous.integrable_of_hasCompactSupport (f := fun y => ‖fderiv ℝ killBump y‖ ^ 2)
      (((killBump.contDiff (n := 1)).continuous_fderiv one_ne_zero).norm.pow 2)
      ((killBump.hasCompactSupport.fderiv ℝ).comp_left (g := fun t => ‖t‖ ^ 2) (by simp))
  have hGn : Integrable fun z => ‖fderiv ℝ killBump (n⁻¹ • (z - killCentre n))‖ ^ 2 :=
    (hG.comp_smul (inv_ne_zero hn.ne')).comp_sub_right (killCentre n)
  have hscale : ∫ z, ‖fderiv ℝ killBump (n⁻¹ • (z - killCentre n))‖ ^ 2 =
      n ^ 3 * ∫ y, ‖fderiv ℝ killBump y‖ ^ 2 := by
    rw [integral_sub_right_eq_self (fun y => ‖fderiv ℝ killBump (n⁻¹ • y)‖ ^ 2) (killCentre n),
      Measure.integral_comp_inv_smul_of_nonneg volume (fun y => ‖fderiv ℝ killBump y‖ ^ 2) hn.le]
    simp
  have hpt2 : ∀ z, ‖flatChart.dsF 0 (killField n) z‖ ^ 2 ≤
      9 * n⁻¹ ^ 2 * ‖fderiv ℝ killBump (n⁻¹ • (z - killCentre n))‖ ^ 2 := fun z => by
    refine (hpt z).trans ?_
    have := norm_fderiv_killProfile_le hn z
    have h0 := norm_nonneg (fderiv ℝ (killProfile n) z)
    have : ‖fderiv ℝ (killProfile n) z‖ ^ 2 ≤
        (n⁻¹ * ‖fderiv ℝ killBump (n⁻¹ • (z - killCentre n))‖) ^ 2 :=
      pow_le_pow_left₀ h0 this 2
    nlinarith
  calc ∫ z, ‖flatChart.dsF 0 (killField n) z‖ ^ 2
      ≤ ∫ z, 9 * n⁻¹ ^ 2 * ‖fderiv ℝ killBump (n⁻¹ • (z - killCentre n))‖ ^ 2 :=
        integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _) (hGn.const_mul _)
          (Eventually.of_forall hpt2)
    _ = 9 * n⁻¹ ^ 2 * (n ^ 3 * ∫ y, ‖fderiv ℝ killBump y‖ ^ 2) := by
        rw [integral_const_mul, hscale]
    _ = 9 * n * ∫ y, ‖fderiv ℝ killBump y‖ ^ 2 := by
        field_simp

/-- **The planted control: at `F = 0` no constant works.** On the flat model chart, where
`flat_scat_poincare` gives the estimate for every `F > 0`, there is no `C` with
`∫ ‖v‖² dμ₂ ≤ C ∫ ‖dsF 0 v‖² dμ₂` for all test one-forms: the cut-off Killing fields `v_n`
have `∫ ‖v_n‖² = n³ ∫ ψ²` but `∫ ‖dsF 0 v_n‖² ≤ 9 n ∫ ‖ψ'‖²`. -/
theorem poincare_fails_at_zero :
    ¬ ∃ C : ℝ, ∀ v : E3 → Vec3C, flatChart.IsTestField v →
      ∫ z, ‖v z‖ ^ 2 ∂flatChart.measureF 2 ≤
        C * ∫ z, ‖flatChart.dsF 0 v z‖ ^ 2 ∂flatChart.measureF 2 := by
  rintro ⟨C, hC⟩
  set A := ∫ y, killBump y ^ 2
  set B := ∫ y, ‖fderiv ℝ killBump y‖ ^ 2
  have hA : 0 < A := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0)
      (f := fun y => killBump y ^ 2) (killBump.continuous.pow 2)
      (killBump.hasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) (by simp))
      (fun y => sq_nonneg _) ?_
    simp [killBump.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)]
  have hB : 0 ≤ B := integral_nonneg fun y => sq_nonneg _
  set n : ℝ := 9 * |C| * B / A + 1
  have hn1 : 1 ≤ n := by
    have : 0 ≤ 9 * |C| * B / A := by positivity
    linarith
  have hn : 0 < n := by linarith
  have h1 := hC _ (isTestField_killField hn)
  rw [integral_killField hn] at h1
  have h2 := integral_dsF_killField_le hn
  have hX : 0 ≤ ∫ z, ‖flatChart.dsF 0 (killField n) z‖ ^ 2 ∂flatChart.measureF 2 :=
    integral_nonneg fun z => sq_nonneg _
  have h3 : C * ∫ z, ‖flatChart.dsF 0 (killField n) z‖ ^ 2 ∂flatChart.measureF 2 ≤
      |C| * (9 * n * B) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) hX).trans
      (mul_le_mul_of_nonneg_left h2 (abs_nonneg C))
  have h4 : n ^ 3 * A ≤ |C| * (9 * n * B) := h1.trans h3
  -- divide by `n > 0`: `n² A ≤ 9 |C| B`, but `n² A ≥ n A > 9 |C| B`
  have h5 : n ^ 2 * A ≤ 9 * |C| * B := by
    have : n * (n ^ 2 * A) ≤ n * (9 * |C| * B) := by nlinarith
    exact le_of_mul_le_mul_left this hn
  have h6 : 9 * |C| * B < n * A := by
    have : n * A = 9 * |C| * B + A := by
      simp only [n]; field_simp
    linarith
  have h7 : n * A ≤ n ^ 2 * A := by
    nlinarith [mul_nonneg (mul_nonneg hn.le (sub_nonneg.2 hn1)) hA.le]
  linarith

end Control

end MathlibExt.Analysis.Scattering.ScatPoincare3D
