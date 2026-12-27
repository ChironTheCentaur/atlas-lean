/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import MathlibExt.Analysis.Scattering.HelmholtzLogStability3D
public import MathlibExt.Analysis.Scattering.HelmholtzWeakDomData3D

/-!
# Helmholtz/Schrödinger stability at wavenumber `k` from data on ONE fixed domain (3D)

Rung R5 of the `k`-explicit Helmholtz/Schrödinger stability line. R4
(`HelmholtzLogStability3D`) needs the weak Cauchy data on every rotated cube `Q_L(cgoFrame ξ)`.
Here the data are given on **one fixed set `Ω`**, in **one fixed frame `b₀`**, with
`X ⊆ Ω ⊆ closedBall 0 R'` and `2R' < L` (so `Ω` lies in every centred cube of side `L`;
e.g. `Ω` = a ball of radius `R'` around the support). It follows the argument of
Krupchyk–Uhlmann 2019 §4 and Isakov 2011, with full weak Cauchy data and an a priori `Ḣ^α` bound
on `q₁ − q₂` in place of their hypotheses; the theorem is not literally theirs. The mathematics
is known; nothing here is new. Read the `k`-gain of the KU-type schedule with a fixed potential
bound `M_q = k² M` (see `helmholtz_increasing_stability_KU_fixedDomain`).

## How

* `DomH1.ofBox`: a weak `H¹(Q_L(b))` representative restricts to a weak `H¹(Ω)` representative
  with derivatives in the frame `b₀` (`D₀ᵢ = ∑ⱼ ⟨b₀ i, b j⟩ Dⱼ`), with
  `‖·‖_{H¹(Ω)} ≤ 3 ‖·‖_{H¹(Q)}` (`domH1Norm_ofBox_le`), and weak solutions restrict to weak
  solutions (`isDomWeakSol_ofBox`, using `∑ᵢ ⟨b₀ i, b j⟩⟨b₀ i, b l⟩ = δ_{jl}`).
* `norm_fourier_contrast_le_of_domData`: R3's pointwise bound with `δ` replaced by `9δ`.
* `helmholtz_log_stability_fixedDomain`, `helmholtz_increasing_stability_KU_fixedDomain`: R4's
  two schedules with the data on `Ω` (constant `9` in front of the data term).

The factor `3` (hence `9`) is a crude frame-change bound (`|⟨b₀ i, b j⟩| ≤ 1`), not optimal
(the exact factor is `1`).
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.HelmholtzFixedDomainStability3D

open MeasureTheory FourierTransform Filter Topology Metric Set
open scoped ENNReal RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.HelmholtzCGOGradient3D
open MathlibExt.Analysis.Scattering.HelmholtzCGOWeakBox3D
open MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D
open MathlibExt.Analysis.Scattering.HelmholtzPointwiseFourier3D
open MathlibExt.Analysis.Scattering.HelmholtzLogStability3D
open MathlibExt.Analysis.Scattering.HelmholtzWeakDomData3D

/-! ### Section 1: frame change -/

section Frame

variable (b₀ b : OrthonormalBasis (Fin 3) ℝ R3)

/-- The change-of-frame coefficient `⟨b₀ i, b j⟩`, as a complex number. -/
def frameC (i j : Fin 3) : ℂ := ((⟪b₀ i, b j⟫ : ℝ) : ℂ)

theorem norm_frameC_le (i j : Fin 3) : ‖frameC b₀ b i j‖ ≤ 1 := by
  unfold frameC
  rw [Complex.norm_real, Real.norm_eq_abs]
  calc |⟪b₀ i, b j⟫| ≤ ‖b₀ i‖ * ‖b j‖ := abs_real_inner_le_norm _ _
    _ = 1 := by rw [b₀.orthonormal.1 i, b.orthonormal.1 j, one_mul]

/-- `∑ᵢ ⟨b₀ i, b j⟩⟨b₀ i, b l⟩ = δ_{jl}`. -/
theorem sum_frameC_mul (j l : Fin 3) :
    ∑ i, frameC b₀ b i j * frameC b₀ b i l = if j = l then 1 else 0 := by
  unfold frameC
  have h := b₀.sum_inner_mul_inner (b j) (b l)
  have h2 : ⟪b j, b l⟫ = if j = l then (1 : ℝ) else 0 := by
    have := (orthonormal_iff_ite.mp b.orthonormal) j l
    simpa using this
  have h3 : ∑ i, ⟪b₀ i, b j⟫ * ⟪b₀ i, b l⟫ = if j = l then (1 : ℝ) else 0 := by
    rw [← h2, ← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm (b₀ i) (b j)]
  have : ((∑ i, ⟪b₀ i, b j⟫ * ⟪b₀ i, b l⟫ : ℝ) : ℂ) = ((if j = l then (1 : ℝ) else 0 : ℝ) : ℂ) :=
    by rw [h3]
  push_cast at this
  rw [this]
  split_ifs <;> simp

/-- Directional derivatives change frame linearly: `∂_{b₀ i} φ = ∑ⱼ ⟨b₀ i, b j⟩ ∂_{b j} φ`. -/
theorem fderiv_frame (φ : R3 → ℂ) (x : R3) (i : Fin 3) :
    fderiv ℝ φ x (b₀ i) = ∑ j, frameC b₀ b i j * fderiv ℝ φ x (b j) := by
  conv_lhs => rw [← b.sum_repr' (b₀ i)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Complex.real_smul, frameC, real_inner_comm]

/-- The bilinear frame identity `∑ᵢ (∑ⱼ cᵢⱼ zⱼ)(∑ₗ cᵢₗ wₗ) = ∑ⱼ zⱼ wⱼ`. -/
theorem sum_frame_bilin (z w : Fin 3 → ℂ) :
    ∑ i, (∑ j, frameC b₀ b i j * z j) * (∑ l, frameC b₀ b i l * w l) = ∑ j, z j * w j := by
  have e := sum_frameC_mul b₀ b
  have e00 := e 0 0; have e01 := e 0 1; have e02 := e 0 2
  have e10 := e 1 0; have e11 := e 1 1; have e12 := e 1 2
  have e20 := e 2 0; have e21 := e 2 1; have e22 := e 2 2
  simp only [Fin.sum_univ_three] at e00 e01 e02 e10 e11 e12 e20 e21 e22 ⊢
  simp only [Fin.isValue, ite_true, Fin.reduceEq, ite_false] at e00 e01 e02 e10 e11 e12 e20 e21 e22
  linear_combination z 0 * w 0 * e00 + z 0 * w 1 * e01 + z 0 * w 2 * e02 +
    z 1 * w 0 * e10 + z 1 * w 1 * e11 + z 1 * w 2 * e12 +
    z 2 * w 0 * e20 + z 2 * w 1 * e21 + z 2 * w 2 * e22

end Frame

/-! ### Section 2: restricting a box solution to `Ω`, in the frame `b₀` -/

section Restrict

variable {b₀ b : OrthonormalBasis (Fin 3) ℝ R3} {L : ℝ} {Ω : Set R3}

theorem domMeasure_le (hΩ : Ω ⊆ boxSet b L) : domMeasure Ω ≤ boxMeasure b L :=
  Measure.restrict_mono hΩ le_rfl

/-- A box representative restricted to `Ω`, with derivatives in the frame `b₀`. -/
def DomH1.ofBox (b₀ : OrthonormalBasis (Fin 3) ℝ R3) (hΩ : Ω ⊆ boxSet b L) (v : BoxH1 b L) :
    DomH1 b₀ Ω where
  u := v.u
  D i := fun x => ∑ j, frameC b₀ b i j * v.D j x
  memLp_u := v.memLp_u.mono_measure (domMeasure_le hΩ)
  memLp_D i := memLp_finsetSum _ fun j _ =>
    ((v.memLp_D j).mono_measure (domMeasure_le hΩ)).const_mul _
  weakDeriv i {φ} h1 h2 h3 := by
    have h3' : tsupport φ ⊆ boxSet b L := h3.trans hΩ
    have z1 : ∀ j, ∀ x, x ∉ boxSet b L → fderiv ℝ φ x (b j) = 0 := fun j x hx =>
      HelmholtzWeakBoxData3D.fderiv_eq_zero_of_tsupport_subset h3' hx _
    have z0 : ∀ x, x ∉ boxSet b L → φ x = 0 := fun x hx =>
      HelmholtzWeakBoxData3D.eq_zero_of_tsupport_subset h3' hx
    have a1 : ∀ j, Integrable fun x => v.u x * fderiv ℝ φ x (b j) := fun j =>
      HelmholtzWeakBoxData3D.integrable_mul_of_vanish v.memLp_u
        (HelmholtzWeakBoxData3D.memLp_fderiv_of_contDiff_one (b := b) (L := L) h1 h2 j) (z1 j)
    have a2 : ∀ j, Integrable fun x => v.D j x * φ x := fun j =>
      HelmholtzWeakBoxData3D.integrable_mul_of_vanish (v.memLp_D j)
        (HelmholtzWeakBoxData3D.memLp_of_contDiff_one (b := b) (L := L) h1 h2) z0
    have e1 : ∫ x, v.u x * fderiv ℝ φ x (b₀ i) =
        ∑ j, frameC b₀ b i j * ∫ x, v.u x * fderiv ℝ φ x (b j) := by
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum _ fun j _ => (a1 j).const_mul _]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [fderiv_frame b₀ b φ x i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have e2 : ∫ x, (∑ j, frameC b₀ b i j * v.D j x) * φ x =
        ∑ j, frameC b₀ b i j * ∫ x, v.D j x * φ x := by
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum _ fun j _ => (a2 j).const_mul _]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e1, e2, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [v.weakDeriv j h1 h2 h3']
    ring

theorem DomH1.ofBox_u (hΩ : Ω ⊆ boxSet b L) (v : BoxH1 b L) : (DomH1.ofBox b₀ hΩ v).u = v.u := rfl

/-- **Norm under restriction and frame change:** `‖v|_Ω‖_{H¹(Ω), b₀} ≤ 3 ‖v‖_{H¹(Q), b}`. -/
theorem domH1Norm_ofBox_le (hL : 0 < L) (hΩ : Ω ⊆ boxSet b L) (v : BoxH1 b L) :
    domH1Norm (DomH1.ofBox b₀ hΩ v) ≤ 3 * boxH1Norm v := by
  have : IsFiniteMeasure (boxMeasure b L) := isFiniteMeasure_boxMeasure hL
  set a := (eLpNorm v.u 2 (boxMeasure b L)).toReal
  set d : Fin 3 → ℝ := fun j => (eLpNorm (v.D j) 2 (boxMeasure b L)).toReal
  have hfin : ∀ j, eLpNorm (v.D j) 2 (boxMeasure b L) ≠ ⊤ := fun j => (v.memLp_D j).eLpNorm_ne_top
  have hu : (eLpNorm (DomH1.ofBox b₀ hΩ v).u 2 (domMeasure Ω)).toReal ≤ a :=
    ENNReal.toReal_mono v.memLp_u.eLpNorm_ne_top (eLpNorm_mono_measure _ (domMeasure_le hΩ))
  have hD : ∀ i, (eLpNorm ((DomH1.ofBox b₀ hΩ v).D i) 2 (domMeasure Ω)).toReal ≤ ∑ j, d j := by
    intro i
    have hfun : (DomH1.ofBox b₀ hΩ v).D i = ∑ j, fun x => frameC b₀ b i j * v.D j x := by
      funext x; simp [DomH1.ofBox, Finset.sum_apply]
    have h1 : eLpNorm ((DomH1.ofBox b₀ hΩ v).D i) 2 (domMeasure Ω) ≤
        ∑ j, eLpNorm (v.D j) 2 (boxMeasure b L) := by
      rw [hfun]
      refine (eLpNorm_sum_le (by norm_num)).trans ?_
      refine Finset.sum_le_sum fun j _ => ?_
      refine (eLpNorm_mono (((v.memLp_D j).mono_measure
        (domMeasure_le hΩ)).aestronglyMeasurable.const_mul _) fun x => ?_).trans
        (eLpNorm_mono_measure _ (domMeasure_le hΩ))
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_frameC_le b₀ b i j)
    have h2 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun j _ => hfin j) h1
    rwa [ENNReal.toReal_sum fun j _ => hfin j] at h2
  have hd0 : ∀ j, 0 ≤ d j := fun j => ENNReal.toReal_nonneg
  have hS0 : 0 ≤ ∑ j, d j := Finset.sum_nonneg fun j _ => hd0 j
  have hu0 : 0 ≤ (eLpNorm (DomH1.ofBox b₀ hΩ v).u 2 (domMeasure Ω)).toReal := ENNReal.toReal_nonneg
  have hDi : ∀ i, (eLpNorm ((DomH1.ofBox b₀ hΩ v).D i) 2 (domMeasure Ω)).toReal ^ 2 ≤
      (∑ j, d j) ^ 2 := fun i => pow_le_pow_left₀ ENNReal.toReal_nonneg (hD i) 2
  unfold domH1Norm boxH1Norm
  rw [show (3 : ℝ) = Real.sqrt 9 by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    ← Real.sqrt_mul (by norm_num)]
  refine Real.sqrt_le_sqrt ?_
  have hsq : (∑ j, d j) ^ 2 ≤ 3 * ∑ j, d j ^ 2 := by
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg (d 0 - d 1), sq_nonneg (d 1 - d 2), sq_nonneg (d 0 - d 2)]
  have hsum : ∑ i : Fin 3, (eLpNorm ((DomH1.ofBox b₀ hΩ v).D i) 2 (domMeasure Ω)).toReal ^ 2 ≤
      3 * (∑ j, d j) ^ 2 := by
    calc _ ≤ ∑ _i : Fin 3, (∑ j, d j) ^ 2 := Finset.sum_le_sum fun i _ => hDi i
      _ = 3 * (∑ j, d j) ^ 2 := by simp
  have hu2 : (eLpNorm (DomH1.ofBox b₀ hΩ v).u 2 (domMeasure Ω)).toReal ^ 2 ≤ a ^ 2 :=
    pow_le_pow_left₀ hu0 hu 2
  have ha0 : 0 ≤ a ^ 2 := sq_nonneg _
  change _ ≤ 9 * (a ^ 2 + ∑ j, d j ^ 2)
  nlinarith

/-- A bounded potential on the box is bounded on `Ω`. -/
theorem domBounded_of_boxBounded {q : R3 → ℂ} (hΩ : Ω ⊆ boxSet b L) (hq : BoxBounded b L q) :
    DomBounded Ω q := by
  obtain ⟨hm, M, hM⟩ := hq
  exact ⟨hm.mono_measure (domMeasure_le hΩ), M, ae_mono (domMeasure_le hΩ) hM⟩

/-- **Weak solutions restrict:** a weak solution in the box `Q_L(b)` restricts to a weak solution in
`Ω`, with derivatives in the frame `b₀`. -/
theorem isDomWeakSol_ofBox {k : ℝ} {q : R3 → ℂ} (hq : BoxBounded b L q) (hΩ : Ω ⊆ boxSet b L)
    {v : BoxH1 b L} (hv : IsBoxWeakSol b L k q v) :
    IsDomWeakSol b₀ Ω k q (DomH1.ofBox b₀ hΩ v) := by
  intro φ hφ
  have hφb : IsBoxTest b L φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hΩ⟩
  have h0 := hv hφb
  unfold boxFormRaw at h0
  unfold domFormRaw
  rw [hφb.setIntegral_mul,
    Finset.sum_congr rfl fun j _ => hφb.setIntegral_mul_fderiv _ j] at h0
  rw [hφ.setIntegral_mul, Finset.sum_congr rfl fun i _ => hφ.setIntegral_mul_fderiv _ i]
  have hdom : DomBounded Ω q := domBounded_of_boxBounded hΩ hq
  have iD : ∀ i, Integrable fun x => (DomH1.ofBox b₀ hΩ v).D i x * fderiv ℝ φ x (b₀ i) :=
    fun i => dom_integrable_mul_of_vanish ((DomH1.ofBox b₀ hΩ v).memLp_D i)
      (hφ.memLp_fderiv i) fun x hx => hφ.fderiv_eq_zero hx _
  have iB : ∀ j, Integrable fun x => v.D j x * fderiv ℝ φ x (b j) :=
    fun j => HelmholtzWeakBoxData3D.integrable_mul_of_vanish (v.memLp_D j)
      (hφb.memLp_fderiv j) fun x hx => hφb.fderiv_eq_zero hx _
  have hgrad : ∑ i, ∫ x, (DomH1.ofBox b₀ hΩ v).D i x * fderiv ℝ φ x (b₀ i) =
      ∑ j, ∫ x, v.D j x * fderiv ℝ φ x (b j) := by
    rw [← integral_finsetSum _ fun i _ => iD i, ← integral_finsetSum _ fun j _ => iB j]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [DomH1.ofBox, fderiv_frame b₀ b φ x]
    exact sum_frame_bilin b₀ b (fun j => v.D j x) (fun j => fderiv ℝ φ x (b j))
  rw [hgrad]
  simpa [DomH1.ofBox] using h0

end Restrict

/-! ### Section 3: the pointwise Fourier bound from data on `Ω` -/

section Pointwise

variable {X : Set R3}

/-- **Pointwise Fourier bound from data on one fixed domain.** As R3's
`norm_fourier_contrast_le_of_dataDist`, but the weak Cauchy data at wavenumber `k` are given on a
fixed set `Ω` (`X ⊆ Ω ⊆ closedBall 0 R'`, `2R' < L`) in a fixed frame `b₀`:
`|𝓕(1_X k²(η₁ − η₂))(ξ/2π)| ≤ 9δ S² + 2L³k²M(2ε + ε²)`. -/
theorem norm_fourier_contrast_le_of_domData (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (k : ℝ) (η₁ η₂ : LInfR3 X) (ξ : R3)
    {s L M δ R' : ℝ} (hs : 0 < s) (hRL : 2 * R < L) (hM₁ : ‖η₁‖ ≤ M) (hM₂ : ‖η₂‖ ≤ M)
    (hsM : L * k ^ 2 * M / (2 * Real.pi) < s) (hδ : 0 ≤ δ)
    (b₀ : OrthonormalBasis (Fin 3) ℝ R3) {Ω : Set R3} (hXΩ : X ⊆ Ω)
    (hΩR : Ω ⊆ Metric.closedBall (0 : R3) R') (hR'L : 2 * R' < L)
    (hdata : HasDomDataDistLe b₀ Ω k (cgoPotential k X η₁) (cgoPotential k X η₂) δ) :
    ‖𝓕 (contrastExt X (((k : ℂ) ^ 2) • (η₁ - η₂))) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
      9 * δ * cgoFrameH1Bound L k ξ s M ^ 2 +
        L ^ 3 * (2 * k ^ 2 * M) * (2 * remEps L k M s + remEps L k M s ^ 2) := by
  have hL : 0 < L := by linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM₁
  have hkM : ∀ t : ℝ, 0 ≤ t → t ≤ M → L * k ^ 2 * t / (2 * Real.pi) < s := fun t ht htM =>
    lt_of_le_of_lt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left htM (by positivity)) (by positivity)) hsM
  have hc₁ := hkM _ (norm_nonneg _) hM₁
  have hc₂ := hkM _ (norm_nonneg _) hM₂
  set f : LInfR3 X := ((k : ℂ) ^ 2) • (η₁ - η₂)
  set S := cgoFrameH1Bound L k ξ s M
  set ε := remEps L k M s
  have hε0 : 0 ≤ ε := remEps_nonneg hL.le hM0 hsM
  have hα : 0 ≤ cgoAlpha k s := Real.sqrt_nonneg _
  have hS0 : 0 ≤ S := cgoH1Bound_nonneg hL.le (by positivity) hM0 hsM
  have hΩbox : Ω ⊆ boxSet (cgoFrame ξ) L := hΩR.trans (closedBall_subset_boxSet hR'L _)
  have hXbox : X ⊆ boxSet (cgoFrame ξ) L := hXsub.trans (closedBall_subset_boxSet hRL _)
  set v₁ := cgoBoxH1 (cdot_cgoVec2_self ξ k s) (cgoVec2_im ξ k s) (admissible_cgoVec2 ξ k hs)
    hL hX η₁ hc₁
  set v₂ := cgoBoxH1 (cdot_cgoVec1Neg_self ξ k s) (cgoVec1Neg_im ξ k s)
    (admissible_cgoVec1Neg ξ k hs) hL hX η₂ hc₂
  -- data part: Alessandrini with error on `Ω`, for the restricted Sylvester–Uhlmann pair
  have hA := alessandrini_dom_of_dataDist
    (domBounded_of_boxBounded hΩbox (boxBounded_cgoPotential k hX hXsub hRL η₁))
    (domBounded_of_boxBounded hΩbox (boxBounded_cgoPotential k hX hXsub hRL η₂)) hdata
    (isDomWeakSol_ofBox (b₀ := b₀) (boxBounded_cgoPotential k hX hXsub hRL η₁) hΩbox
      (isBoxWeakSol_cgoWaveR (cdot_cgoVec2_self ξ k s) (cgoVec2_im ξ k s)
        (admissible_cgoVec2 ξ k hs) hL hX hXsub hRL η₁ hc₁ : IsBoxWeakSol _ _ _ _ v₁))
    (isDomWeakSol_ofBox (b₀ := b₀) (boxBounded_cgoPotential k hX hXsub hRL η₂) hΩbox
      (isBoxWeakSol_cgoWaveR (cdot_cgoVec1Neg_self ξ k s) (cgoVec1Neg_im ξ k s)
        (admissible_cgoVec1Neg ξ k hs) hL hX hXsub hRL η₂ hc₂ : IsBoxWeakSol _ _ _ _ v₂))
  have hF0 : ∀ x, x ∉ X → (cgoPotential k X η₁ x - cgoPotential k X η₂ x) * v₁.u x * v₂.u x = 0 :=
    fun x hx => by simp [cgoPotential, indicator_of_notMem hx]
  have hI : ∫ x in Ω, (cgoPotential k X η₁ x - cgoPotential k X η₂ x) *
      (DomH1.ofBox b₀ hΩbox v₁).u x * (DomH1.ofBox b₀ hΩbox v₂).u x =
      cgoProductPairing hX hR k η₁ η₂ f ξ s hRL := by
    rw [DomH1.ofBox_u, DomH1.ofBox_u,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hF0 x fun h => hx (hXΩ h),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hF0 x fun h => hx (hXbox h)]
    exact integral_box_potential_sub_mul_eq_pairing hX hR hXsub k η₁ η₂ ξ hs hRL
  rw [hI] at hA
  have hN₁ := (domH1Norm_ofBox_le (b₀ := b₀) hL hΩbox v₁).trans
    (mul_le_mul_of_nonneg_left (boxH1Norm_cgoBoxH1_cgoVec2_le ξ k hs hL hX η₁ hc₁ hM₁ hsM)
      (by norm_num))
  have hN₂ := (domH1Norm_ofBox_le (b₀ := b₀) hL hΩbox v₂).trans
    (mul_le_mul_of_nonneg_left (boxH1Norm_cgoBoxH1_cgoVec1Neg_le ξ k hs hL hX η₂ hc₂ hM₂ hsM)
      (by norm_num))
  have hP : ‖cgoProductPairing hX hR k η₁ η₂ f ξ s hRL‖ ≤ 9 * δ * S ^ 2 := by
    refine hA.trans ?_
    calc δ * domH1Norm (DomH1.ofBox b₀ hΩbox v₁) * domH1Norm (DomH1.ofBox b₀ hΩbox v₂)
        ≤ δ * (3 * S) * (3 * S) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hN₁ hδ) hN₂ (by unfold domH1Norm; positivity)
            (by positivity)
      _ = 9 * δ * S ^ 2 := by ring
  -- remainder part: main's product asymptotics
  have hE := norm_cgoProductPairing_sub_fourier_le hX hR hXsub k η₁ η₂ f ξ hs hRL hc₁ hc₂
  have hε₁ : L * k ^ 2 * ‖η₁‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η₁‖) ≤ ε :=
    remEps_mono hL.le (norm_nonneg _) hM₁ hsM
  have hε₂ : L * k ^ 2 * ‖η₂‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η₂‖) ≤ ε :=
    remEps_mono hL.le (norm_nonneg _) hM₂ hsM
  have hε₁0 : 0 ≤ L * k ^ 2 * ‖η₁‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η₁‖) :=
    remEps_nonneg hL.le (norm_nonneg _) hc₁
  have hε₂0 : 0 ≤ L * k ^ 2 * ‖η₂‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η₂‖) :=
    remEps_nonneg hL.le (norm_nonneg _) hc₂
  have hf : ‖f‖ ≤ 2 * k ^ 2 * M := by
    simp only [f]
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have := (norm_sub_le η₁ η₂).trans (add_le_add hM₁ hM₂)
    nlinarith [sq_nonneg k]
  have hE' : ‖cgoProductPairing hX hR k η₁ η₂ f ξ s hRL -
      𝓕 (contrastExt X f) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
      L ^ 3 * (2 * k ^ 2 * M) * (2 * ε + ε ^ 2) := by
    refine hE.trans ?_
    have hsum := add_le_add (add_le_add hε₁ hε₂) (mul_le_mul hε₁ hε₂ hε₂0 hε0)
    calc _ ≤ L ^ 3 * (2 * k ^ 2 * M) * (ε + ε + ε * ε) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hf (by positivity)) hsum (by positivity)
            (by positivity)
      _ = _ := by ring
  calc ‖𝓕 (contrastExt X f) ((2 * Real.pi)⁻¹ • ξ)‖
      ≤ ‖cgoProductPairing hX hR k η₁ η₂ f ξ s hRL‖ +
          ‖cgoProductPairing hX hR k η₁ η₂ f ξ s hRL -
            𝓕 (contrastExt X f) ((2 * Real.pi)⁻¹ • ξ)‖ := by
        have := norm_sub_le (cgoProductPairing hX hR k η₁ η₂ f ξ s hRL)
          (cgoProductPairing hX hR k η₁ η₂ f ξ s hRL - 𝓕 (contrastExt X f) ((2 * Real.pi)⁻¹ • ξ))
        rwa [sub_sub_cancel] at this
    _ ≤ _ := add_le_add hP hE'

end Pointwise

/-! ### Section 4: band bound, `L²` bound and the two schedules from data on `Ω` -/

section Stability

variable {X : Set R3}

/-- **Pointwise Fourier bound on the band.** With `s = T/(8L)` and all frequencies `ζ` in
`closedBall 0 ρ`, `8πLρ ≤ T`, the data on the fixed domain `Ω` give
`|𝓕(1_X k²(η₁ − η₂))(ζ)| ≤ 9δ e^{T/2} (P₀ + P₁ T/(8L))² + C_E / T`. -/
theorem norm_fourier_le_of_domData_band (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (k : ℝ) (η₁ η₂ : LInfR3 X) {L M δ T ρ : ℝ}
    (hRL : 2 * R < L) (hM₁ : ‖η₁‖ ≤ M) (hM₂ : ‖η₂‖ ≤ M) (hδ : 0 ≤ δ)
    (b₀ : OrthonormalBasis (Fin 3) ℝ R3) {Ω : Set R3} {R' : ℝ} (hXΩ : X ⊆ Ω)
    (hΩR : Ω ⊆ Metric.closedBall (0 : R3) R') (hR'L : 2 * R' < L)
    (hdata : HasDomDataDistLe b₀ Ω k (cgoPotential k X η₁) (cgoPotential k X η₂) δ)
    (hT1 : 8 * L ≤ T) (hT2 : 8 * L * (L * k ^ 2 * M / Real.pi) ≤ T)
    (hT3 : 8 * Real.pi * L * ρ ≤ T) (ζ : R3) (hζ : ‖ζ‖ ≤ ρ) :
    ‖𝓕 (contrastExt X (((k : ℂ) ^ 2) • (η₁ - η₂))) ζ‖ ≤
      9 * δ * Real.exp (T / 2) * (helmP0 L k M + helmP1 L * (T / (8 * L))) ^ 2 +
        helmCE L k M / T := by
  have hπ := Real.pi_pos
  have hL : 0 < L := by linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM₁
  have h8L : 0 < 8 * L := by positivity
  set s := T / (8 * L) with hsdef
  have hs1 : 1 ≤ s := by rw [hsdef, le_div_iff₀ h8L]; linarith
  have hs0 : 0 < s := by linarith
  have hT0 : 0 < T := by linarith
  have hsK : L * k ^ 2 * M / Real.pi ≤ s := by rw [hsdef, le_div_iff₀ h8L]; linarith
  have hsM : L * k ^ 2 * M / (2 * Real.pi) < s := by
    have : L * k ^ 2 * M / (2 * Real.pi) = L * k ^ 2 * M / Real.pi / 2 := by
      field_simp
    rw [this]; linarith
  set ξ : R3 := (2 * Real.pi) • ζ with hξdef
  have hζeq : (2 * Real.pi)⁻¹ • ξ = ζ := by
    rw [hξdef, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  have hξ : ‖ξ‖ ≤ 2 * s := by
    rw [hξdef, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : Real.pi * ρ ≤ s := by rw [hsdef, le_div_iff₀ h8L]; linarith
    nlinarith
  have h := norm_fourier_contrast_le_of_domData hX hR hXsub k η₁ η₂ ξ hs0 hRL hM₁ hM₂ hsM hδ
    b₀ hXΩ hΩR hR'L hdata
  rw [hζeq] at h
  have hS := cgoFrameH1Bound_le_band ξ hL hM0 hT1 hT2 hξ
  rw [← hsdef] at hS
  have hα : 0 ≤ cgoAlpha k s := Real.sqrt_nonneg _
  have hS0 : 0 ≤ cgoFrameH1Bound L k ξ s M :=
    cgoH1Bound_nonneg hL.le (by positivity) hM0 hsM
  have hdataT : 9 * δ * cgoFrameH1Bound L k ξ s M ^ 2 ≤
      9 * δ * Real.exp (T / 2) * (helmP0 L k M + helmP1 L * s) ^ 2 := by
    have hsq := pow_le_pow_left₀ hS0 hS 2
    have he : (Real.exp (T / 4) * (helmP0 L k M + helmP1 L * s)) ^ 2 =
        Real.exp (T / 2) * (helmP0 L k M + helmP1 L * s) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
    rw [mul_assoc (9 * δ)]
    exact mul_le_mul_of_nonneg_left (hsq.trans he.le) (by positivity)
  obtain ⟨hε1, hε2⟩ := remEps_le_of_ge hL.le hM0 hs0 hsK
  have hε0 : 0 ≤ remEps L k M s := by
    unfold remEps
    have : L * k ^ 2 * M ≤ Real.pi * s := by rw [div_le_iff₀ hπ] at hsK; linarith
    exact div_nonneg (by positivity) (by nlinarith)
  have hε : remEps L k M s ≤ 1 := hε1.trans hε2
  have herr : L ^ 3 * (2 * k ^ 2 * M) * (2 * remEps L k M s + remEps L k M s ^ 2) ≤
      helmCE L k M / T := by
    have hq : 2 * remEps L k M s + remEps L k M s ^ 2 ≤ 3 * (L * k ^ 2 * M / Real.pi / s) := by
      nlinarith
    have hC : 0 ≤ L ^ 3 * (2 * k ^ 2 * M) := by positivity
    calc _ ≤ L ^ 3 * (2 * k ^ 2 * M) * (3 * (L * k ^ 2 * M / Real.pi / s)) :=
          mul_le_mul_of_nonneg_left hq hC
      _ = helmCE L k M / T := by
          unfold helmCE; rw [hsdef]; field_simp; ring
  linarith

/-! ### Section 4: the `L²` bound with a free parameter `T` -/

/-- **`L²` stability with a free parameter `T`.** Under the data hypothesis on the fixed domain `Ω`,
the a priori Sobolev bound, and `T ≥ 8L`, `T ≥ 8L(Lk²M/π)`, `T ≥ 8πL ρ_T`:
`‖1_X f‖_{L²} ≤ √(4π/3) 9δ e^{T/2} (P₀ + P₁ T/(8L))² ρ_T^{3/2}
  + (√(4π/3) C_E + S_H) (T⁻¹)^{2α/(2α+3)}`,
`f = k²(η₁ − η₂)`, `ρ_T = bandRadius α T`. -/
theorem norm_contrastL2_le_of_domData_free (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (k : ℝ) (η₁ η₂ : LInfR3 X) {L M δ T α S_H : ℝ}
    (hRL : 2 * R < L) (hM₁ : ‖η₁‖ ≤ M) (hM₂ : ‖η₂‖ ≤ M) (hδ : 0 ≤ δ)
    (b₀ : OrthonormalBasis (Fin 3) ℝ R3) {Ω : Set R3} {R' : ℝ} (hXΩ : X ⊆ Ω)
    (hΩR : Ω ⊆ Metric.closedBall (0 : R3) R') (hR'L : 2 * R' < L)
    (hdata : HasDomDataDistLe b₀ Ω k (cgoPotential k X η₁) (cgoPotential k X η₂) δ)
    (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) *
      ‖𝓕 (contrastExt X (((k : ℂ) ^ 2) • (η₁ - η₂))) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) *
      ‖𝓕 (contrastExt X (((k : ℂ) ^ 2) • (η₁ - η₂))) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hT1 : 8 * L ≤ T) (hT2 : 8 * L * (L * k ^ 2 * M / Real.pi) ≤ T)
    (hT3 : 8 * Real.pi * L * bandRadius α T ≤ T) :
    ‖(memLp_two_contrastExt hX hR hXsub (((k : ℂ) ^ 2) • (η₁ - η₂))).toLp
        (contrastExt X (((k : ℂ) ^ 2) • (η₁ - η₂)))‖ ≤
      Real.sqrt (4 * Real.pi / 3) *
          (9 * δ * Real.exp (T / 2) * (helmP0 L k M + helmP1 L * (T / (8 * L))) ^ 2) *
          bandRadius α T ^ ((3 : ℝ) / 2) +
        (Real.sqrt (4 * Real.pi / 3) * helmCE L k M + S_H) * (T⁻¹) ^ (2 * α / (2 * α + 3)) := by
  have hL : 0 < L := by linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM₁
  have hT0 : 0 < T := by linarith
  set ρ := bandRadius α T with hρdef
  have hρ : 0 < ρ := bandRadius_pos hT0
  set D := 9 * δ * Real.exp (T / 2) * (helmP0 L k M + helmP1 L * (T / (8 * L))) ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  have hCE := helmCE_nonneg (k := k) hL.le hM0
  have hE : 0 ≤ D + helmCE L k M / T := by positivity
  have hF : ∀ ζ ∈ Metric.closedBall (0 : R3) ρ,
      ‖𝓕 (contrastExt X (((k : ℂ) ^ 2) • (η₁ - η₂))) ζ‖ ≤ D + helmCE L k M / T := by
    intro ζ hζ
    rw [mem_closedBall_zero_iff] at hζ
    exact norm_fourier_le_of_domData_band hX hR hXsub k η₁ η₂ hRL hM₁ hM₂ hδ b₀ hXΩ hΩR hR'L
      hdata hT1 hT2
      hT3 ζ hζ
  have hL2 := norm_contrastL2_le_of_fourier_ball' hX hR hXsub _ hα hSH hρ hE hF hsob_int hsob_le
  have hbal := optimal_cutoff_balance (A := Real.sqrt (4 * Real.pi / 3) * helmCE L k M)
    (B := S_H) hα (inv_pos.mpr hT0)
  have hbal' : Real.sqrt (4 * Real.pi / 3) * helmCE L k M * T⁻¹ * ρ ^ ((3 : ℝ) / 2) +
      S_H / ρ ^ α = (Real.sqrt (4 * Real.pi / 3) * helmCE L k M + S_H) *
        (T⁻¹) ^ (2 * α / (2 * α + 3)) := hbal
  calc _ ≤ Real.sqrt (4 * Real.pi / 3) * (D + helmCE L k M / T) * ρ ^ ((3 : ℝ) / 2) +
        S_H / ρ ^ α := hL2
    _ = Real.sqrt (4 * Real.pi / 3) * D * ρ ^ ((3 : ℝ) / 2) +
        (Real.sqrt (4 * Real.pi / 3) * helmCE L k M * T⁻¹ * ρ ^ ((3 : ℝ) / 2) +
          S_H / ρ ^ α) := by rw [div_eq_mul_inv]; ring
    _ = _ := by rw [hbal']

/-- **`k`-explicit logarithmic `L²` stability at wavenumber `k`** (schedule `T = log(1/δ)`).
For `0 < δ < 1` with `ℓ = log(1/δ) ≥ max(8L, 8L(Lk²M/π), (8πL)^{(2α+3)/(2α+1)})`,
`‖q₁ − q₂‖_{L²} ≤ 9 √(4π/3) √δ (P₀ + P₁ ℓ/(8L))² ρ_ℓ^{3/2} + (√(4π/3) C_E + S_H) (ℓ⁻¹)^{2α/(2α+3)}`,
`q₁ − q₂ = 1_X k²(η₁ − η₂)`. All constants explicit and polynomial in `k`; the data part is
`O(√δ · polylog)`, the error part `O((log 1/δ)^{-2α/(2α+3)})`.
Scope: weak Cauchy data at wavenumber `k` on ONE fixed set `Ω` with `X ⊆ Ω ⊆ closedBall 0 R'`,
`2R' < L`, in one fixed frame `b₀` (data term has the extra factor `9`); a priori `Ḣ^α`
bound `S_H` on `q₁ − q₂`; potentials `k² 1_X η`. -/
theorem helmholtz_log_stability_fixedDomain (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (k : ℝ) (η₁ η₂ : LInfR3 X) {L M δ α S_H : ℝ}
    (hRL : 2 * R < L) (hM₁ : ‖η₁‖ ≤ M) (hM₂ : ‖η₂‖ ≤ M) (hδ0 : 0 < δ)
    (b₀ : OrthonormalBasis (Fin 3) ℝ R3) {Ω : Set R3} {R' : ℝ} (hXΩ : X ⊆ Ω)
    (hΩR : Ω ⊆ Metric.closedBall (0 : R3) R') (hR'L : 2 * R' < L)
    (hdata : HasDomDataDistLe b₀ Ω k (cgoPotential k X η₁) (cgoPotential k X η₂) δ)
    (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) *
      ‖𝓕 (contrastExt X (((k : ℂ) ^ 2) • (η₁ - η₂))) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) *
      ‖𝓕 (contrastExt X (((k : ℂ) ^ 2) • (η₁ - η₂))) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hℓ1 : 8 * L ≤ Real.log (1 / δ))
    (hℓ2 : 8 * L * (L * k ^ 2 * M / Real.pi) ≤ Real.log (1 / δ))
    (hℓ3 : (8 * Real.pi * L) ^ ((2 * α + 3) / (2 * α + 1)) ≤ Real.log (1 / δ)) :
    ‖(memLp_two_contrastExt hX hR hXsub (((k : ℂ) ^ 2) • (η₁ - η₂))).toLp
        (contrastExt X (((k : ℂ) ^ 2) • (η₁ - η₂)))‖ ≤
      Real.sqrt (4 * Real.pi / 3) *
          (9 * Real.sqrt δ * (helmP0 L k M + helmP1 L * (Real.log (1 / δ) / (8 * L))) ^ 2) *
          bandRadius α (Real.log (1 / δ)) ^ ((3 : ℝ) / 2) +
        (Real.sqrt (4 * Real.pi / 3) * helmCE L k M + S_H) *
          ((Real.log (1 / δ))⁻¹) ^ (2 * α / (2 * α + 3)) := by
  have hL : 0 < L := by linarith
  have hℓ0 : 0 < Real.log (1 / δ) := by linarith
  have h := norm_contrastL2_le_of_domData_free hX hR hXsub k η₁ η₂ hRL hM₁ hM₂ hδ0.le b₀ hXΩ hΩR
    hR'L hdata hα
    hSH hsob_int hsob_le hℓ1 hℓ2 (eightPiL_bandRadius_le hL hα hℓ0 hℓ3)
  rwa [mul_assoc 9 δ, mul_exp_half_log_inv hδ0] at h

/-- **Increasing stability of Krupchyk–Uhlmann type** (schedule `T = log(1/δ) + 8L|k|`).
Same hypotheses as `helmholtz_log_stability`. Then
`‖q₁ − q₂‖_{L²} ≤ 9 √(4π/3) e^{4L|k|} √δ (P₀ + P₁ T/(8L))² ρ_T^{3/2} +
  (√(4π/3) C_E + S_H) (log(1/δ) + 8L|k|)^{-2α/(2α+3)}`:
at the price of a Hölder constant `e^{4L|k|}` (Krupchyk–Uhlmann type, cf. their Thm 1.2; NOT the
polynomial-constant form of INUW 2014, Thm 1.1). The `k`-gain must be read with a FIXED potential
bound `M_q` (`M = M_q / k²`, `k ≠ 0`): then `C_E = 48 L⁵ M_q² / π` and the thresholds are
`k`-free, and the error part decreases as `|k|` grows. With `M` (the bound on `η`) fixed instead,
`C_E` grows like `k⁴` and the error part grows with `k`. This substitution is not a separate Lean
statement here.
Scope as in `helmholtz_log_stability_fixedDomain` (data on one fixed set `Ω`). -/
theorem helmholtz_increasing_stability_KU_fixedDomain (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (k : ℝ) (η₁ η₂ : LInfR3 X) {L M δ α S_H : ℝ}
    (hRL : 2 * R < L) (hM₁ : ‖η₁‖ ≤ M) (hM₂ : ‖η₂‖ ≤ M) (hδ0 : 0 < δ)
    (b₀ : OrthonormalBasis (Fin 3) ℝ R3) {Ω : Set R3} {R' : ℝ} (hXΩ : X ⊆ Ω)
    (hΩR : Ω ⊆ Metric.closedBall (0 : R3) R') (hR'L : 2 * R' < L)
    (hdata : HasDomDataDistLe b₀ Ω k (cgoPotential k X η₁) (cgoPotential k X η₂) δ)
    (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) *
      ‖𝓕 (contrastExt X (((k : ℂ) ^ 2) • (η₁ - η₂))) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) *
      ‖𝓕 (contrastExt X (((k : ℂ) ^ 2) • (η₁ - η₂))) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hℓ1 : 8 * L ≤ Real.log (1 / δ))
    (hℓ2 : 8 * L * (L * k ^ 2 * M / Real.pi) ≤ Real.log (1 / δ))
    (hℓ3 : (8 * Real.pi * L) ^ ((2 * α + 3) / (2 * α + 1)) ≤ Real.log (1 / δ)) :
    ‖(memLp_two_contrastExt hX hR hXsub (((k : ℂ) ^ 2) • (η₁ - η₂))).toLp
        (contrastExt X (((k : ℂ) ^ 2) • (η₁ - η₂)))‖ ≤
      Real.sqrt (4 * Real.pi / 3) *
          (9 * (Real.exp (4 * L * |k|) * Real.sqrt δ) *
            (helmP0 L k M + helmP1 L * ((Real.log (1 / δ) + 8 * L * |k|) / (8 * L))) ^ 2) *
          bandRadius α (Real.log (1 / δ) + 8 * L * |k|) ^ ((3 : ℝ) / 2) +
        (Real.sqrt (4 * Real.pi / 3) * helmCE L k M + S_H) *
          ((Real.log (1 / δ) + 8 * L * |k|)⁻¹) ^ (2 * α / (2 * α + 3)) := by
  have hL : 0 < L := by linarith
  have hℓ0 : 0 < Real.log (1 / δ) := by linarith
  have hk : 0 ≤ 8 * L * |k| := by positivity
  set T := Real.log (1 / δ) + 8 * L * |k| with hTdef
  have hT0 : 0 < T := by linarith
  have h := norm_contrastL2_le_of_domData_free hX hR hXsub k η₁ η₂ hRL hM₁ hM₂ hδ0.le b₀ hXΩ hΩR
    hR'L hdata hα
    hSH hsob_int hsob_le (by linarith) (by linarith)
    (eightPiL_bandRadius_le hL hα hT0 (by linarith))
  have he : δ * Real.exp (T / 2) = Real.exp (4 * L * |k|) * Real.sqrt δ := by
    rw [← mul_exp_half_log_inv hδ0, hTdef, show (Real.log (1 / δ) + 8 * L * |k|) / 2 =
      Real.log (1 / δ) / 2 + 4 * L * |k| by ring, Real.exp_add]
    ring
  rwa [mul_assoc 9 δ, he] at h

/-- **The hypotheses of `helmholtz_log_stability_fixedDomain` hold together** (with `η₁ = η₂`,
for any set `Ω` and frame `b₀`: the data, Sobolev and threshold hypotheses are not
contradictory). Non-vacuity is shown only for `η₁ = η₂`; the geometric hypotheses are not part of
this lemma. -/
theorem helmholtz_log_stability_fixedDomain_hyps_consistent (hX : MeasurableSet X) (k : ℝ)
    (η : LInfR3 X) {L α : ℝ} (hL : 0 < L) (b₀ : OrthonormalBasis (Fin 3) ℝ R3) (Ω : Set R3) :
    ∃ M δ S_H : ℝ, ‖η‖ ≤ M ∧ 0 < δ ∧ 0 ≤ S_H ∧
      HasDomDataDistLe b₀ Ω k (cgoPotential k X η) (cgoPotential k X η) δ ∧
      Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) *
        ‖𝓕 (contrastExt X (((k : ℂ) ^ 2) • (η - η))) ζ‖ ^ 2) volume ∧
      (∫ ζ : R3, ‖ζ‖ ^ (2 * α) *
        ‖𝓕 (contrastExt X (((k : ℂ) ^ 2) • (η - η))) ζ‖ ^ 2) ≤ S_H ^ 2 ∧
      8 * L ≤ Real.log (1 / δ) ∧
      8 * L * (L * k ^ 2 * ‖η‖ / Real.pi) ≤ Real.log (1 / δ) ∧
      (8 * Real.pi * L) ^ ((2 * α + 3) / (2 * α + 1)) ≤ Real.log (1 / δ) := by
  set ℓ := 8 * L + 8 * L * (L * k ^ 2 * ‖η‖ / Real.pi) +
    (8 * Real.pi * L) ^ ((2 * α + 3) / (2 * α + 1)) with hℓ
  have h1 : 0 ≤ 8 * L * (L * k ^ 2 * ‖η‖ / Real.pi) := by positivity
  have h2 : 0 ≤ (8 * Real.pi * L) ^ ((2 * α + 3) / (2 * α + 1)) :=
    Real.rpow_nonneg (by positivity) _
  have hlog : Real.log (1 / Real.exp (-ℓ)) = ℓ := by
    rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
  have hz : (((k : ℂ) ^ 2) • (η - η) : LInfR3 X) = 0 := by rw [sub_self, smul_zero]
  have hF : ∀ ζ : R3, 𝓕 (contrastExt X 0) ζ = 0 := by
    intro ζ
    have h0 : ((0 : LInfR3 X) : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X] 0 :=
      Lp.coeFn_zero _ _ _
    have hae : contrastExt X 0 =ᵐ[volume] fun _ => (0 : ℂ) := by
      filter_upwards [(ae_restrict_iff' hX).mp h0] with x hx
      unfold contrastExt
      by_cases hxX : x ∈ X
      · rw [indicator_of_mem hxX, hx hxX]; rfl
      · rw [indicator_of_notMem hxX]
    rw [Real.fourier_eq]
    refine (integral_congr_ae ?_).trans (integral_zero R3 ℂ)
    filter_upwards [hae] with x hx
    simp [hx]
  refine ⟨‖η‖, Real.exp (-ℓ), 0, le_rfl, Real.exp_pos _, le_rfl,
    (hasDomDataDistLe_self k _).mono (Real.exp_pos _).le, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hz]
    simp only [hF, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact integrable_zero _ _ _
  · rw [hz]; simp [hF]
  · rw [hlog]; linarith
  · rw [hlog]; linarith
  · rw [hlog]; linarith

end Stability

end MathlibExt.Analysis.Scattering.HelmholtzFixedDomainStability3D
