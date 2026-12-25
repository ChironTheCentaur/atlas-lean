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
e.g. `Ω` = a ball of radius `R'` around the support). This is a formalization of known
mathematics (Isakov 2011; Krupchyk–Uhlmann 2019, §4). Nothing here is new.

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
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by norm_num)]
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
  show _ ≤ 9 * (a ^ 2 + ∑ j, d j ^ 2)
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

end MathlibExt.Analysis.Scattering.HelmholtzFixedDomainStability3D
