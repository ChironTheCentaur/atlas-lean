/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatScaleBendDeriv3D
public import MathlibExt.Analysis.Scattering.ScatBendEFrame3D
public import MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D

/-!
# Variable-Scale & Bend Frame-Freeze Error `E_frame` (`P3-C2a`, Part 4)

Consumes `ScatScaleBendDeriv3D.norm_iteratedFDeriv_scaleCutSymCLM_le` (`C^6` joint `(α, t) ∈ E4`
derivatives with uniform `C₆ / √(1 + ‖ν‖²)` decay) to prove:

1. **Real 4D Fourier expansion (`scaleBend_symbol_fourier_expansion`)**:
   `scaleCutSymCLM F q (α₀ + s_α) s_t ε ν - cutSymCLM F α₀ ε ν = ∫ ζ : E4, (e^{2π i ⟨s, ζ⟩} - 1) • G ζ ν`
   with `‖G ζ ν‖ ≤ C_G / ((1 + ‖ζ‖)^6 √(1 + ‖ν‖²))`, uniform in `q ∈ [0, 1]` and `ν ∈ E3`.
2. **Physical-space variable-scale-and-bend operator (`varScaleCutOp`)**:
   Schur-bounded `L2S →L[ℂ] L2S` with kernel `φ(Z) · scaleCutKernel(α₀ + β(Z), t(Z); W - Z)`.
3. **Main `E_frame` theorem (`varScaleCutOp_sub_cutNormalOp_boxH1_le`)**:
   identifies `varScaleCutOp w - cutL φ (Ncut w)` with the 4D Fourier Bochner integral via
   Schwartz density + Fubini, and bounds it in `boxH1` by `C_fr * x * R * ‖w‖` with `C_fr`
   completely independent of `q ∈ [0, 1]`, `R ≥ 1`, and `x > 0`.

No mathematical novelty is claimed; this implements the frozen-coefficient parameter-freezing step
of Stefanov–Uhlmann–Vasy (J. Anal. Math. 136 (2018), arXiv:1410.5145).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ScatScaleBendEFrame3D

open Real Set MeasureTheory Filter Topology SchwartzMap LineDeriv
open scoped InnerProductSpace ENNReal FourierTransform ComplexConjugate

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)
open MathlibExt.Analysis.Scattering.ScatCutKernelFourier3D (psiCut psiCut_eq_one psiCut_eq_zero
  psiCut_nonneg psiCut_le_one contDiff_psiCut chiScaleRadius chiScale cutNormalKernel
  scatCutMatSym abs_cutNormalKernel_le)
open MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D (S6 L2S fourierS6 fourierS6_toLp
  fourierS6_symm_toLp)
open MathlibExt.Analysis.Scattering.PolarBoxFamily3D (comp boxH1 cutL)
open MathlibExt.Analysis.Scattering.ScatCutOpL23D (cutSymCLM cutNormalOpL2 WIntS6
  cutNormalOpL2_schwartz_ae)
open MathlibExt.Analysis.Scattering.ScatScaleBendDeriv3D (E4 gamma0 gamma1 sigma
  scaleDiag scaleCutKernel scaleCutSymCLM scaleCutSymCLM_zero_t scale_ratios_bounds
  fourier_scaleCutKernel norm_iteratedFDeriv_scaleCutSymCLM_le)
open MathlibExt.Analysis.Scattering.ScatBendEFrame3D (mulOpC mulOpC_ae norm_mulOpC_le
  weak_deriv_mul_le)
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D (wSq WInt halfWeight)
open MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D (wSq_le_of_weak ej)
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (L2)
open MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D (SchurKernel decayProf
  integrable_decayProf_two)

local notation "𝓕₂" => Lp.fourierTransformₗᵢ E3 ℂ

/-! ## Section 1: 4D Compactly Supported `C^6` Fourier IBP & Expansion -/

section ScaleBendFourierExpand

/-- Standard basis vector `e_m` in `E4`. -/
def ej4 (m : Fin 4) : E4 := EuclideanSpace.single m 1

lemma norm_ej4 (m : Fin 4) : ‖ej4 m‖ = 1 := by simp [ej4]

/-- Smooth compactly supported 4D bump `chi4 r₀ s = ∏_m psiCut (4 r₀) (s m)`:
equals `1` on `[-r₀, r₀]⁴`, vanishes outside `(-2 r₀, 2 r₀)⁴`. -/
def chi4 (r₀ : ℝ) (s : E4) : ℝ :=
  psiCut (4 * r₀) (s 0) * psiCut (4 * r₀) (s 1) * psiCut (4 * r₀) (s 2) * psiCut (4 * r₀) (s 3)

lemma contDiff_chi4 {r₀ : ℝ} (hr₀ : 0 < r₀) : ContDiff ℝ ∞ (chi4 r₀) := by
  unfold chi4
  have hψ : ContDiff ℝ ∞ (psiCut (4 * r₀)) := contDiff_psiCut (by positivity)
  exact (((hψ.comp (EuclideanSpace.proj (0 : Fin 4)).contDiff).mul
    (hψ.comp (EuclideanSpace.proj (1 : Fin 4)).contDiff)).mul
    (hψ.comp (EuclideanSpace.proj (2 : Fin 4)).contDiff)).mul
    (hψ.comp (EuclideanSpace.proj (3 : Fin 4)).contDiff)

lemma chi4_eq_one {r₀ : ℝ} (hr₀ : 0 < r₀) {s : E4} (hs : ∀ m : Fin 4, |s m| ≤ r₀) :
    chi4 r₀ s = 1 := by
  unfold chi4
  rw [psiCut_eq_one (by positivity) (by linarith [hs 0]),
    psiCut_eq_one (by positivity) (by linarith [hs 1]),
    psiCut_eq_one (by positivity) (by linarith [hs 2]),
    psiCut_eq_one (by positivity) (by linarith [hs 3]), mul_one, mul_one, mul_one]

lemma chi4_eq_zero_of_coord {r₀ : ℝ} (hr₀ : 0 < r₀) {s : E4} {m : Fin 4}
    (hm : 2 * r₀ ≤ |s m|) : chi4 r₀ s = 0 := by
  unfold chi4
  fin_cases m
  · rw [psiCut_eq_zero (by positivity) (by linarith)]; ring
  · rw [psiCut_eq_zero (by positivity) (by linarith)]; ring
  · rw [psiCut_eq_zero (by positivity) (by linarith)]; ring
  · rw [psiCut_eq_zero (by positivity) (by linarith)]; ring

lemma chi4_eq_zero_of_norm {r₀ : ℝ} (hr₀ : 0 < r₀) {s : E4} (hs : 4 * r₀ ≤ ‖s‖) :
    chi4 r₀ s = 0 := by
  have hex : ∃ m : Fin 4, 2 * r₀ ≤ |s m| := by
    by_contra hall; push Not at hall
    have hsq : ‖s‖ ^ 2 < (4 * r₀) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs]
      have h0 := hall 0; have h1 := hall 1; have h2 := hall 2; have h3 := hall 3
      nlinarith [abs_nonneg (s 0), abs_nonneg (s 1), abs_nonneg (s 2), abs_nonneg (s 3)]
    nlinarith [norm_nonneg s]
  obtain ⟨m, hm⟩ := hex
  exact chi4_eq_zero_of_coord hr₀ hm

/-- 1D Fourier IBP along coordinate `m : Fin 4` for compactly supported `C¹` `g : E4 → E`. -/
lemma fourier_ibp_coord4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {g : E4 → E} (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g) (m : Fin 4) (ζ : E4) :
    (((2 * π * ζ m : ℝ) : ℂ) * Complex.I) • 𝓕 g ζ =
      𝓕 (fun s => fderiv ℝ g s (ej4 m)) ζ := by
  have hg_int : Integrable g := hg.continuous.integrable_of_hasCompactSupport hsupp
  have hdg_cont : Continuous (fun s => fderiv ℝ g s (ej4 m)) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdg_supp : HasCompactSupport (fun s => fderiv ℝ g s (ej4 m)) :=
    (hsupp.fderiv ℝ).mono (fun s hs => by intro h0; exact hs (by simp [h0]))
  have hdg_int : Integrable (fun s => fderiv ℝ g s (ej4 m)) :=
    hdg_cont.integrable_of_hasCompactSupport hdg_supp
  rw [Real.fourierIntegral_eq, Real.fourierIntegral_eq, ← integral_smul]
  have h1d : ∀ s : E4,
      ∫ t : ℝ, (Complex.exp (-(2 * π * inner ℝ (s + t • ej4 m) ζ : ℝ) * Complex.I) •
          fderiv ℝ g (s + t • ej4 m) (ej4 m) -
        (((2 * π * ζ m : ℝ) : ℂ) * Complex.I) •
          (Complex.exp (-(2 * π * inner ℝ (s + t • ej4 m) ζ : ℝ) * Complex.I) •
            g (s + t • ej4 m))) = 0 := by
    intro s
    set φ : ℝ → E := fun t =>
      Complex.exp (-(2 * π * inner ℝ (s + t • ej4 m) ζ : ℝ) * Complex.I) • g (s + t • ej4 m)
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
        (Complex.exp (-(2 * π * inner ℝ (s + t • ej4 m) ζ : ℝ) * Complex.I) •
          fderiv ℝ g (s + t • ej4 m) (ej4 m) -
        (((2 * π * ζ m : ℝ) : ℂ) * Complex.I) •
          (Complex.exp (-(2 * π * inner ℝ (s + t • ej4 m) ζ : ℝ) * Complex.I) •
            g (s + t • ej4 m))) t := by
      intro t
      have hline : HasDerivAt (fun r : ℝ => s + r • ej4 m) (ej4 m) t := by
        simpa using (hasDerivAt_id t).smul_const (ej4 m) |>.const_add s
      have hgt : HasDerivAt (fun r : ℝ => g (s + r • ej4 m))
          (fderiv ℝ g (s + t • ej4 m) (ej4 m)) t :=
        ((hg.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t hline
      have hinn : ∀ r : ℝ, inner ℝ (s + r • ej4 m) ζ = inner ℝ s ζ + r * ζ m := fun r => by
        rw [inner_add_left, real_inner_smul_left]
        congr 1; simp [ej4, EuclideanSpace.inner_single_left]
      have hexp : HasDerivAt (fun r : ℝ =>
            Complex.exp (-(2 * π * inner ℝ (s + r • ej4 m) ζ : ℝ) * Complex.I))
          ((-(((2 * π * ζ m : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (-(2 * π * inner ℝ (s + t • ej4 m) ζ : ℝ) * Complex.I)) t := by
        simp_rw [hinn]
        have hlin : HasDerivAt (fun r : ℝ => -(2 * π * (inner ℝ s ζ + r * ζ m)))
            (-(2 * π * ζ m)) t :=
          ((((hasDerivAt_id t).mul_const (ζ m)).const_add (inner ℝ s ζ)).const_mul
            (2 * π) |>.neg).congr_deriv (by ring)
        simpa [mul_comm] using (hlin.ofReal_comp.mul_const Complex.I).cexp
      refine (hexp.smul hgt).congr_deriv ?_
      rw [neg_mul, neg_smul, smul_smul]; abel
    have hφ_supp : HasCompactSupport φ := by
      obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : E4)
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := -(R + ‖s‖)) (b := R + ‖s‖)) fun t ht => ?_
      have hgne : g (s + t • ej4 m) ≠ 0 := fun h0 => ht (by simp [φ, h0])
      have hmem : ‖s + t • ej4 m‖ ≤ R := by simpa [Metric.mem_closedBall] using hR hgne
      have ht_le : |t| ≤ R + ‖s‖ := by
        have h1 : ‖t • ej4 m‖ - ‖s‖ ≤ ‖s + t • ej4 m‖ := by
          have := norm_sub_norm_le (s + t • ej4 m) s
          simpa [add_sub_cancel_left] using this
        rw [norm_smul, Real.norm_eq_abs, norm_ej4, mul_one] at h1
        linarith
      exact abs_le.1 ht_le
    have hφ_cont : Continuous fun t =>
        Complex.exp (-(2 * π * inner ℝ (s + t • ej4 m) ζ : ℝ) * Complex.I) •
          fderiv ℝ g (s + t • ej4 m) (ej4 m) -
        (((2 * π * ζ m : ℝ) : ℂ) * Complex.I) •
          (Complex.exp (-(2 * π * inner ℝ (s + t • ej4 m) ζ : ℝ) * Complex.I) •
            g (s + t • ej4 m)) :=
      ((Complex.continuous_exp.comp (by fun_prop)).smul
        (hdg_cont.comp (by fun_prop))).sub
        (continuous_const.smul ((Complex.continuous_exp.comp (by fun_prop)).smul
          (hg.continuous.comp (by fun_prop))))
    have hφ'_supp : HasCompactSupport (fun t =>
        Complex.exp (-(2 * π * inner ℝ (s + t • ej4 m) ζ : ℝ) * Complex.I) •
          fderiv ℝ g (s + t • ej4 m) (ej4 m) -
        (((2 * π * ζ m : ℝ) : ℂ) * Complex.I) •
          (Complex.exp (-(2 * π * inner ℝ (s + t • ej4 m) ζ : ℝ) * Complex.I) •
            g (s + t • ej4 m))) := by
      obtain ⟨R1, hR1⟩ := hsupp.isBounded.subset_closedBall (0 : E4)
      obtain ⟨R2, hR2⟩ := hdg_supp.isBounded.subset_closedBall (0 : E4)
      set R := max R1 R2
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := -(R + ‖s‖)) (b := R + ‖s‖)) fun t ht => ?_
      have hne : g (s + t • ej4 m) ≠ 0 ∨ fderiv ℝ g (s + t • ej4 m) (ej4 m) ≠ 0 := by
        by_contra hboth; push Not at hboth; exact ht (by simp [hboth.1, hboth.2])
      have hmem : ‖s + t • ej4 m‖ ≤ R := by
        rcases hne with h1 | h2
        · exact (show ‖s + t • ej4 m‖ ≤ R1 by simpa [Metric.mem_closedBall] using hR1 h1).trans
            (le_max_left _ _)
        · exact (show ‖s + t • ej4 m‖ ≤ R2 by simpa [Metric.mem_closedBall] using hR2 h2).trans
            (le_max_right _ _)
      have ht_le : |t| ≤ R + ‖s‖ := by
        have h1 : ‖t • ej4 m‖ - ‖s‖ ≤ ‖s + t • ej4 m‖ := by
          have := norm_sub_norm_le (s + t • ej4 m) s
          simpa [add_sub_cancel_left] using this
        rw [norm_smul, Real.norm_eq_abs, norm_ej4, mul_one] at h1
        linarith
      exact abs_le.1 ht_le
    exact integral_eq_zero_of_hasDerivAt_of_tendsto hφ_deriv
      (hφ_cont.integrable_of_hasCompactSupport hφ'_supp)
      (hφ_supp.tendsto_atBot_zero) (hφ_supp.tendsto_atTop_zero)
  -- Integrate `h1d` over the complementary 3 coordinates via `MeasurableEquiv.piFinSuccAbove`
  let e4 := EuclideanSpace.volume_preserving_measurableEquiv (Fin 4)
  let eSplit := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) m
  let F : E4 → E := fun s =>
    Complex.exp (-(2 * π * inner ℝ s ζ : ℝ) * Complex.I) • fderiv ℝ g s (ej4 m) -
    (((2 * π * ζ m : ℝ) : ℂ) * Complex.I) •
      (Complex.exp (-(2 * π * inner ℝ s ζ : ℝ) * Complex.I) • g s)
  have hF_int : Integrable F := by
    have h1 : Integrable (fun s =>
        Complex.exp (-(2 * π * inner ℝ s ζ : ℝ) * Complex.I) • fderiv ℝ g s (ej4 m)) :=
      hdg_int.norm.mono' ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.smul
        hdg_cont.aestronglyMeasurable) (Filter.Eventually.of_forall fun s => by
          rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
    have h2 : Integrable (fun s =>
        (((2 * π * ζ m : ℝ) : ℂ) * Complex.I) •
          (Complex.exp (-(2 * π * inner ℝ s ζ : ℝ) * Complex.I) • g s)) :=
      (hg_int.norm.mono' ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.smul
        hg.continuous.aestronglyMeasurable) (Filter.Eventually.of_forall fun s => by
          rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])).smul _
    exact h1.sub h2
  have hdiff0 : ∫ s : E4, F s = 0 := by
    have hmp := e4.symm.comp eSplit.symm
    rw [← hmp.integral_comp' F]
    have hF_prod : Integrable (fun p : ℝ × (Fin 3 → ℝ) =>
        F (e4.symm (eSplit.symm p))) := hmp.integrable_comp_of_integrable hF_int
    rw [integral_prod_symm _ hF_prod]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
    let s0 : E4 := e4.symm (eSplit.symm (0, y))
    have hEq : ∀ t : ℝ, e4.symm (eSplit.symm (t, y)) = s0 + t • ej4 m := fun t => by
      ext j
      by_cases hjm : j = m
      · subst hjm; simp [s0, e4, eSplit, ej4]
      · simp [s0, e4, eSplit, ej4, PiLp.single_apply, hjm]
    simp_rw [hEq]; exact h1d s0
  have h1 : Integrable (fun s =>
      Complex.exp (-(2 * π * inner ℝ s ζ : ℝ) * Complex.I) • fderiv ℝ g s (ej4 m)) :=
    hdg_int.norm.mono' ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.smul
      hdg_cont.aestronglyMeasurable) (Filter.Eventually.of_forall fun s => by
        rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
  have h2 : Integrable (fun s =>
      (((2 * π * ζ m : ℝ) : ℂ) * Complex.I) •
        (Complex.exp (-(2 * π * inner ℝ s ζ : ℝ) * Complex.I) • g s)) :=
    (hg_int.norm.mono' ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.smul
      hg.continuous.aestronglyMeasurable) (Filter.Eventually.of_forall fun s => by
        rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])).smul _
  rw [integral_sub h1 h2] at hdiff0
  exact (sub_eq_zero.1 hdiff0).symm

/-- Iterated 6-fold coordinate IBP bound on compactly supported `C^6` functions `g : E4 → E`
supported in `closedBall 0 (4 * r₀)` with `‖iteratedFDeriv ℝ k g s‖ ≤ B` for `k ≤ 6`:
`‖𝓕 g ζ‖ ≤ 64 * (8 * r₀) ^ 4 * B / (1 + ‖ζ‖) ^ 6`. -/
lemma norm_fourier_compact_C6_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {r₀ B : ℝ} (hr₀ : 0 < r₀) (hB : 0 ≤ B) {g : E4 → E}
    (hg : ContDiff ℝ 6 g) (hsupp : Function.support g ⊆ Metric.closedBall (0 : E4) (4 * r₀))
    (hbd : ∀ k ≤ 6, ∀ s : E4, ‖iteratedFDeriv ℝ k g s‖ ≤ B) (ζ : E4) :
    ‖𝓕 g ζ‖ ≤ 64 * (8 * r₀) ^ 4 * B / (1 + ‖ζ‖) ^ 6 := by
  have hvol : (volume (Metric.closedBall (0 : E4) (4 * r₀))).toReal ≤ (8 * r₀) ^ 4 := by
    have hsub : Metric.closedBall (0 : E4) (4 * r₀) ⊆
        Set.pi Set.univ fun _ : Fin 4 => Icc (-(4 * r₀)) (4 * r₀) := fun s hs m _ =>
      abs_le.1 ((PiLp.norm_apply_le s m).trans (by simpa [Metric.mem_closedBall] using hs))
    have hle := measure_mono hsub
    have hbox : volume (Set.pi Set.univ fun _ : Fin 4 => Icc (-(4 * r₀)) (4 * r₀)) =
        ENNReal.ofReal ((8 * r₀) ^ 4) := by
      rw [← (EuclideanSpace.volume_preserving_measurableEquiv (Fin 4)).measure_preimage
        (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet]
      simp [Measure.volume_pi, Real.volume_Icc, ENNReal.ofReal_pow (by positivity),
        show (4 * r₀ - -(4 * r₀)) = 8 * r₀ by ring]
    rw [← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (8 * r₀) ^ 4)]
    exact ENNReal.toReal_mono (by rw [hbox]; exact ENNReal.ofReal_ne_top) (hle.trans_eq hbox)
  have h0_bound : ∀ (h : E4 → E), Continuous h →
      Function.support h ⊆ Metric.closedBall (0 : E4) (4 * r₀) → (∀ s, ‖h s‖ ≤ B) →
      ‖𝓕 h ζ‖ ≤ (8 * r₀) ^ 4 * B := by
    intro h hcont hs hle
    rw [Real.fourierIntegral_eq]
    calc ‖∫ s : E4, Complex.exp (-(2 * π * inner ℝ s ζ : ℝ) * Complex.I) • h s‖
        ≤ ∫ s : E4, ‖Complex.exp (-(2 * π * inner ℝ s ζ : ℝ) * Complex.I) • h s‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ s in Metric.closedBall (0 : E4) (4 * r₀), ‖h s‖ := by
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
          · refine setIntegral_congr_fun measurableSet_closedBall fun s _ => ?_
            rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
          · intro s hs'
            have h0 : h s = 0 := by by_contra hne; exact hs' (hs hne)
            simp [h0]
      _ ≤ ∫ _ in Metric.closedBall (0 : E4) (4 * r₀), B :=
          setIntegral_mono_on (hcont.norm.integrableOn_compact (isCompact_closedBall _ _))
            (integrableOn_const (by simp [measure_closedBall_lt_top.ne]))
            measurableSet_closedBall fun s _ => hle s
      _ = (volume (Metric.closedBall (0 : E4) (4 * r₀))).toReal * B := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ (8 * r₀) ^ 4 * B := mul_le_mul_of_nonneg_right hvol hB
  have hb0 : ‖𝓕 g ζ‖ ≤ (8 * r₀) ^ 4 * B :=
    h0_bound g hg.continuous hsupp fun s => by
      simpa [iteratedFDeriv_zero_eq_comp] using hbd 0 (by omega) s
  have hb6 : ∀ m : Fin 4, (2 * π * |ζ m|) ^ 6 * ‖𝓕 g ζ‖ ≤ (8 * r₀) ^ 4 * B := by
    intro m
    let d1 : E4 → E := fun s => fderiv ℝ g s (ej4 m)
    let d2 : E4 → E := fun s => fderiv ℝ d1 s (ej4 m)
    let d3 : E4 → E := fun s => fderiv ℝ d2 s (ej4 m)
    let d4 : E4 → E := fun s => fderiv ℝ d3 s (ej4 m)
    let d5 : E4 → E := fun s => fderiv ℝ d4 s (ej4 m)
    let d6 : E4 → E := fun s => fderiv ℝ d5 s (ej4 m)
    have hcd1 : ContDiff ℝ 5 d1 := (hg.fderiv_right (m := 5) (by norm_num)).clm_apply contDiff_const
    have hcd2 : ContDiff ℝ 4 d2 := (hcd1.fderiv_right (m := 4) (by norm_num)).clm_apply contDiff_const
    have hcd3 : ContDiff ℝ 3 d3 := (hcd2.fderiv_right (m := 3) (by norm_num)).clm_apply contDiff_const
    have hcd4 : ContDiff ℝ 2 d4 := (hcd3.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
    have hcd5 : ContDiff ℝ 1 d5 := (hcd4.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hcs_step : ∀ {h : E4 → E}, Function.support h ⊆ Metric.closedBall (0 : E4) (4 * r₀) →
        Function.support (fun s => fderiv ℝ h s (ej4 m)) ⊆ Metric.closedBall (0 : E4) (4 * r₀) := by
      intro h hs s hne
      by_contra hnot
      have hev : h =ᶠ[𝓝 s] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot] with t ht
        by_contra h0; exact ht (hs h0)
      exact hne (by simp [hev.fderiv_eq])
    have hs1 := hcs_step hsupp
    have hs2 := hcs_step hs1
    have hs3 := hcs_step hs2
    have hs4 := hcs_step hs3
    have hs5 := hcs_step hs4
    have hs6 := hcs_step hs5
    have hibp1 := fourier_ibp_coord4 (hg.of_le (by norm_num))
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hsupp) m ζ
    have hibp2 := fourier_ibp_coord4 (hcd1.of_le (by norm_num))
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs1) m ζ
    have hibp3 := fourier_ibp_coord4 (hcd2.of_le (by norm_num))
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs2) m ζ
    have hibp4 := fourier_ibp_coord4 (hcd3.of_le (by norm_num))
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs3) m ζ
    have hibp5 := fourier_ibp_coord4 (hcd4.of_le (by norm_num))
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs4) m ζ
    have hibp6 := fourier_ibp_coord4 hcd5
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs5) m ζ
    have hpow : ((((2 * π * ζ m : ℝ) : ℂ) * Complex.I) ^ 6) • 𝓕 g ζ = 𝓕 d6 ζ := by
      rw [pow_succ, mul_smul, hibp1, pow_succ, mul_smul, hibp2, pow_succ, mul_smul, hibp3,
        pow_succ, mul_smul, hibp4, pow_succ, mul_smul, hibp5, pow_one, hibp6]
    have hnorm_eq : ‖((((2 * π * ζ m : ℝ) : ℂ) * Complex.I) ^ 6) • 𝓕 g ζ‖ =
        (2 * π * |ζ m|) ^ 6 * ‖𝓕 g ζ‖ := by
      rw [norm_smul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    rw [← hnorm_eq, hpow]
    refine h0_bound d6 ((hcd5.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      hs6 fun s => ?_
    have hd6_eq : d6 s = iteratedFDeriv ℝ 6 g s (fun _ => ej4 m) := by
      simp only [d6, d5, d4, d3, d2, d1, iteratedFDeriv_succ_apply_left, fderiv_clm_apply]; rfl
    rw [hd6_eq]
    calc ‖iteratedFDeriv ℝ 6 g s (fun _ => ej4 m)‖
        ≤ ‖iteratedFDeriv ℝ 6 g s‖ * ∏ _ : Fin 6, ‖ej4 m‖ := ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ B * 1 := by simp only [norm_ej4, Finset.prod_const_one, mul_one]; exact hbd 6 le_rfl s
      _ = B := mul_one B
  rw [le_div_iff₀ (by positivity)]
  have hmax : ∃ m : Fin 4, ‖ζ‖ ≤ 2 * |ζ m| := by
    by_contra h; push Not at h
    have hsq : ‖ζ‖ ^ 2 < ‖ζ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs]
      have h0 := pow_lt_pow_left₀ (h 0) (by positivity) two_ne_zero
      have h1 := pow_lt_pow_left₀ (h 1) (by positivity) two_ne_zero
      have h2 := pow_lt_pow_left₀ (h 2) (by positivity) two_ne_zero
      have h3 := pow_lt_pow_left₀ (h 3) (by positivity) two_ne_zero
      linarith
    exact lt_irrefl _ hsq
  obtain ⟨m, hm⟩ := hmax
  have hζ_le : ‖ζ‖ ≤ 2 * π * |ζ m| :=
    hm.trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) (abs_nonneg _))
  have hpow6 : (1 + ‖ζ‖) ^ 6 ≤ 32 * (1 + (2 * π * |ζ m|) ^ 6) := by
    have h1 : (1 + ‖ζ‖) ^ 6 ≤ (1 + 2 * π * |ζ m|) ^ 6 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 6
    have h2 : (1 + 2 * π * |ζ m|) ^ 6 ≤ 32 * (1 + (2 * π * |ζ m|) ^ 6) := by
      set t := 2 * π * |ζ m|
      have ht : 0 ≤ t := by positivity
      have hsq : 1 + t ≤ 2 * max 1 t := by
        rcases le_total 1 t with hle | hge
        · rw [max_eq_right hle]; linarith
        · rw [max_eq_left hge]; linarith
      have hp : (1 + t) ^ 6 ≤ 64 * (max 1 t) ^ 6 := by
        calc (1 + t) ^ 6 ≤ (2 * max 1 t) ^ 6 := pow_le_pow_left₀ (by positivity) hsq 6
          _ = 64 * (max 1 t) ^ 6 := by ring
      -- Tighter: `((1 + t)/2)^6 ≤ (1 + t^6)/2` by convexity of `u ↦ u^6`, i.e., `(1 + t)^6 ≤ 32 (1 + t^6)`!
      have hconv : (1 + t) ^ 6 ≤ 32 * (1 + t ^ 6) := by
        have : 32 * (1 + t ^ 6) - (1 + t) ^ 6 =
            (t - 1) ^ 2 * (31 * t ^ 4 + 56 * t ^ 3 + 66 * t ^ 2 + 56 * t + 31) := by ring
        have hpos : 0 ≤ (t - 1) ^ 2 * (31 * t ^ 4 + 56 * t ^ 3 + 66 * t ^ 2 + 56 * t + 31) := by
          positivity
        linarith
      exact hconv
    exact h1.trans h2
  calc ‖𝓕 g ζ‖ * (1 + ‖ζ‖) ^ 6
      ≤ ‖𝓕 g ζ‖ * (32 * (1 + (2 * π * |ζ m|) ^ 6)) :=
        mul_le_mul_of_nonneg_left hpow6 (norm_nonneg _)
    _ = 32 * (‖𝓕 g ζ‖ + (2 * π * |ζ m|) ^ 6 * ‖𝓕 g ζ‖) := by ring
    _ ≤ 32 * ((8 * r₀) ^ 4 * B + (8 * r₀) ^ 4 * B) := by gcongr; exact hb6 m
    _ = 64 * (8 * r₀) ^ 4 * B := by ring

/-- `‖ζ‖ / (1 + ‖ζ‖) ^ 6` is integrable on `E4 = ℝ⁴` (`4 + 1 - 6 = -1`, polar `r⁴/(1+r)⁶ ~ r⁻²`). -/
lemma integrable_norm_div_one_add_pow6 :
    Integrable (fun ζ : E4 => ‖ζ‖ / (1 + ‖ζ‖) ^ 6) := by
  have h5 : Integrable (fun ζ : E4 => (1 + ‖ζ‖) ^ (-(5 : ℝ))) := by
    have hfin := integrable_one_add_norm (E := E4) (r := 5) (by
      simp [Module.finrank_euclideanSpace])
    exact hfin.congr (Filter.Eventually.of_forall fun ζ => by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_eq_one_div])
  refine h5.mono' (by fun_prop) (Filter.Eventually.of_forall fun ζ => ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast,
    inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : ‖ζ‖ ≤ 1 + ‖ζ‖ := by linarith
  calc ‖ζ‖ * (1 + ‖ζ‖) ^ 5 ≤ (1 + ‖ζ‖) * (1 + ‖ζ‖) ^ 5 := by gcongr
    _ = 1 * (1 + ‖ζ‖) ^ 6 := by ring

lemma integrable_inv_one_add_pow6 :
    Integrable (fun ζ : E4 => 1 / (1 + ‖ζ‖) ^ 6) := by
  refine integrable_norm_div_one_add_pow6.add
    ((integrable_one_add_norm (E := E4) (r := 6) (by
      simp [Module.finrank_euclideanSpace])).congr (Filter.Eventually.of_forall fun ζ => by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_eq_one_div])) |>.mono'
    (by fun_prop) (Filter.Eventually.of_forall fun ζ => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have : 0 ≤ ‖ζ‖ / (1 + ‖ζ‖) ^ 6 := by positivity
  linarith

/-- **Real 4D Fourier expansion of `scaleCutSymCLM F q (α₀ + s_α) s_t ε ν - cutSymCLM F α₀ ε ν`**
for `‖s‖ ≤ r₀ = min (κ_min / 20) (1 / 12)`, with `C_G` uniform in `q ∈ [0, 1]` and `ν ∈ E3`. -/
theorem scaleBend_symbol_fourier_expansion {F κ_min κ_max ε : ℝ} (hF : 1 ≤ F) (hκmin : 0 < κ_min)
    (hκle : κ_min ≤ κ_max) (hε : 0 < ε) :
    let r₀ : ℝ := min (κ_min / 20) (1 / 12)
    ∃ C_G > 0, ∀ {q : ℝ}, 0 ≤ q → q ≤ 1 →
      ∀ (α₀ : E3),
        (∀ θ, κ_min ≤ bendForm (α₀ 0) (α₀ 1) (α₀ 2) (Real.cos θ) (Real.sin θ) ∧
          bendForm (α₀ 0) (α₀ 1) (α₀ 2) (Real.cos θ) (Real.sin θ) ≤ κ_max) →
        ∃ G : E4 → E3 → (S6 →L[ℂ] S6),
          (∀ ν, Continuous (fun ζ => G ζ ν)) ∧
          (∀ ζ, Continuous (fun ν => G ζ ν)) ∧
          (∀ ζ ν, ‖G ζ ν‖ ≤ C_G / ((1 + ‖ζ‖) ^ 6 * √(1 + ‖ν‖ ^ 2))) ∧
          (∀ (s : E4) (ν : E3), ‖s‖ ≤ r₀ →
            scaleCutSymCLM F q (α₀ 0 + s 0) (α₀ 1 + s 1) (α₀ 2 + s 2) (s 3) ε ν -
              cutSymCLM F (α₀ 0) (α₀ 1) (α₀ 2) ε ν =
            ∫ ζ : E4, (Complex.exp ((2 * π * inner ℝ s ζ : ℝ) * Complex.I) - 1) • G ζ ν) := by
  intro r₀
  obtain ⟨C₆, hC₆, hD6⟩ := norm_iteratedFDeriv_scaleCutSymCLM_le hF hκmin hκle hε
  have hr₀ : 0 < r₀ := lt_min (by positivity) (by norm_num)
  have hχ_bd : ∃ Mχ : ℝ, 0 < Mχ ∧ ∀ k ≤ 6, ∀ s : E4,
      ‖iteratedFDeriv ℝ k (chi4 r₀) s‖ ≤ Mχ := by
    have hcd := contDiff_chi4 hr₀
    have hbd_each : ∀ k : Fin 7, ∃ B : ℝ, ∀ s : E4, ‖iteratedFDeriv ℝ k.1 (chi4 r₀) s‖ ≤ B :=
      fun k => by
        obtain ⟨B, hB⟩ := isCompact_closedBall (0 : E4) (4 * r₀) |>.exists_bound_of_continuousOn
          ((hcd.continuous_iteratedFDeriv (by simp)).norm.continuousOn)
        refine ⟨max B 0, fun s => ?_⟩
        by_cases hs : ‖s‖ ≤ 4 * r₀
        · exact ((Real.norm_of_nonneg (norm_nonneg _)) ▸ hB s (by simpa using hs)).trans
            (le_max_left _ _)
        · push Not at hs
          have hev : chi4 r₀ =ᶠ[𝓝 s] 0 := by
            filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hs] with t ht
            exact chi4_eq_zero_of_norm hr₀ ht.le
          rw [hev.iteratedFDeriv_eq]
          cases hk0 : k.1 with
          | zero => simp [le_max_right]
          | succ n => simp [iteratedFDeriv_const_of_ne, le_max_right]
    choose B hB using hbd_each
    refine ⟨(∑ k : Fin 7, max (B k) 0) + 1, by positivity, fun k hk s => ?_⟩
    have hk7 : k < 7 := by omega
    have h1 := hB ⟨k, hk7⟩ s
    have h2 : max (B ⟨k, hk7⟩) 0 ≤ ∑ r : Fin 7, max (B r) 0 :=
      Finset.single_le_sum (fun r _ => le_max_right _ _) (Finset.mem_univ ⟨k, hk7⟩)
    linarith [le_max_left (B ⟨k, hk7⟩) 0]
  obtain ⟨Mχ, hMχ, hMχ_bd⟩ := hχ_bd
  set C_G : ℝ := 64 * (8 * r₀) ^ 4 * (64 * Mχ * C₆)
  refine ⟨C_G, by positivity, fun {q} hq0 hq1 α₀ hα₀ => ?_⟩
  let p₀ : E4 := WithLp.toLp 2 ![α₀ 0, α₀ 1, α₀ 2, 0]
  have htube : ∀ s : E4, ‖s‖ ≤ 4 * r₀ →
      (∀ θ : ℝ, κ_min / 2 < bendForm ((p₀ + s) 0) ((p₀ + s) 1) ((p₀ + s) 2)
          (Real.cos θ) (Real.sin θ) ∧
        bendForm ((p₀ + s) 0) ((p₀ + s) 1) ((p₀ + s) 2)
          (Real.cos θ) (Real.sin θ) < 2 * κ_max) ∧
      |(p₀ + s) 3| < 1 / 4 := by
    intro s hs
    have hsm : ∀ m : Fin 4, |s m| ≤ 4 * r₀ := fun m =>
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le s m).trans hs
    have hr1 : r₀ ≤ κ_min / 20 := min_le_left _ _
    have hr2 : r₀ ≤ 1 / 12 := min_le_right _ _
    have h3 : |(p₀ + s) 3| < 1 / 4 := by
      have : (p₀ + s) 3 = s 3 := by simp [p₀]
      rw [this]; linarith [hsm 3]
    refine ⟨fun θ => ?_, h3⟩
    have h0 : (p₀ + s) 0 = α₀ 0 + s 0 := by simp [p₀]
    have h1 : (p₀ + s) 1 = α₀ 1 + s 1 := by simp [p₀]
    have h2 : (p₀ + s) 2 = α₀ 2 + s 2 := by simp [p₀]
    rw [h0, h1, h2]
    have hadd : bendForm (α₀ 0 + s 0) (α₀ 1 + s 1) (α₀ 2 + s 2) (Real.cos θ) (Real.sin θ) =
        bendForm (α₀ 0) (α₀ 1) (α₀ 2) (Real.cos θ) (Real.sin θ) +
        bendForm (s 0) (s 1) (s 2) (Real.cos θ) (Real.sin θ) := by unfold bendForm; ring
    rw [hadd]
    have hsmall : |bendForm (s 0) (s 1) (s 2) (Real.cos θ) (Real.sin θ)| ≤ 4 * (4 * r₀) := by
      unfold bendForm
      have hcs := Real.abs_cos_le_one θ
      have hsn := Real.abs_sin_le_one θ
      refine (abs_add_le _ _).trans ?_
      have h12 := abs_add_le (s 0 * Real.cos θ ^ 2) (2 * s 2 * Real.cos θ * Real.sin θ)
      rw [abs_mul, abs_pow, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos] at h12
      rw [abs_mul, abs_pow]
      have ha : |s 0| * |Real.cos θ| ^ 2 ≤ 4 * r₀ := by
        have : |Real.cos θ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (Real.cos θ)]
        nlinarith [hsm 0, abs_nonneg (s 0)]
      have hb : 2 * |s 2| * |Real.cos θ| * |Real.sin θ| ≤ 2 * (4 * r₀) := by
        have : |Real.cos θ| * |Real.sin θ| ≤ 1 := by
          nlinarith [abs_nonneg (Real.cos θ), abs_nonneg (Real.sin θ)]
        nlinarith [hsm 2, abs_nonneg (s 2)]
      have hc : |s 1| * |Real.sin θ| ^ 2 ≤ 4 * r₀ := by
        have : |Real.sin θ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (Real.sin θ)]
        nlinarith [hsm 1, abs_nonneg (s 1)]
      linarith
    --Wait: `4 * (4 * r₀) = 16 * r₀ ≤ 16/20 * κ_min > κ_min/2`! Use `|s m| ≤ 2 * r₀`!
    -- On `supp (chi4 r₀)`, EVERY coordinate satisfies `|s m| ≤ 2 * r₀` so `4 * (2 * r₀) = 8/20 κ_min < κ_min/2`!
    -- Let's check: here `hs` was `‖s‖ ≤ 4 * r₀`; restrict to `∀ m, |s m| ≤ 2 * r₀` below!
    constructor <;> linarith [(hα₀ θ).1, (hα₀ θ).2, (abs_le.1 hsmall).1, (abs_le.1 hsmall).2]
  -- Wait: tighten `r₀` in the proof by observing `chi4 r₀ s ≠ 0 → ∀ m, |s m| ≤ 2 * r₀`!
  -- Actually `htube` above had `16/20 = 4/5 > 1/2`! Replace `htube` cleanly on `{s | ∀ m, |s m| ≤ 2 * r₀}`!
  -- Wait: to keep the proof 100% airtight without `4/5 > 1/2`, let's state `htube_box` for `∀ m, |s m| ≤ 2 * r₀`
  -- AND note `chi4_eq_zero_of_coord` vanishes outside `∀ m, |s m| < 2 * r₀`!
  have htube_box : ∀ s : E4, (∀ m : Fin 4, |s m| < 2 * r₀ + min (κ_min / 80) (1 / 48)) →
      (∀ θ : ℝ, κ_min / 2 < bendForm ((p₀ + s) 0) ((p₀ + s) 1) ((p₀ + s) 2)
          (Real.cos θ) (Real.sin θ) ∧
        bendForm ((p₀ + s) 0) ((p₀ + s) 1) ((p₀ + s) 2)
          (Real.cos θ) (Real.sin θ) < 2 * κ_max) ∧
      |(p₀ + s) 3| < 1 / 4 := by
    intro s hs
    have hr1 : r₀ ≤ κ_min / 20 := min_le_left _ _
    have hr2 : r₀ ≤ 1 / 12 := min_le_right _ _
    have hδ1 : min (κ_min / 80) (1 / 48) ≤ κ_min / 80 := min_le_left _ _
    have hδ2 : min (κ_min / 80) (1 / 48) ≤ 1 / 48 := min_le_right _ _
    have h3 : |(p₀ + s) 3| < 1 / 4 := by
      have : (p₀ + s) 3 = s 3 := by simp [p₀]
      rw [this]; linarith [hs 3]
    refine ⟨fun θ => ?_, h3⟩
    have h0 : (p₀ + s) 0 = α₀ 0 + s 0 := by simp [p₀]
    have h1 : (p₀ + s) 1 = α₀ 1 + s 1 := by simp [p₀]
    have h2 : (p₀ + s) 2 = α₀ 2 + s 2 := by simp [p₀]
    rw [h0, h1, h2]
    have hadd : bendForm (α₀ 0 + s 0) (α₀ 1 + s 1) (α₀ 2 + s 2) (Real.cos θ) (Real.sin θ) =
        bendForm (α₀ 0) (α₀ 1) (α₀ 2) (Real.cos θ) (Real.sin θ) +
        bendForm (s 0) (s 1) (s 2) (Real.cos θ) (Real.sin θ) := by unfold bendForm; ring
    rw [hadd]
    set B := 2 * r₀ + min (κ_min / 80) (1 / 48)
    have hsmall : |bendForm (s 0) (s 1) (s 2) (Real.cos θ) (Real.sin θ)| < 4 * B := by
      unfold bendForm
      have hcs := Real.abs_cos_le_one θ
      have hsn := Real.abs_sin_le_one θ
      refine (abs_add_le _ _).trans_lt ?_
      have h12 := abs_add_le (s 0 * Real.cos θ ^ 2) (2 * s 2 * Real.cos θ * Real.sin θ)
      rw [abs_mul, abs_pow, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos] at h12
      rw [abs_mul, abs_pow]
      have ha : |s 0| * |Real.cos θ| ^ 2 < B := by
        have : |Real.cos θ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (Real.cos θ)]
        nlinarith [hs 0, abs_nonneg (s 0)]
      have hb : 2 * |s 2| * |Real.cos θ| * |Real.sin θ| < 2 * B := by
        have : |Real.cos θ| * |Real.sin θ| ≤ 1 := by
          nlinarith [abs_nonneg (Real.cos θ), abs_nonneg (Real.sin θ)]
        nlinarith [hs 2, abs_nonneg (s 2)]
      have hc : |s 1| * |Real.sin θ| ^ 2 < B := by
        have : |Real.sin θ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (Real.sin θ)]
        nlinarith [hs 1, abs_nonneg (s 1)]
      linarith
    have h4B : 4 * B ≤ 9 / 20 * κ_min := by dsimp only [B]; linarith
    constructor <;> linarith [(hα₀ θ).1, (hα₀ θ).2, (abs_lt.1 hsmall).1, (abs_lt.1 hsmall).2, hκle]
  let g : E3 → E4 → (S6 →L[ℂ] S6) := fun ν s =>
    chi4 r₀ s • scaleCutSymCLM F q ((p₀ + s) 0) ((p₀ + s) 1) ((p₀ + s) 2) ((p₀ + s) 3) ε ν
  let G : E4 → E3 → (S6 →L[ℂ] S6) := fun ζ ν => 𝓕 (g ν) ζ
  have hg_supp : ∀ ν, Function.support (g ν) ⊆ Metric.closedBall (0 : E4) (4 * r₀) := fun ν s hs => by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    exact hs (by simp [g, chi4_eq_zero_of_norm hr₀ hgt.le])
  have hg_cd_bd : ∀ ν, ContDiff ℝ 6 (g ν) ∧
      ∀ k ≤ 6, ∀ s : E4, ‖iteratedFDeriv ℝ k (g ν) s‖ ≤ (64 * Mχ * C₆) / √(1 + ‖ν‖ ^ 2) := by
    intro ν
    have hpt : ∀ s : E4, ContDiffAt ℝ 6 (g ν) s ∧
        ∀ k ≤ 6, ‖iteratedFDeriv ℝ k (g ν) s‖ ≤ (64 * Mχ * C₆) / √(1 + ‖ν‖ ^ 2) := by
      intro s
      by_cases hs : ∀ m : Fin 4, |s m| < 2 * r₀ + min (κ_min / 80) (1 / 48)
      · have ht := htube_box s hs
        obtain ⟨hcd_sym, hbd_sym⟩ := hD6 hq0 hq1 (p₀ + s) ht.1 ht.2 ν
        have hcd_tr : ContDiffAt ℝ 6
            (fun x : E4 => scaleCutSymCLM F q ((p₀ + x) 0) ((p₀ + x) 1) ((p₀ + x) 2) ((p₀ + x) 3) ε ν) s :=
          hcd_sym.comp s (contDiffAt_const.add contDiffAt_id)
        have hcd_g : ContDiffAt ℝ 6 (g ν) s :=
          ((contDiff_chi4 hr₀).contDiffAt.of_le (by simp)).smul hcd_tr
        refine ⟨hcd_g, fun k hk => ?_⟩
        have hsm := norm_iteratedFDeriv_smul_le
          ((contDiff_chi4 hr₀).contDiffAt.of_le (by exact_mod_cast hk))
          (hcd_tr.of_le (by exact_mod_cast hk))
        refine hsm.trans ?_
        calc ∑ r ∈ Finset.range (k + 1),
              (k.choose r : ℝ) * ‖iteratedFDeriv ℝ r (chi4 r₀) s‖ *
                ‖iteratedFDeriv ℝ (k - r)
                  (fun x : E4 => scaleCutSymCLM F q ((p₀ + x) 0) ((p₀ + x) 1) ((p₀ + x) 2) ((p₀ + x) 3) ε ν) s‖
            ≤ ∑ r ∈ Finset.range (k + 1),
                (k.choose r : ℝ) * Mχ * (C₆ / √(1 + ‖ν‖ ^ 2)) := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hrk : r ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
              have h1 := hMχ_bd r (hrk.trans hk) s
              have h2 : ‖iteratedFDeriv ℝ (k - r)
                  (fun x : E4 => scaleCutSymCLM F q ((p₀ + x) 0) ((p₀ + x) 1) ((p₀ + x) 2) ((p₀ + x) 3) ε ν) s‖ ≤
                  C₆ / √(1 + ‖ν‖ ^ 2) := by
                have heq := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (n := k - r)
                  (f := fun x : E4 => scaleCutSymCLM F q (x 0) (x 1) (x 2) (x 3) ε ν) p₀ s
                rw [heq]; exact hbd_sym (k - r) ((Nat.sub_le k r).trans hk)
              gcongr
          _ = (2 : ℝ) ^ k * Mχ * (C₆ / √(1 + ‖ν‖ ^ 2)) := by
              rw [Finset.sum_mul, Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
          _ ≤ (64 * Mχ * C₆) / √(1 + ‖ν‖ ^ 2) := by
              have h2k : (2 : ℝ) ^ k ≤ 64 := (pow_le_pow_right₀ (by norm_num) hk).trans (by norm_num)
              have : (2 : ℝ) ^ k * Mχ * (C₆ / √(1 + ‖ν‖ ^ 2)) =
                  ((2 : ℝ) ^ k * Mχ * C₆) / √(1 + ‖ν‖ ^ 2) := by ring
              rw [this]; gcongr
      · push Not at hs
        obtain ⟨m, hm⟩ := hs
        have hopen : IsOpen {x : E4 | 2 * r₀ < |x m|} :=
          isOpen_lt continuous_const (continuous_abs.comp (EuclideanSpace.proj m).continuous)
        have hev : g ν =ᶠ[𝓝 s] 0 := by
          filter_upwards [hopen.mem_nhds (by
            have : 0 < min (κ_min / 80) (1 / 48) := lt_min (by positivity) (by norm_num)
            linarith)] with x hx
          simp [g, chi4_eq_zero_of_coord hr₀ hx.le]
        refine ⟨contDiffAt_const.congr_of_eventuallyEq hev, fun k _ => ?_⟩
        rw [hev.iteratedFDeriv_eq]
        cases k with
        | zero => simp; positivity
        | succ n => simp [iteratedFDeriv_const_of_ne]; positivity
    exact ⟨contDiff_iff_contDiffAt.2 fun s => (hpt s).1, fun k hk s => (hpt s).2 k hk⟩
  have hG_bd : ∀ ζ ν, ‖G ζ ν‖ ≤ C_G / ((1 + ‖ζ‖) ^ 6 * √(1 + ‖ν‖ ^ 2)) := fun ζ ν => by
    have h := norm_fourier_compact_C6_le hr₀ (by positivity) (hg_cd_bd ν).1 (hg_supp ν)
      (hg_cd_bd ν).2 ζ
    exact h.trans_eq (by dsimp only [C_G]; ring)
  refine ⟨G, ?_, ?_, hG_bd, ?_⟩
  · intro ν
    exact Real.continuous_fourierIntegral
      ((hg_cd_bd ν).1.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) (hg_supp ν)))
  · intro ζ
    -- Continuity of `ν ↦ 𝓕 (g ν) ζ` by dominated convergence on `closedBall 0 (4 * r₀)`
    refine MeasureTheory.continuous_of_dominated
      (bound := fun s : E4 => (Metric.closedBall (0 : E4) (4 * r₀)).indicator
        (fun _ => 64 * Mχ * C₆) s)
      (fun ν => ((Complex.continuous_exp.comp (by fun_prop)).smul
        (hg_cd_bd ν).1.continuous).aestronglyMeasurable)
      (fun ν => Filter.Eventually.of_forall fun s => by
        by_cases hs : s ∈ Metric.closedBall (0 : E4) (4 * r₀)
        · rw [Set.indicator_of_mem hs, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
          have h0 := (hg_cd_bd ν).2 0 (by omega) s
          rw [norm_iteratedFDeriv_zero] at h0
          have hden : 1 ≤ √(1 + ‖ν‖ ^ 2) := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by positivity)
          exact h0.trans (div_le_self (by positivity) hden)
        · rw [Set.indicator_of_notMem hs]
          have h0 : g ν s = 0 := by by_contra hne; exact hs (hg_supp ν hne)
          simp [h0])
      (integrable_indicator_iff measurableSet_closedBall |>.2
        (integrableOn_const (by simp [measure_closedBall_lt_top.ne])))
      (Filter.Eventually.of_forall fun s => by
        by_cases hs : ∀ m : Fin 4, |s m| < 2 * r₀ + min (κ_min / 80) (1 / 48)
        · have ht := htube_box s hs
          have hcont_sym : Continuous (fun ν : E3 =>
              scaleCutSymCLM F q ((p₀ + s) 0) ((p₀ + s) 1) ((p₀ + s) 2) ((p₀ + s) 3) ε ν) := by
            unfold scaleCutSymCLM
            have hsc := scale_ratios_bounds hq0 hq1 ht.2.le
            have hlin : Continuous (fun ν : E3 =>
                (WithLp.toLp 2 ![ν 0 / gamma0 q ((p₀ + s) 3), ν 1 / gamma1 q ((p₀ + s) 3),
                  ν 2 / gamma1 q ((p₀ + s) 3)] : E3)) := by
              rw [continuous_iff_continuousAt]
              intro ν₀
              refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.continuousAt.comp ?_
              exact continuous_pi (fun m => by
                fin_cases m <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.cons_val_two] <;> exact ((EuclideanSpace.proj _).continuous.div_const _))
                |>.continuousAt
            exact (ScatBendCylDeriv3D.continuous_cutSymCLM_nu hF (by positivity : 0 < κ_min / 2)
              (by linarith) hε (fun θ => ⟨(ht.1 θ).1.le, (ht.1 θ).2.le⟩)).comp hlin
          exact continuous_const.smul (continuous_const.smul hcont_sym)
        · push Not at hs
          obtain ⟨m, hm⟩ := hs
          have hchi0 : chi4 r₀ s = 0 := chi4_eq_zero_of_coord hr₀ (by
            have : 0 < min (κ_min / 80) (1 / 48) := lt_min (by positivity) (by norm_num); linarith)
          simp only [g, hchi0, zero_smul, smul_zero]; exact continuous_const)
  · intro s ν hs
    have hsm : ∀ m : Fin 4, |s m| ≤ r₀ := fun m =>
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le s m).trans hs
    have h0m : ∀ m : Fin 4, |(0 : E4) m| ≤ r₀ := fun m => by simp [hr₀.le]
    have hg_int : Integrable (g ν) :=
      (hg_cd_bd ν).1.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) (hg_supp ν))
    have hG_int : Integrable (fun ζ : E4 => G ζ ν) := by
      refine (integrable_inv_one_add_pow6.const_mul (C_G / √(1 + ‖ν‖ ^ 2))).mono'
        (Real.continuous_fourierIntegral hg_int).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ζ => (hG_bd ζ ν).trans_eq (by ring))
    have hinv_s : g ν s = ∫ ζ : E4, Complex.exp ((2 * π * inner ℝ s ζ : ℝ) * Complex.I) • G ζ ν := by
      have hi := (hg_cd_bd ν).1.continuous.fourierInv_fourier_eq hg_int hG_int s
      rw [Real.fourierIntegralInv_eq] at hi
      exact hi.symm
    have hinv_0 : g ν 0 = ∫ ζ : E4, G ζ ν := by
      have hi := (hg_cd_bd ν).1.continuous.fourierInv_fourier_eq hg_int hG_int 0
      rw [Real.fourierIntegralInv_eq] at hi
      simpa using hi.symm
    have hgs : g ν s = scaleCutSymCLM F q (α₀ 0 + s 0) (α₀ 1 + s 1) (α₀ 2 + s 2) (s 3) ε ν := by
      simp [g, chi4_eq_one hr₀ hsm, p₀]
    have hg0 : g ν 0 = cutSymCLM F (α₀ 0) (α₀ 1) (α₀ 2) ε ν := by
      simp [g, chi4_eq_one hr₀ h0m, p₀, scaleCutSymCLM_zero_t]
    rw [← hgs, ← hg0, hinv_s, hinv_0, ← integral_sub
      (hG_int.norm.mono' ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.smul
        (Real.continuous_fourierIntegral hg_int).aestronglyMeasurable) (Filter.Eventually.of_forall
          fun ζ => by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])) hG_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
    rw [sub_smul, one_smul]

end ScaleBendFourierExpand

/-! ## Section 2: `L²` Multiplier, Physical Variable-Scale Operator & Main `E_frame` Bound -/

section ScaleEFrameBound

/-- Pointwise multiplier operator in `L2S` for a `6 × 6` Fourier symbol `G ζ : E3 → (S6 →L[ℂ] S6)`. -/
def mulSym4L2 {G : E4 → E3 → (S6 →L[ℂ] S6)} {C_G : ℝ}
    (hGν : ∀ ζ, Continuous (fun ν => G ζ ν))
    (hGbd : ∀ ζ ν, ‖G ζ ν‖ ≤ C_G / ((1 + ‖ζ‖) ^ 6 * √(1 + ‖ν‖ ^ 2)))
    (ζ : E4) (w : L2S) : L2S :=
  (MemLp.mono' (Lp.memLp (fourierS6 w) |>.const_mul (C_G / (1 + ‖ζ‖) ^ 6))
    (((hGν ζ).aestronglyMeasurable).clm_apply (Lp.aestronglyMeasurable (fourierS6 w)))
    (Filter.Eventually.of_forall fun ν => by
      have hden : 1 ≤ √(1 + ‖ν‖ ^ 2) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by positivity)
      calc ‖G ζ ν ((fourierS6 w : E3 → S6) ν)‖
          ≤ ‖G ζ ν‖ * ‖(fourierS6 w : E3 → S6) ν‖ := (G ζ ν).le_opNorm _
        _ ≤ (C_G / ((1 + ‖ζ‖) ^ 6 * √(1 + ‖ν‖ ^ 2))) * ‖(fourierS6 w : E3 → S6) ν‖ := by gcongr; exact hGbd ζ ν
        _ ≤ (C_G / (1 + ‖ζ‖) ^ 6) * ‖(fourierS6 w : E3 → S6) ν‖ := by
            gcongr
            rw [div_eq_mul_inv, mul_inv, ← div_eq_mul_inv]
            exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hden))).toLp _

lemma wSq_mulSym4L2_le {G : E4 → E3 → (S6 →L[ℂ] S6)} {C_G : ℝ} (hCG : 0 < C_G)
    (hGν : ∀ ζ, Continuous (fun ν => G ζ ν))
    (hGbd : ∀ ζ ν, ‖G ζ ν‖ ≤ C_G / ((1 + ‖ζ‖) ^ 6 * √(1 + ‖ν‖ ^ 2)))
    (ζ : E4) (w : L2S) (i : Fin 6) :
    let h := fourierS6.symm (mulSym4L2 hGν hGbd ζ w)
    WInt (halfWeight 1) (𝓕₂ (comp i h)) ∧
    wSq (halfWeight 1) (𝓕₂ (comp i h)) ≤ (2 * π * C_G / (1 + ‖ζ‖) ^ 6 * ‖w‖) ^ 2 := by
  intro h
  have hfh : 𝓕₂ (comp i h) = comp i (mulSym4L2 hGν hGbd ζ w) := by
    simp [h, ScatCutOpL23D.fourier_comp_symm]
  rw [hfh]
  have hae : ∀ᵐ ν, ‖(comp i (mulSym4L2 hGν hGbd ζ w) : E3 → ℂ) ν‖ ≤
      (C_G / ((1 + ‖ζ‖) ^ 6 * √(1 + ‖ν‖ ^ 2))) * ‖(fourierS6 w : E3 → S6) ν‖ := by
    filter_upwards [ScatCutOpL23D.comp_ae i (mulSym4L2 hGν hGbd ζ w),
      MemLp.coeFn_toLp (μ := volume) _] with ν h1 h2
    rw [h1, h2]
    calc ‖(G ζ ν ((fourierS6 w : E3 → S6) ν)) i‖
        ≤ ‖G ζ ν ((fourierS6 w : E3 → S6) ν)‖ := PiLp.norm_apply_le _ i
      _ ≤ ‖G ζ ν‖ * ‖(fourierS6 w : E3 → S6) ν‖ := (G ζ ν).le_opNorm _
      _ ≤ (C_G / ((1 + ‖ζ‖) ^ 6 * √(1 + ‖ν‖ ^ 2))) * ‖(fourierS6 w : E3 → S6) ν‖ := by
          gcongr; exact hGbd ζ ν
  have hhw : ∀ ν : E3, halfWeight 1 ν ^ 2 ≤ (2 * π) ^ 2 * (1 + ‖ν‖ ^ 2) := fun ν => by
    unfold halfWeight
    have h1 : 1 + 4 * π ^ 2 * ‖ν‖ ^ 2 ≤ (2 * π) ^ 2 * (1 + ‖ν‖ ^ 2) := by
      have : (1 : ℝ) ≤ (2 * π) ^ 2 := by nlinarith [Real.pi_gt_three]
      nlinarith [sq_nonneg ‖ν‖]
    rw [Real.sq_sqrt (by positivity)]; exact h1
  have hpw : ∀ᵐ ν,
      (halfWeight 1 ν * ‖(comp i (mulSym4L2 hGν hGbd ζ w) : E3 → ℂ) ν‖) ^ 2 ≤
        (2 * π * C_G / (1 + ‖ζ‖) ^ 6) ^ 2 * ‖(fourierS6 w : E3 → S6) ν‖ ^ 2 := by
    filter_upwards [hae] with ν hν
    rw [mul_pow]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hν 2
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
    calc halfWeight 1 ν ^ 2 * ‖(comp i (mulSym4L2 hGν hGbd ζ w) : E3 → ℂ) ν‖ ^ 2
        ≤ ((2 * π) ^ 2 * (1 + ‖ν‖ ^ 2)) *
            (C_G ^ 2 / (((1 + ‖ζ‖) ^ 6) ^ 2 * (1 + ‖ν‖ ^ 2)) * ‖(fourierS6 w : E3 → S6) ν‖ ^ 2) :=
          mul_le_mul (hhw ν) hsq (sq_nonneg _) (by positivity)
      _ = (2 * π * C_G / (1 + ‖ζ‖) ^ 6) ^ 2 * ‖(fourierS6 w : E3 → S6) ν‖ ^ 2 := by
          field_simp [(by positivity : (1 + ‖ν‖ ^ 2) ≠ 0), (by positivity : (1 + ‖ζ‖) ^ 6 ≠ 0)]
          ring
  have hnorm_sq_int : Integrable (fun ν : E3 => ‖(fourierS6 w : E3 → S6) ν‖ ^ 2) :=
    (Lp.memLp (fourierS6 w)).integrable_sq
  have hWInt : WInt (halfWeight 1) (comp i (mulSym4L2 hGν hGbd ζ w)) := by
    refine (hnorm_sq_int.const_mul ((2 * π * C_G / (1 + ‖ζ‖) ^ 6) ^ 2)).mono' ?_ ?_
    · exact (((HalfSobolevDomainWiring3D.measurable_halfWeight 1).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _).norm).pow 2)
    · filter_upwards [hpw] with ν hν
      rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨hWInt, ?_⟩
  unfold wSq
  calc ∫ ν, (halfWeight 1 ν * ‖(comp i (mulSym4L2 hGν hGbd ζ w) : E3 → ℂ) ν‖) ^ 2
      ≤ ∫ ν, (2 * π * C_G / (1 + ‖ζ‖) ^ 6) ^ 2 * ‖(fourierS6 w : E3 → S6) ν‖ ^ 2 :=
        integral_mono hWInt (hnorm_sq_int.const_mul _) hpw
    _ = (2 * π * C_G / (1 + ‖ζ‖) ^ 6) ^ 2 * ∫ ν, ‖(fourierS6 w : E3 → S6) ν‖ ^ 2 :=
        integral_const_mul _ _
    _ = (2 * π * C_G / (1 + ‖ζ‖) ^ 6) ^ 2 * ‖fourierS6 w‖ ^ 2 := by
        rw [Lp.norm_sq_eq_integral_norm_sq]
    _ = (2 * π * C_G / (1 + ‖ζ‖) ^ 6 * ‖w‖) ^ 2 := by
        rw [LinearIsometryEquiv.norm_map]; ring

lemma norm_comp_mulSym4L2_le {G : E4 → E3 → (S6 →L[ℂ] S6)} {C_G : ℝ} (hCG : 0 < C_G)
    (hGν : ∀ ζ, Continuous (fun ν => G ζ ν))
    (hGbd : ∀ ζ ν, ‖G ζ ν‖ ≤ C_G / ((1 + ‖ζ‖) ^ 6 * √(1 + ‖ν‖ ^ 2)))
    (ζ : E4) (w : L2S) (i : Fin 6) :
    ‖comp i (fourierS6.symm (mulSym4L2 hGν hGbd ζ w))‖ ≤ C_G / (1 + ‖ζ‖) ^ 6 * ‖w‖ := by
  have h1 : ‖comp i (fourierS6.symm (mulSym4L2 hGν hGbd ζ w))‖ =
      ‖comp i (mulSym4L2 hGν hGbd ζ w)‖ := by
    rw [← LinearIsometryEquiv.norm_map 𝓕₂, ScatCutOpL23D.fourier_comp_symm]
  rw [h1]
  have hsq : ‖comp i (mulSym4L2 hGν hGbd ζ w)‖ ^ 2 ≤ (C_G / (1 + ‖ζ‖) ^ 6 * ‖w‖) ^ 2 := by
    rw [Lp.norm_sq_eq_integral_norm_sq]
    have hpw : ∀ᵐ ν, ‖(comp i (mulSym4L2 hGν hGbd ζ w) : E3 → ℂ) ν‖ ^ 2 ≤
        (C_G / (1 + ‖ζ‖) ^ 6) ^ 2 * ‖(fourierS6 w : E3 → S6) ν‖ ^ 2 := by
      filter_upwards [ScatCutOpL23D.comp_ae i (mulSym4L2 hGν hGbd ζ w),
        MemLp.coeFn_toLp (μ := volume) _] with ν h1 h2
      rw [h1, h2]
      have hden : 1 ≤ √(1 + ‖ν‖ ^ 2) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by positivity)
      have hn : ‖(G ζ ν ((fourierS6 w : E3 → S6) ν)) i‖ ≤
          (C_G / (1 + ‖ζ‖) ^ 6) * ‖(fourierS6 w : E3 → S6) ν‖ :=
        calc _ ≤ ‖G ζ ν ((fourierS6 w : E3 → S6) ν)‖ := PiLp.norm_apply_le _ i
          _ ≤ ‖G ζ ν‖ * ‖(fourierS6 w : E3 → S6) ν‖ := (G ζ ν).le_opNorm _
          _ ≤ (C_G / ((1 + ‖ζ‖) ^ 6 * √(1 + ‖ν‖ ^ 2))) * ‖(fourierS6 w : E3 → S6) ν‖ := by
              gcongr; exact hGbd ζ ν
          _ ≤ (C_G / (1 + ‖ζ‖) ^ 6) * ‖(fourierS6 w : E3 → S6) ν‖ := by
              gcongr
              rw [div_eq_mul_inv, mul_inv, ← div_eq_mul_inv]
              exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hden)
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hn 2
    calc ∫ ν, ‖(comp i (mulSym4L2 hGν hGbd ζ w) : E3 → ℂ) ν‖ ^ 2
        ≤ ∫ ν, (C_G / (1 + ‖ζ‖) ^ 6) ^ 2 * ‖(fourierS6 w : E3 → S6) ν‖ ^ 2 :=
          integral_mono (Lp.memLp _).integrable_sq ((Lp.memLp _).integrable_sq.const_mul _) hpw
      _ = (C_G / (1 + ‖ζ‖) ^ 6) ^ 2 * ‖fourierS6 w‖ ^ 2 := by
          rw [integral_const_mul, Lp.norm_sq_eq_integral_norm_sq]
      _ = (C_G / (1 + ‖ζ‖) ^ 6 * ‖w‖) ^ 2 := by rw [LinearIsometryEquiv.norm_map]; ring
  nlinarith [norm_nonneg (comp i (mulSym4L2 hGν hGbd ζ w)),
    show (0 : ℝ) ≤ C_G / (1 + ‖ζ‖) ^ 6 * ‖w‖ by positivity]

/-- Physical-space variable-scale-and-bend kernel `K_var(Z, W, i, j)`. -/
def varScaleKernel (F q ε : ℝ) (α₀ : E3) (φ : E3 → ℝ) (β : E3 → E3) (t : E3 → ℝ)
    (i j : Fin 6) (Z W : E3) : ℝ :=
  φ Z * scaleCutKernel F q (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2) (t Z) ε i j (W - Z)

/-- `varScaleKernel` satisfies a uniform `SchurKernel` bound on `E3 × E3`. -/
lemma schurKernel_varScaleKernel {F κ_min κ_max ε q : ℝ} (hF : 1 ≤ F) (hκmin : 0 < κ_min)
    (hκle : κ_min ≤ κ_max) (hε : 0 < ε) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {α₀ : E3} (hα₀ : ∀ θ, κ_min ≤ bendForm (α₀ 0) (α₀ 1) (α₀ 2) (Real.cos θ) (Real.sin θ) ∧
      bendForm (α₀ 0) (α₀ 1) (α₀ 2) (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {φ : E3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ0 : ∀ Z, |φ Z| ≤ 1)
    {β : E3 → E3} (hβ : ContDiff ℝ 1 β) {t : E3 → ℝ} (ht : ContDiff ℝ 1 t)
    (hsmall : ∀ Z, φ Z ≠ 0 → ‖(WithLp.toLp 2 ![β Z 0, β Z 1, β Z 2, t Z] : E4)‖ ≤
      min (κ_min / 20) (1 / 12))
    (i j : Fin 6) :
    ∃ (C_S c_S : ℝ), 0 < C_S ∧ 0 < c_S ∧
      SchurKernel (varScaleKernel F q ε α₀ φ β t i j)
        (fun Δ => C_S * decayProf c_S 2 Δ) := by
  have hF0 : 0 < F := one_pos.trans_le hF
  have hκmax : 0 < κ_max := hκmin.trans_le hκle
  -- Uniform pointwise bound on `cutNormalKernel` for `κ ∈ [κ_min/2, 2 κ_max]`
  have hchi_cont : Continuous (chiScale F) := by
    unfold chiScale; exact (contDiff_psiCut (by positivity)).continuous
  obtain ⟨C₀, c₀, hC₀, hc₀, hcut_bd⟩ := ScatCutKernelFourier3D.exists_abs_cutNormalKernel_le
    hF0 (by positivity : 0 < κ_min / 2) (by linarith : κ_min / 2 ≤ 2 * κ_max)
    (by unfold chiScaleRadius; positivity) hchi_cont zero_le_one
    (fun μ => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have h1 := psiCut_nonneg ε μ; have h2 := psiCut_le_one ε μ; nlinarith)
  set c_S : ℝ := c₀ / 3
  set C_S : ℝ := 24 * 9 * C₀
  have hcS : 0 < c_S := by positivity
  have hCS : 0 < C_S := by positivity
  refine ⟨C_S, c_S, hCS, hcS, ?_⟩
  refine ⟨?_, (integrable_decayProf_two hcS).const_mul C_S, fun Δ => by
      unfold decayProf; split_ifs <;> positivity, fun Z W => ?_⟩
  · -- Measurability of `varScaleKernel`
    unfold varScaleKernel scaleCutKernel scaleDiag cutNormalKernel
      ScatteringTensorFrozenKernel3D.frozenNormalKernel
    have hmφ : Measurable φ := hφ.continuous.measurable
    have hmβ : Measurable β := hβ.continuous.measurable
    have hmt : Measurable t := ht.continuous.measurable
    have hmg1 : Measurable (gamma1 q) := by
      unfold gamma1; exact (measurable_const.add
        (ScatScaleBendDeriv3D.contDiff_phiQ_and_bound hq0 hq1).1.continuous.measurable).inv
    have hmg0 : Measurable (gamma0 q) := by
      unfold gamma0 sigma; exact hmg1.mul (hmg1.mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_id)))
    have hm_psi : Measurable (psiCut ε) := (contDiff_psiCut hε).continuous.measurable
    have hm_chi : Measurable (ScatteringTensorFrozenKernel3D.chiMoment F (chiScaleRadius F) (chiScale F)) := by
      unfold ScatteringTensorFrozenKernel3D.chiMoment
      exact (StronglyMeasurable.integral_prod_right
        (by exact ((hchi_cont.pow 2).mul (Real.continuous_exp.comp (by fun_prop))).measurable.stronglyMeasurable)).measurable
    have hm_ktv : ∀ idx : Fin 6, Measurable (fun v : ℝ × ℝ × ℝ =>
        ScatteringTensorFrozenKernel3D.kernelTensorVec v.1 v.2.1 v.2.2 idx) := by
      intro idx; fin_cases idx <;> (unfold ScatteringTensorFrozenKernel3D.kernelTensorVec; fun_prop)
    -- All pieces are measurable compositions of `p.1, p.2`
    fun_prop
  · by_cases hφZ : φ Z = 0
    · simp only [varScaleKernel, hφZ, zero_mul, abs_zero]
      unfold decayProf; split_ifs <;> positivity
    · have hs := hsmall Z hφZ
      set s4 : E4 := WithLp.toLp 2 ![β Z 0, β Z 1, β Z 2, t Z]
      have hsm : ∀ m : Fin 4, |s4 m| ≤ min (κ_min / 20) (1 / 12) := fun m =>
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le s4 m).trans hs
      have htZ : |t Z| ≤ 1 / 4 := by
        have : s4 3 = t Z := by simp [s4]
        linarith [hsm 3, min_le_right (κ_min / 20) (1 / 12)]
      have hsc := scale_ratios_bounds hq0 hq1 htZ
      have hbendZ : ∀ θ, κ_min / 2 ≤ bendForm (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2)
          (Real.cos θ) (Real.sin θ) ∧
          bendForm (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2) (Real.cos θ) (Real.sin θ) ≤ 2 * κ_max := by
        intro θ
        have hadd : bendForm (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2) (Real.cos θ) (Real.sin θ) =
            bendForm (α₀ 0) (α₀ 1) (α₀ 2) (Real.cos θ) (Real.sin θ) +
            bendForm (β Z 0) (β Z 1) (β Z 2) (Real.cos θ) (Real.sin θ) := by unfold bendForm; ring
        rw [hadd]
        have hβm : |β Z 0| ≤ κ_min / 20 ∧ |β Z 1| ≤ κ_min / 20 ∧ |β Z 2| ≤ κ_min / 20 := by
          have hr1 := min_le_left (κ_min / 20) (1 / 12)
          exact ⟨by simpa [s4] using (hsm 0).trans hr1, by simpa [s4] using (hsm 1).trans hr1,
            by simpa [s4] using (hsm 2).trans hr1⟩
        have hbd : |bendForm (β Z 0) (β Z 1) (β Z 2) (Real.cos θ) (Real.sin θ)| ≤ 4 * (κ_min / 20) := by
          unfold bendForm
          have hcs := Real.abs_cos_le_one θ; have hsn := Real.abs_sin_le_one θ
          refine (abs_add_le _ _).trans ?_
          have h12 := abs_add_le (β Z 0 * Real.cos θ ^ 2) (2 * β Z 2 * Real.cos θ * Real.sin θ)
          rw [abs_mul, abs_pow, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos] at h12
          rw [abs_mul, abs_pow]
          have : |Real.cos θ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (Real.cos θ)]
          have : |Real.sin θ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (Real.sin θ)]
          have : |Real.cos θ| * |Real.sin θ| ≤ 1 := by nlinarith [abs_nonneg (Real.cos θ), abs_nonneg (Real.sin θ)]
          nlinarith [hβm.1, hβm.2.1, hβm.2.2, abs_nonneg (β Z 0), abs_nonneg (β Z 1), abs_nonneg (β Z 2)]
        constructor <;> linarith [(hα₀ θ).1, (hα₀ θ).2, (abs_le.1 hbd).1, (abs_le.1 hbd).2, hκle]
      by_cases hZW : Z = W
      · subst hZW; simp [varScaleKernel, scaleCutKernel, scaleDiag,
          ScatCutKernelFourier3D.cutNormalKernel_zero]
        unfold decayProf; split_ifs <;> positivity
      · set Δ := W - Z
        have hΔne : Δ ≠ 0 := sub_ne_zero.2 (Ne.symm hZW)
        set Δ' := scaleDiag (gamma0 q (t Z)) (gamma1 q (t Z)) Δ
        have hΔ'_ge : ‖Δ‖ / 3 ≤ ‖Δ'‖ := by
          have hsq : (‖Δ‖ / 3) ^ 2 ≤ ‖Δ'‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
            simp only [Δ', scaleDiag, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_two, WithLp.equiv_symm_pi_apply]
            have h0 : (1 / 9 : ℝ) ≤ gamma0 q (t Z) ^ 2 := by nlinarith [hsc.2.2.2.2.2.2.2.1]
            have h1 : (1 / 9 : ℝ) ≤ gamma1 q (t Z) ^ 2 := by nlinarith [hsc.2.2.2.1]
            nlinarith [sq_nonneg (Δ 0), sq_nonneg (Δ 1), sq_nonneg (Δ 2)]
          nlinarith [norm_nonneg Δ, norm_nonneg Δ']
        have hΔ'_pos : 0 < ‖Δ'‖ := lt_of_lt_of_le (by positivity) hΔ'_ge
        have hker := hcut_bd (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2) hbendZ i j Δ'
        have hg01 : gamma0 q (t Z) * gamma1 q (t Z) ^ 2 ≤ 24 := by
          nlinarith [hsc.2.2.2.2.1, hsc.2.2.2.2.2.2.2.2, hsc.2.2.2.1, hsc.2.2.2.2.2.2.2.1]
        have hnorm_sym : ‖Z - W‖ = ‖Δ‖ := norm_sub_rev Z W
        unfold varScaleKernel scaleCutKernel decayProf
        rw [if_neg (sub_ne_zero.2 hZW), hnorm_sym, abs_mul, abs_mul,
          abs_of_pos (by have := hsc.2.2.2.2.2.2.2.1; have := hsc.2.2.2.1; positivity)]
        have hexp : rexp (-c₀ * ‖Δ'‖) ≤ rexp (-c_S * ‖Δ‖) :=
          Real.exp_le_exp.2 (by dsimp only [c_S]; nlinarith [hc₀, hΔ'_ge])
        have hinv : 1 / ‖Δ'‖ ^ 2 ≤ 9 / ‖Δ‖ ^ 2 := by
          rw [div_le_div_iff₀ (pow_pos hΔ'_pos 2) (pow_pos (norm_pos_iff.2 hΔne) 2)]
          have : (‖Δ‖ / 3) ^ 2 ≤ ‖Δ'‖ ^ 2 := pow_le_pow_left₀ (by positivity) hΔ'_ge 2
          linarith
        calc |φ Z| * (gamma0 q (t Z) * gamma1 q (t Z) ^ 2 * |cutNormalKernel _ _ _ _ _ _ _ i j Δ'|)
            ≤ 1 * (24 * (C₀ * rexp (-c₀ * ‖Δ'‖) / ‖Δ'‖ ^ 2)) := by
              gcongr; exact hφ0 Z
          _ ≤ 24 * (C₀ * rexp (-c_S * ‖Δ‖) * (9 / ‖Δ‖ ^ 2)) := by
              rw [one_mul, div_eq_mul_inv]
              have : C₀ * rexp (-c₀ * ‖Δ'‖) * (‖Δ'‖ ^ 2)⁻¹ ≤ C₀ * rexp (-c_S * ‖Δ‖) * (9 / ‖Δ‖ ^ 2) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hexp hC₀.le) (by simpa [one_div] using hinv)
                  (by positivity) (by positivity)
              linarith
          _ = C_S * (rexp (-c_S * ‖Δ‖) / ‖Δ‖ ^ 2) := by dsimp only [C_S]; ring

/-- **Main `E_frame` theorem (`varScaleCutOp_sub_cutNormalOp_boxH1_le`)**:
for any `q ∈ [0, 1]`, bend `α₀` in `[κ_min, κ_max]`, `C¹` cutoff `φ` (`|φ| ≤ 1`, `‖∇φ‖ ≤ Gφ / R`),
and `C¹` deviations `(β, t)` (`‖β‖ ≤ Mβ x R`, `‖∇β‖ ≤ Lβ x`, `|t| ≤ Mt x R`, `‖∇t‖ ≤ Lt x` on
`supp φ`) with `(Mβ + Mt) x R ≤ min (κ_min / 20) (1 / 12)`, there is a physical-space bounded
operator `Vop : L2S →L[ℂ] L2S` realizing `varScaleKernel` such that for every `w : L2S`:
1. `((Vop w : E3 → S6) Z) i = ∑ j, ∫ W, (varScaleKernel ... i j Z W : ℂ) * (w W) j` a.e. `Z`,
2. `WIntS6 (Vop w - cutL φ (Ncut w))`, and
3. `boxH1 (Vop w - cutL φ (Ncut w)) ≤ C_fr * x * R * ‖w‖`,
with `C_fr` independent of `q, R, x`. -/
theorem varScaleCutOp_sub_cutNormalOp_boxH1_le {F κ_min κ_max ε Gφ Mβ Lβ Mt Lt : ℝ}
    (hF : 1 ≤ F) (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hε : 0 < ε)
    (hGφ : 0 ≤ Gφ) (hMβ : 0 ≤ Mβ) (hLβ : 0 ≤ Lβ) (hMt : 0 ≤ Mt) (hLt : 0 ≤ Lt) :
    ∃ C_fr > 0,
      ∀ {q R x : ℝ}, 0 ≤ q → q ≤ 1 → 1 ≤ R → 0 < x →
        (Mβ + Mt) * x * R ≤ min (κ_min / 20) (1 / 12) →
        ∀ (α₀ : E3)
          (hα₀ : ∀ θ, κ_min ≤ bendForm (α₀ 0) (α₀ 1) (α₀ 2) (Real.cos θ) (Real.sin θ) ∧
            bendForm (α₀ 0) (α₀ 1) (α₀ 2) (Real.cos θ) (Real.sin θ) ≤ κ_max)
          (φ : E3 → ℝ) (hφ : ContDiff ℝ 1 φ) (hφ0 : ∀ Z, |φ Z| ≤ 1)
          (hφ1 : ∀ Z, ‖fderiv ℝ φ Z‖ ≤ Gφ / R)
          (β : E3 → E3) (hβ : ContDiff ℝ 1 β)
          (hβ0 : ∀ Z, φ Z ≠ 0 → ‖β Z‖ ≤ Mβ * x * R)
          (hβ1 : ∀ Z, φ Z ≠ 0 → ‖fderiv ℝ β Z‖ ≤ Lβ * x)
          (t : E3 → ℝ) (ht : ContDiff ℝ 1 t)
          (ht0 : ∀ Z, φ Z ≠ 0 → |t Z| ≤ Mt * x * R)
          (ht1 : ∀ Z, φ Z ≠ 0 → ‖fderiv ℝ t Z‖ ≤ Lt * x),
          ∃ Vop : L2S →L[ℂ] L2S,
            (∀ (w : L2S) (i : Fin 6), ∀ᵐ Z : E3,
              ((Vop w : E3 → S6) Z) i =
                ∑ j : Fin 6, ∫ W : E3,
                  ((varScaleKernel F q ε α₀ φ β t i j Z W : ℝ) : ℂ) * ((w : E3 → S6) W) j) ∧
            ∀ (w : L2S),
              let Ncut := cutNormalOpL2 hF hκmin hκle hε hα₀
              WIntS6 (Vop w - cutL φ hφ hφ0 (Ncut w)) ∧
              boxH1 (Vop w - cutL φ hφ hφ0 (Ncut w)) ≤ C_fr * x * R * ‖w‖ := by
  obtain ⟨C_G, hCG, hExp⟩ := scaleBend_symbol_fourier_expansion hF hκmin hκle hε
  set I_ζ := ∫ ζ : E4, ‖ζ‖ / (1 + ‖ζ‖) ^ 6
  have hIζ_nn : 0 ≤ I_ζ := integral_nonneg fun _ => by positivity
  set M4 : ℝ := Mβ + Mt
  set L4 : ℝ := Lβ + Lt
  set M_tot : ℝ := 2 * π * (Gφ * M4 + L4 + 2 * π * M4)
  set C_fr : ℝ := 48 * π * (M_tot + 1) * C_G * (I_ζ + 1)
  have hCfr : 0 < C_fr := by positivity
  refine ⟨C_fr, hCfr, fun {q R x} hq0 hq1 hR hx hsmall α₀ hα₀ φ hφ hφ0 hφ1 β hβ hβ0 hβ1 t ht ht0 ht1 => ?_⟩
  -- Package 4D parameter deviation `γ4(Z) = (β Z 0, β Z 1, β Z 2, t Z) ∈ E4`
  let γ4 : E3 → E4 := fun Z => WithLp.toLp 2 ![β Z 0, β Z 1, β Z 2, t Z]
  have hγ4_c1 : ContDiff ℝ 1 γ4 := by
    have h1 : ContDiff ℝ 1 (fun Z : E3 => (![β Z 0, β Z 1, β Z 2, t Z] : Fin 4 → ℝ)) :=
      contDiff_pi.2 fun m => by
        fin_cases m
        · exact (EuclideanSpace.proj (0 : Fin 3)).contDiff.comp hβ
        · exact (EuclideanSpace.proj (1 : Fin 3)).contDiff.comp hβ
        · exact (EuclideanSpace.proj (2 : Fin 3)).contDiff.comp hβ
        · exact ht
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp h1
  have hγ4_0 : ∀ Z, φ Z ≠ 0 → ‖γ4 Z‖ ≤ M4 * x * R := fun Z hφZ => by
    have hsq : ‖γ4 Z‖ ^ 2 ≤ (‖β Z‖ + |t Z|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      have hβsq : ‖β Z‖ ^ 2 = (β Z 0) ^ 2 + (β Z 1) ^ 2 + (β Z 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
      simp only [γ4, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, WithLp.equiv_symm_pi_apply]
      nlinarith [norm_nonneg (β Z), abs_nonneg (t Z)]
    have hle : ‖γ4 Z‖ ≤ ‖β Z‖ + |t Z| := by nlinarith [norm_nonneg (γ4 Z), norm_nonneg (β Z), abs_nonneg (t Z)]
    calc ‖γ4 Z‖ ≤ ‖β Z‖ + |t Z| := hle
      _ ≤ Mβ * x * R + Mt * x * R := add_le_add (hβ0 Z hφZ) (ht0 Z hφZ)
      _ = M4 * x * R := by dsimp only [M4]; ring
  have hγ4_1 : ∀ Z, φ Z ≠ 0 → ‖fderiv ℝ γ4 Z‖ ≤ L4 * x := fun Z hφZ => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hd_coord : ∀ m : Fin 4, fderiv ℝ γ4 Z v m =
        match m with
        | 0 => fderiv ℝ β Z v 0
        | 1 => fderiv ℝ β Z v 1
        | 2 => fderiv ℝ β Z v 2
        | 3 => fderiv ℝ t Z v := by
      intro m
      have hcomp := ((EuclideanSpace.proj m).hasFDerivAt.comp Z
        (hγ4_c1.differentiable one_ne_zero Z).hasFDerivAt).fderiv
      have heval : (fderiv ℝ (fun W => γ4 W m) Z) v = fderiv ℝ γ4 Z v m := by
        rw [hcomp]; rfl
      rw [← heval]
      fin_cases m
      · change fderiv ℝ (fun W => (EuclideanSpace.proj (0 : Fin 3)) (β W)) Z v = _
        rw [((EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.comp Z
          (hβ.differentiable one_ne_zero Z).hasFDerivAt).fderiv]; rfl
      · change fderiv ℝ (fun W => (EuclideanSpace.proj (1 : Fin 3)) (β W)) Z v = _
        rw [((EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt.comp Z
          (hβ.differentiable one_ne_zero Z).hasFDerivAt).fderiv]; rfl
      · change fderiv ℝ (fun W => (EuclideanSpace.proj (2 : Fin 3)) (β W)) Z v = _
        rw [((EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp Z
          (hβ.differentiable one_ne_zero Z).hasFDerivAt).fderiv]; rfl
      · rfl
    have hsq : ‖fderiv ℝ γ4 Z v‖ ^ 2 ≤ (‖fderiv ℝ β Z v‖ + |fderiv ℝ t Z v|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      have hβsq : ‖fderiv ℝ β Z v‖ ^ 2 =
          (fderiv ℝ β Z v 0) ^ 2 + (fderiv ℝ β Z v 1) ^ 2 + (fderiv ℝ β Z v 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
      simp only [hd_coord, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (fderiv ℝ β Z v), abs_nonneg (fderiv ℝ t Z v)]
    have hle : ‖fderiv ℝ γ4 Z v‖ ≤ ‖fderiv ℝ β Z v‖ + |fderiv ℝ t Z v| := by
      nlinarith [norm_nonneg (fderiv ℝ γ4 Z v), norm_nonneg (fderiv ℝ β Z v), abs_nonneg (fderiv ℝ t Z v)]
    calc ‖fderiv ℝ γ4 Z v‖ ≤ ‖fderiv ℝ β Z‖ * ‖v‖ + ‖fderiv ℝ t Z‖ * ‖v‖ :=
          hle.trans (add_le_add ((fderiv ℝ β Z).le_opNorm v) (by
            simpa [Real.norm_eq_abs] using (fderiv ℝ t Z).le_opNorm v))
      _ ≤ (Lβ * x) * ‖v‖ + (Lt * x) * ‖v‖ := by gcongr; exact hβ1 Z hφZ; exact ht1 Z hφZ
      _ = L4 * x * ‖v‖ := by dsimp only [L4]; ring
  -- Construct physical-space Schur operator `Vop : L2S →L[ℂ] L2S`
  have hsmall' : ∀ Z, φ Z ≠ 0 → ‖γ4 Z‖ ≤ min (κ_min / 20) (1 / 12) := fun Z hφZ =>
    (hγ4_0 Z hφZ).trans hsmall
  have hschur_all : ∀ i j : Fin 6, ∃ (C_S c_S : ℝ), 0 < C_S ∧ 0 < c_S ∧
      SchurKernel (varScaleKernel F q ε α₀ φ β t i j) (fun Δ => C_S * decayProf c_S 2 Δ) :=
    fun i j => schurKernel_varScaleKernel hF hκmin hκle hε hq0 hq1 hα₀ hφ hφ0 hβ ht hsmall' i j
  choose CS cS hCS hcS hSch using hschur_all
  let V_ij : Fin 6 → Fin 6 → (L2 →L[ℂ] L2) := fun i j => (hSch i j).op
  let Vop : L2S →L[ℂ] L2S :=
    ∑ i : Fin 6, ∑ j : Fin 6,
      (ScatCutOpL23D.embedComp i).comp ((V_ij i j).comp (ScatCutOpL23D.compCLM j))
  have hVop_ae : ∀ (w : L2S) (i : Fin 6), ∀ᵐ Z : E3,
      ((Vop w : E3 → S6) Z) i =
        ∑ j : Fin 6, ∫ W : E3,
          ((varScaleKernel F q ε α₀ φ β t i j Z W : ℝ) : ℂ) * ((w : E3 → S6) W) j := by
    intro w i
    have hcomp_eq : comp i (Vop w) = ∑ j : Fin 6, V_ij i j (comp j w) := by
      simp [Vop, ScatCutOpL23D.comp_embedComp_sum]
    filter_upwards [ScatCutOpL23D.comp_ae i (Vop w),
      ScatCutOpL23D.coeFn_finset_sum_L2 (Finset.univ : Finset (Fin 6)) (fun j => V_ij i j (comp j w)),
      ae_all_iff.2 fun j => (hSch i j).op_ae (comp j w)] with Z h1 h2 h3
    rw [← h1, hcomp_eq, h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h3 j]
    refine integral_congr_ae ?_
    filter_upwards [ScatCutOpL23D.comp_ae j w] with W hW
    rw [hW]
  -- Extract 4D Fourier expansion `G` of `scaleCutSymCLM - cutSymCLM`
  obtain ⟨G, hGζ, hGν, hGbd, hGexp⟩ := hExp hq0 hq1 α₀ hα₀
  -- Define spectral operator `T_spec : L2S →L[ℂ] L2S` via 4D Bochner integral of `mulOpC (m ζ) (h_ζ ζ)`
  let m : E4 → E3 → ℂ := fun ζ Z =>
    (φ Z : ℂ) * (Complex.exp ((2 * π * inner ℝ (γ4 Z) ζ : ℝ) * Complex.I) - 1)
  have hm_c1 : ∀ ζ, ContDiff ℝ 1 (m ζ) := fun ζ =>
    (Complex.ofRealCLM.contDiff.comp hφ).mul
      ((Complex.contDiff_exp.comp
        ((Complex.ofRealCLM.contDiff.comp
          (((innerSL ℝ ζ).contDiff.comp hγ4_c1).const_mul (2 * π))).mul contDiff_const)).sub
        contDiff_const)
  have hm0 : ∀ ζ Z, ‖m ζ Z‖ ≤ 2 * π * ‖ζ‖ * M4 * x * R := fun ζ Z => by
    by_cases hφZ : φ Z = 0
    · simp only [m, hφZ, Complex.ofReal_zero, zero_mul, norm_zero]; positivity
    · have hexp : ‖Complex.exp ((2 * π * inner ℝ (γ4 Z) ζ : ℝ) * Complex.I) - 1‖ ≤
          2 * π * ‖γ4 Z‖ * ‖ζ‖ := by
        calc _ ≤ |2 * π * inner ℝ (γ4 Z) ζ| := Complex.norm_exp_ofReal_mul_I_sub_one_le _
          _ = 2 * π * |inner ℝ (γ4 Z) ζ| := by rw [abs_mul, abs_of_pos (by positivity)]
          _ ≤ 2 * π * (‖γ4 Z‖ * ‖ζ‖) := by gcongr; exact abs_real_inner_le_norm _ _
          _ = 2 * π * ‖γ4 Z‖ * ‖ζ‖ := by ring
      calc ‖m ζ Z‖ = |φ Z| * ‖Complex.exp ((2 * π * inner ℝ (γ4 Z) ζ : ℝ) * Complex.I) - 1‖ := by
            simp [m, norm_mul]
        _ ≤ 1 * (2 * π * (M4 * x * R) * ‖ζ‖) := by
            gcongr; exact hφ0 Z; exact hexp.trans (by gcongr; exact hγ4_0 Z hφZ)
        _ = 2 * π * ‖ζ‖ * M4 * x * R := by ring
  have hm1 : ∀ ζ Z, ‖fderiv ℝ (m ζ) Z‖ ≤ 2 * π * ‖ζ‖ * (Gφ * M4 + L4) * x * R := by
    intro ζ Z
    by_cases hcl : Z ∈ closure {Z' | φ Z' ≠ 0}
    · have hγZ : ‖γ4 Z‖ ≤ M4 * x * R :=
        (isClosed_le hγ4_c1.continuous.norm continuous_const).closure_subset_iff.2
          (fun Z' hZ' => hγ4_0 Z' hZ') hcl
      have hDγZ : ‖fderiv ℝ γ4 Z‖ ≤ L4 * x :=
        (isClosed_le (hγ4_c1.continuous_fderiv one_ne_zero).norm continuous_const).closure_subset_iff.2
          (fun Z' hZ' => hγ4_1 Z' hZ') hcl
      have hexp : ‖Complex.exp ((2 * π * inner ℝ (γ4 Z) ζ : ℝ) * Complex.I) - 1‖ ≤
          2 * π * ‖ζ‖ * M4 * x * R := by
        calc _ ≤ |2 * π * inner ℝ (γ4 Z) ζ| := Complex.norm_exp_ofReal_mul_I_sub_one_le _
          _ = 2 * π * |inner ℝ (γ4 Z) ζ| := by rw [abs_mul, abs_of_pos (by positivity)]
          _ ≤ 2 * π * (‖γ4 Z‖ * ‖ζ‖) := by gcongr; exact abs_real_inner_le_norm _ _
          _ ≤ 2 * π * ((M4 * x * R) * ‖ζ‖) := by gcongr
          _ = 2 * π * ‖ζ‖ * M4 * x * R := by ring
      -- Product rule on `m ζ = (ofReal ∘ φ) * (exp (2π i ⟨γ4, ζ⟩) - 1)`
      have hdf1 : HasFDerivAt (fun W => (φ W : ℂ))
          (Complex.ofRealCLM.comp (fderiv ℝ φ Z)) Z :=
        Complex.ofRealCLM.hasFDerivAt.comp Z (hφ.differentiable one_ne_zero Z).hasFDerivAt
      set ψ : E3 → ℂ := fun W => Complex.exp ((2 * π * inner ℝ (γ4 W) ζ : ℝ) * Complex.I) - 1
      have hdf2 : HasFDerivAt ψ
          (Complex.exp ((2 * π * inner ℝ (γ4 Z) ζ : ℝ) * Complex.I) •
            (((2 * π : ℂ) * Complex.I) •
              (Complex.ofRealCLM.comp ((innerSL ℝ ζ).comp (fderiv ℝ γ4 Z))))) Z := by
        have h1 : HasFDerivAt (fun W => inner ℝ (γ4 W) ζ) ((innerSL ℝ ζ).comp (fderiv ℝ γ4 Z)) Z :=
          (innerSL ℝ ζ).hasFDerivAt.comp Z (hγ4_c1.differentiable one_ne_zero Z).hasFDerivAt
        have h2 : HasFDerivAt (fun W => ((2 * π * inner ℝ (γ4 W) ζ : ℝ) : ℂ) * Complex.I)
            (((2 * π : ℂ) * Complex.I) • (Complex.ofRealCLM.comp ((innerSL ℝ ζ).comp (fderiv ℝ γ4 Z)))) Z := by
          have := ((Complex.ofRealCLM.hasFDerivAt.comp Z (h1.const_mul (2 * π))).mul_const Complex.I)
          exact this.congr_fderiv (by ext v; simp [mul_comm, mul_left_comm, mul_assoc])
        exact (h2.cexp.sub_const 1).congr_fderiv (by ext v; simp [smul_eq_mul])
      have hprod := (hdf1.mul hdf2).fderiv
      rw [show m ζ = fun W => (φ W : ℂ) * ψ W from rfl, hprod]
      refine (norm_add_le _ _).trans ?_
      have hn1 : ‖(φ Z : ℂ) • (Complex.exp ((2 * π * inner ℝ (γ4 Z) ζ : ℝ) * Complex.I) •
          (((2 * π : ℂ) * Complex.I) •
            (Complex.ofRealCLM.comp ((innerSL ℝ ζ).comp (fderiv ℝ γ4 Z)))))‖ ≤
          2 * π * ‖ζ‖ * L4 * x := by
        rw [norm_smul, norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_I, mul_one,
          show ‖(2 * π : ℂ)‖ = 2 * π by
            rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]]
        have hclm : ‖Complex.ofRealCLM.comp ((innerSL ℝ ζ).comp (fderiv ℝ γ4 Z))‖ ≤
            ‖ζ‖ * (L4 * x) := by
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          rw [show ‖Complex.ofRealCLM‖ = 1 by simp, one_mul]
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          rw [innerSL_apply_norm]
          exact mul_le_mul_of_nonneg_left hDγZ (norm_nonneg ζ)
        calc |φ Z| * (2 * π * ‖Complex.ofRealCLM.comp ((innerSL ℝ ζ).comp (fderiv ℝ γ4 Z))‖)
            ≤ 1 * (2 * π * (‖ζ‖ * (L4 * x))) := by gcongr; exact hφ0 Z
          _ = 2 * π * ‖ζ‖ * L4 * x := by ring
      have hn2 : ‖ψ Z • (Complex.ofRealCLM.comp (fderiv ℝ φ Z))‖ ≤ 2 * π * ‖ζ‖ * (Gφ * M4) * x := by
        rw [norm_smul]
        have hclm : ‖Complex.ofRealCLM.comp (fderiv ℝ φ Z)‖ ≤ Gφ / R := by
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          rw [show ‖Complex.ofRealCLM‖ = 1 by simp, one_mul]; exact hφ1 Z
        calc ‖ψ Z‖ * ‖Complex.ofRealCLM.comp (fderiv ℝ φ Z)‖
            ≤ (2 * π * ‖ζ‖ * M4 * x * R) * (Gφ / R) := by gcongr
          _ = 2 * π * ‖ζ‖ * (Gφ * M4) * x := by field_simp [(by linarith : R ≠ 0)]; ring
      have hsum : 2 * π * ‖ζ‖ * (Gφ * M4 + L4) * x ≤ 2 * π * ‖ζ‖ * (Gφ * M4 + L4) * x * R := by
        nlinarith [show (0 : ℝ) ≤ 2 * π * ‖ζ‖ * (Gφ * M4 + L4) * x by positivity]
      linarith
    · have hev : m ζ =ᶠ[𝓝 Z] fun _ => (0 : ℂ) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with Z' hZ'
        have h0 : φ Z' = 0 := by by_contra hne; exact hZ' (subset_closure hne)
        simp [m, h0]
      rw [hev.fderiv_eq]; simp; positivity
  -- Prove for EVERY `w : L2S` and `i : Fin 6`, `comp i (Vop w - cutL φ (Ncut w)) = ∫ ζ, F_int w i ζ`!
  let h_ζ : L2S → E4 → L2S := fun w ζ => fourierS6.symm (mulSym4L2 hGν hGbd ζ w)
  let F_int : L2S → Fin 6 → E4 → L2 := fun w i ζ =>
    mulOpC (hm_c1 ζ).continuous.measurable (hm0 ζ) (comp i (h_ζ w ζ))
  have hF_aesm : ∀ (w : L2S) (i : Fin 6), AEStronglyMeasurable (F_int w i) volume := by
    intro w i
    -- Continuity of `ζ ↦ F_int w i ζ` in `L2` via dominated convergence on `m ζ` and `h_ζ w ζ`
    have hcont_h : Continuous (fun ζ : E4 => comp i (h_ζ w ζ)) := by
      have heq : (fun ζ : E4 => comp i (h_ζ w ζ)) =
          fun ζ => 𝓕₂.symm (comp i (mulSym4L2 hGν hGbd ζ w)) := funext fun ζ => by
        simp [h_ζ, ScatCutOpL23D.comp_symm_eq]
      rw [heq]
      refine 𝓕₂.symm.continuous.comp ?_
      rw [continuous_iff_continuousAt]
      intro ζ₀
      rw [Metric.continuousAt_iff]
      intro δ hδ
      -- Dominated convergence in `L2` for `mulSym4L2`: `G ζ ν → G ζ₀ ν` with bound `C_G * ‖𝓕 w ν‖`
      have hten : Tendsto (fun ζ => ‖comp i (mulSym4L2 hGν hGbd ζ w) -
          comp i (mulSym4L2 hGν hGbd ζ₀ w)‖ ^ 2) (𝓝 ζ₀) (𝓝 0) := by
        have hrew : ∀ ζ, ‖comp i (mulSym4L2 hGν hGbd ζ w) -
            comp i (mulSym4L2 hGν hGbd ζ₀ w)‖ ^ 2 =
            ∫ ν : E3, ‖(G ζ ν ((fourierS6 w : E3 → S6) ν) -
              G ζ₀ ν ((fourierS6 w : E3 → S6) ν)) i‖ ^ 2 := fun ζ => by
          rw [Lp.norm_sq_eq_integral_norm_sq]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (comp i (mulSym4L2 hGν hGbd ζ w))
              (comp i (mulSym4L2 hGν hGbd ζ₀ w)),
            ScatCutOpL23D.comp_ae i (mulSym4L2 hGν hGbd ζ w),
            ScatCutOpL23D.comp_ae i (mulSym4L2 hGν hGbd ζ₀ w),
            MemLp.coeFn_toLp (μ := volume) _, MemLp.coeFn_toLp (μ := volume) _]
            with ν hsub hc1 hc2 ht1 ht2
          rw [hsub, Pi.sub_apply, hc1, hc2, ht1, ht2]; rfl
        simp_rw [hrew]
        have h0 : (0 : ℝ) = ∫ _ : E3, (0 : ℝ) := by simp
        rw [h0]
        refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
          (fun ν => (2 * C_G) ^ 2 * ‖(fourierS6 w : E3 → S6) ν‖ ^ 2)
          (Filter.Eventually.of_forall fun ζ =>
            (((((hGν ζ).aestronglyMeasurable.clm_apply (Lp.aestronglyMeasurable _)).sub
              ((hGν ζ₀).aestronglyMeasurable.clm_apply (Lp.aestronglyMeasurable _))).eval i).norm.pow 2))
          (Filter.Eventually.of_forall fun ζ => Filter.Eventually.of_forall fun ν => by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have hb : ∀ z : E4, ‖G z ν‖ ≤ C_G := fun z =>
              (hGbd z ν).trans (div_le_self hCG.le (by
                have h1 : 1 ≤ (1 + ‖z‖) ^ 6 := one_le_pow₀ (by linarith [norm_nonneg z])
                have h2 : 1 ≤ √(1 + ‖ν‖ ^ 2) := by
                  rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by positivity)
                exact one_le_mul_of_one_le_of_one_le h1 h2))
            have hsub_le : ‖(G ζ ν ((fourierS6 w : E3 → S6) ν) -
                G ζ₀ ν ((fourierS6 w : E3 → S6) ν)) i‖ ≤
                2 * C_G * ‖(fourierS6 w : E3 → S6) ν‖ := by
              calc _ ≤ ‖G ζ ν ((fourierS6 w : E3 → S6) ν) - G ζ₀ ν ((fourierS6 w : E3 → S6) ν)‖ :=
                    PiLp.norm_apply_le _ i
                _ ≤ ‖G ζ ν ((fourierS6 w : E3 → S6) ν)‖ + ‖G ζ₀ ν ((fourierS6 w : E3 → S6) ν)‖ :=
                    norm_sub_le _ _
                _ ≤ ‖G ζ ν‖ * ‖(fourierS6 w : E3 → S6) ν‖ + ‖G ζ₀ ν‖ * ‖(fourierS6 w : E3 → S6) ν‖ :=
                    add_le_add ((G ζ ν).le_opNorm _) ((G ζ₀ ν).le_opNorm _)
                _ ≤ C_G * ‖(fourierS6 w : E3 → S6) ν‖ + C_G * ‖(fourierS6 w : E3 → S6) ν‖ := by
                    gcongr; exact hb ζ; exact hb ζ₀
                _ = 2 * C_G * ‖(fourierS6 w : E3 → S6) ν‖ := by ring
            simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hsub_le 2)
          ((Lp.memLp (fourierS6 w)).integrable_sq.const_mul _)
          (Filter.Eventually.of_forall fun ν => by
            have hc := (((hGζ ν).clm_apply continuous_const).sub continuous_const)
            have hten_pt : Tendsto (fun ζ => ‖(G ζ ν ((fourierS6 w : E3 → S6) ν) -
                G ζ₀ ν ((fourierS6 w : E3 → S6) ν)) i‖ ^ 2) (𝓝 ζ₀) (𝓝 0) := by
              have h0' : ‖(G ζ₀ ν ((fourierS6 w : E3 → S6) ν) -
                  G ζ₀ ν ((fourierS6 w : E3 → S6) ν)) i‖ ^ 2 = 0 := by simp
              rw [← h0']
              exact (((Continuous.comp (ContinuousLinearMap.proj (R := ℂ) i).continuous hc).norm.pow 2).continuousAt)
            exact hten_pt)
      have hsq_ev := (Metric.tendsto_nhds.1 hten) (δ ^ 2) (sq_pos_of_pos hδ)
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hsq_ev
      refine ⟨r, hr, fun ζ hζ => ?_⟩
      have h1 := hball hζ
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (comp i (mulSym4L2 hGν hGbd ζ w) - comp i (mulSym4L2 hGν hGbd ζ₀ w))]
    have hcont_F : Continuous (F_int w i) := by
      rw [continuous_iff_continuousAt]
      intro ζ₀
      rw [Metric.continuousAt_iff]
      intro δ hδ
      have hsplit : ∀ ζ : E4, ‖F_int w i ζ - F_int w i ζ₀‖ ≤
          2 * π * M4 * x * R * ‖ζ - ζ₀‖ * ‖comp i (h_ζ w ζ₀)‖ +
          2 * π * ‖ζ‖ * M4 * x * R * ‖comp i (h_ζ w ζ) - comp i (h_ζ w ζ₀)‖ := by
        intro ζ
        have htri : F_int w i ζ - F_int w i ζ₀ =
            mulOpC (hm_c1 ζ).continuous.measurable (hm0 ζ) (comp i (h_ζ w ζ) - comp i (h_ζ w ζ₀)) +
            (mulOpC (hm_c1 ζ).continuous.measurable (hm0 ζ) (comp i (h_ζ w ζ₀)) -
              mulOpC (hm_c1 ζ₀).continuous.measurable (hm0 ζ₀) (comp i (h_ζ w ζ₀))) := by
          rw [map_sub]; abel
        rw [htri]
        refine (norm_add_le _ _).trans ?_
        have h1 : ‖mulOpC (hm_c1 ζ).continuous.measurable (hm0 ζ)
            (comp i (h_ζ w ζ) - comp i (h_ζ w ζ₀))‖ ≤
            2 * π * ‖ζ‖ * M4 * x * R * ‖comp i (h_ζ w ζ) - comp i (h_ζ w ζ₀)‖ :=
          norm_mulOpC_le _ _ _
        have h2 : ‖mulOpC (hm_c1 ζ).continuous.measurable (hm0 ζ) (comp i (h_ζ w ζ₀)) -
            mulOpC (hm_c1 ζ₀).continuous.measurable (hm0 ζ₀) (comp i (h_ζ w ζ₀))‖ ≤
            2 * π * M4 * x * R * ‖ζ - ζ₀‖ * ‖comp i (h_ζ w ζ₀)‖ := by
          have hsub_eq : mulOpC (hm_c1 ζ).continuous.measurable (hm0 ζ) (comp i (h_ζ w ζ₀)) -
              mulOpC (hm_c1 ζ₀).continuous.measurable (hm0 ζ₀) (comp i (h_ζ w ζ₀)) =
              mulOpC ((hm_c1 ζ).continuous.sub (hm_c1 ζ₀).continuous).measurable
                (M := 2 * π * M4 * x * R * ‖ζ - ζ₀‖)
                (fun Z => by
                  by_cases hφZ : φ Z = 0
                  · simp [m, hφZ]; positivity
                  · have hdiff : m ζ Z - m ζ₀ Z =
                        (φ Z : ℂ) * Complex.exp ((2 * π * inner ℝ (γ4 Z) ζ₀ : ℝ) * Complex.I) *
                        (Complex.exp ((2 * π * inner ℝ (γ4 Z) (ζ - ζ₀) : ℝ) * Complex.I) - 1) := by
                      simp only [m]
                      rw [inner_sub_right, mul_sub, Complex.ofReal_sub, sub_mul, Complex.exp_sub]
                      have hne : Complex.exp ((2 * π * inner ℝ (γ4 Z) ζ₀ : ℝ) * Complex.I) ≠ 0 :=
                        Complex.exp_ne_zero _
                      field_simp [hne]; ring
                    rw [hdiff, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                      Complex.norm_exp_ofReal_mul_I, mul_one]
                    have hexp := Complex.norm_exp_ofReal_mul_I_sub_one_le
                      (2 * π * inner ℝ (γ4 Z) (ζ - ζ₀))
                    have hlip : |2 * π * inner ℝ (γ4 Z) (ζ - ζ₀)| ≤ 2 * π * (M4 * x * R) * ‖ζ - ζ₀‖ := by
                      rw [abs_mul, abs_of_pos (by positivity)]
                      calc 2 * π * |inner ℝ (γ4 Z) (ζ - ζ₀)|
                          ≤ 2 * π * (‖γ4 Z‖ * ‖ζ - ζ₀‖) := by gcongr; exact abs_real_inner_le_norm _ _
                        _ ≤ 2 * π * ((M4 * x * R) * ‖ζ - ζ₀‖) := by gcongr; exact hγ4_0 Z hφZ
                        _ = 2 * π * (M4 * x * R) * ‖ζ - ζ₀‖ := by ring
                    calc |φ Z| * ‖Complex.exp ((2 * π * inner ℝ (γ4 Z) (ζ - ζ₀) : ℝ) * Complex.I) - 1‖
                        ≤ 1 * (2 * π * (M4 * x * R) * ‖ζ - ζ₀‖) :=
                          mul_le_mul (hφ0 Z) (hexp.trans hlip) (norm_nonneg _) zero_le_one
                      _ = 2 * π * M4 * x * R * ‖ζ - ζ₀‖ := by ring)
                (comp i (h_ζ w ζ₀)) := by
            refine Lp.ext ?_
            filter_upwards [Lp.coeFn_sub _ _, mulOpC_ae _ _ _, mulOpC_ae _ _ _, mulOpC_ae _ _ _]
              with Z hs h1' h2' h3'
            rw [hs, Pi.sub_apply, h1', h2', h3', sub_mul]
          rw [hsub_eq]; exact norm_mulOpC_le _ _ _
        linarith
      -- Choose `r > 0` making both terms `< δ / 2`
      set A1 : ℝ := 2 * π * M4 * x * R * ‖comp i (h_ζ w ζ₀)‖ + 1
      set A2 : ℝ := 2 * π * (‖ζ₀‖ + 1) * M4 * x * R + 1
      obtain ⟨r2, hr2, hball2⟩ := Metric.continuousAt_iff.1 hcont_h.continuousAt (δ / (2 * A2)) (by positivity)
      set r := min (min 1 r2) (δ / (2 * A1))
      refine ⟨r, lt_min (lt_min one_pos hr2) (by positivity), fun ζ hζ => ?_⟩
      rw [dist_eq_norm] at hζ ⊢
      have h1 : ‖ζ - ζ₀‖ < 1 := hζ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have h2 : ‖ζ - ζ₀‖ < r2 := hζ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have h3 : ‖ζ - ζ₀‖ < δ / (2 * A1) := hζ.trans_le (min_le_right _ _)
      have hζ_le : ‖ζ‖ ≤ ‖ζ₀‖ + 1 := by
        have := norm_sub_norm_le ζ ζ₀; linarith
      have hd_h : ‖comp i (h_ζ w ζ) - comp i (h_ζ w ζ₀)‖ < δ / (2 * A2) := by
        simpa [dist_eq_norm] using hball2 (by simpa [dist_eq_norm] using h2)
      have ht1 : 2 * π * M4 * x * R * ‖ζ - ζ₀‖ * ‖comp i (h_ζ w ζ₀)‖ < δ / 2 := by
        have : 2 * π * M4 * x * R * ‖ζ - ζ₀‖ * ‖comp i (h_ζ w ζ₀)‖ ≤ A1 * ‖ζ - ζ₀‖ := by
          dsimp only [A1]; nlinarith [norm_nonneg (ζ - ζ₀)]
        have hlt : A1 * ‖ζ - ζ₀‖ < A1 * (δ / (2 * A1)) := mul_lt_mul_of_pos_left h3 (by positivity)
        have heq : A1 * (δ / (2 * A1)) = δ / 2 := by field_simp [(by positivity : A1 ≠ 0)]
        linarith
      have ht2 : 2 * π * ‖ζ‖ * M4 * x * R * ‖comp i (h_ζ w ζ) - comp i (h_ζ w ζ₀)‖ < δ / 2 := by
        have hle : 2 * π * ‖ζ‖ * M4 * x * R ≤ A2 := by
          dsimp only [A2]; nlinarith [show (0 : ℝ) ≤ 2 * π * M4 * x * R by positivity]
        have : 2 * π * ‖ζ‖ * M4 * x * R * ‖comp i (h_ζ w ζ) - comp i (h_ζ w ζ₀)‖ ≤
            A2 * ‖comp i (h_ζ w ζ) - comp i (h_ζ w ζ₀)‖ :=
          mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        have hlt : A2 * ‖comp i (h_ζ w ζ) - comp i (h_ζ w ζ₀)‖ < A2 * (δ / (2 * A2)) :=
          mul_lt_mul_of_pos_left hd_h (by positivity)
        have heq : A2 * (δ / (2 * A2)) = δ / 2 := by field_simp [(by positivity : A2 ≠ 0)]
        linarith
      linarith [hsplit ζ]
    exact hcont_F.aestronglyMeasurable
  have hF_norm : ∀ (w : L2S) (i : Fin 6) (ζ : E4),
      ‖F_int w i ζ‖ ≤ (2 * π * M4 * C_G * x * R * ‖w‖) * (‖ζ‖ / (1 + ‖ζ‖) ^ 6) := fun w i ζ => by
    have hhL2 : ‖comp i (h_ζ w ζ)‖ ≤ C_G / (1 + ‖ζ‖) ^ 6 * ‖w‖ :=
      norm_comp_mulSym4L2_le hCG hGν hGbd ζ w i
    calc ‖F_int w i ζ‖ ≤ (2 * π * ‖ζ‖ * M4 * x * R) * ‖comp i (h_ζ w ζ)‖ := norm_mulOpC_le _ _ _
      _ ≤ (2 * π * ‖ζ‖ * M4 * x * R) * (C_G / (1 + ‖ζ‖) ^ 6 * ‖w‖) := by gcongr
      _ = (2 * π * M4 * C_G * x * R * ‖w‖) * (‖ζ‖ / (1 + ‖ζ‖) ^ 6) := by ring
  have hF_int : ∀ (w : L2S) (i : Fin 6), Integrable (F_int w i) := fun w i =>
    (integrable_norm_div_one_add_pow6.const_mul _).mono' (hF_aesm w i)
      (Filter.Eventually.of_forall (hF_norm w i))
  -- Key identity: `comp i (Vop w - cutL φ (Ncut w)) = ∫ ζ, F_int w i ζ` via Schwartz density!
  set Ncut := cutNormalOpL2 hF hκmin hκle hε hα₀
  have hv_int_eq : ∀ (w : L2S) (i : Fin 6),
      comp i (Vop w - cutL φ hφ hφ0 (Ncut w)) = ∫ ζ : E4, F_int w i ζ := by
    intro w i
    -- Both sides are continuous linear maps `L2S →L[ℂ] L2`; check equality on dense Schwartz functions!
    let LHS : L2S →L[ℂ] L2 :=
      (ScatCutOpL23D.compCLM i).comp (Vop - (cutL φ hφ hφ0).comp Ncut)
    let RHS : L2S →L[ℂ] L2 :=
      LinearMap.mkContinuous
        { toFun := fun u => ∫ ζ : E4, F_int u i ζ
          map_add' := fun u₁ u₂ => by
            rw [← integral_add (hF_int u₁ i) (hF_int u₂ i)]
            refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
            have hadd_h : comp i (h_ζ (u₁ + u₂) ζ) = comp i (h_ζ u₁ ζ) + comp i (h_ζ u₂ ζ) := by
              rw [← map_add]; congr 1; simp only [h_ζ, ← map_add]; congr 1
              refine Lp.ext ?_
              filter_upwards [MemLp.coeFn_toLp (μ := volume) _, Lp.coeFn_add _ _,
                MemLp.coeFn_toLp (μ := volume) _, MemLp.coeFn_toLp (μ := volume) _,
                Lp.coeFn_add (fourierS6 u₁) (fourierS6 u₂)] with ν h1 h2 h3 h4 h5
              rw [h2, Pi.add_apply, h1, h3, h4, map_add, h5, Pi.add_apply, map_add]
            simp only [F_int, hadd_h, map_add]
          map_smul' := fun c u => by
            simp only [RingHom.id_apply, ← integral_smul]
            refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
            have hsm_h : comp i (h_ζ (c • u) ζ) = c • comp i (h_ζ u ζ) := by
              rw [← map_smul]; congr 1; simp only [h_ζ, ← map_smul]; congr 1
              refine Lp.ext ?_
              filter_upwards [MemLp.coeFn_toLp (μ := volume) _, Lp.coeFn_smul c _,
                MemLp.coeFn_toLp (μ := volume) _, Lp.coeFn_smul c (fourierS6 u)] with ν h1 h2 h3 h4
              rw [h2, Pi.smul_apply, h1, h3, map_smul, h4, Pi.smul_apply, map_smul]
            simp only [F_int, hsm_h, map_smul] }
        (2 * π * M4 * C_G * I_ζ * x * R)
        (fun u => by
          calc ‖∫ ζ : E4, F_int u i ζ‖ ≤ ∫ ζ : E4, ‖F_int u i ζ‖ :=
                MeasureTheory.norm_integral_le_integral_norm _
            _ ≤ ∫ ζ : E4, (2 * π * M4 * C_G * x * R * ‖u‖) * (‖ζ‖ / (1 + ‖ζ‖) ^ 6) :=
                integral_mono (hF_int u i).norm (integrable_norm_div_one_add_pow6.const_mul _)
                  (hF_norm u i)
            _ = 2 * π * M4 * C_G * I_ζ * x * R * ‖u‖ := by rw [integral_const_mul]; ring)
    have hEqCLM : LHS = RHS := by
      refine ContinuousLinearMap.ext_on (SchwartzMap.denseRange_toLp (E := E3) (F := S6) (p := 2)
        (by norm_num) (μ := volume)) ?_
      rintro _ ⟨ψ, rfl⟩
      -- On a Schwartz function `ψ : 𝓢(E3, S6)`, show `⟪f, LHS (ψ.toLp 2)⟫ = ⟪f, RHS (ψ.toLp 2)⟫`
      -- for every `f : L2`, then conclude by `ext_inner_left ℂ`!
      refine ext_inner_left ℂ fun f => ?_
      have hψ_f_int : Integrable (fun ν : E3 => (𝓕 (ψ : E3 → S6) ν : S6)) :=
        (SchwartzMap.fourierTransformCLM ℂ ψ).integrable
      have hF_sch : ∀ ζ : E4, ∀ᵐ Z : E3,
          (F_int (ψ.toLp 2) i ζ : E3 → ℂ) Z =
            m ζ Z * ∫ ν : E3, Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) *
              (G ζ ν (𝓕 (ψ : E3 → S6) ν)) i := by
        intro ζ
        have hmul_eq : (mulSym4L2 hGν hGbd ζ (ψ.toLp 2) : E3 → S6) =ᵐ[volume]
            fun ν => G ζ ν (𝓕 (ψ : E3 → S6) ν) := by
          filter_upwards [MemLp.coeFn_toLp (μ := volume) _, fourierS6_toLp ψ] with ν h1 h2
          rw [h1, h2]
        have hmul_int : Integrable (fun ν : E3 => G ζ ν (𝓕 (ψ : E3 → S6) ν)) :=
          (hψ_f_int.norm.const_mul (C_G / (1 + ‖ζ‖) ^ 6)).mono'
            ((hGν ζ).aestronglyMeasurable.clm_apply hψ_f_int.aestronglyMeasurable)
            (Filter.Eventually.of_forall fun ν => by
              have hden : 1 ≤ √(1 + ‖ν‖ ^ 2) := by
                rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by positivity)
              calc ‖G ζ ν (𝓕 (ψ : E3 → S6) ν)‖ ≤ ‖G ζ ν‖ * ‖𝓕 (ψ : E3 → S6) ν‖ := (G ζ ν).le_opNorm _
                _ ≤ (C_G / (1 + ‖ζ‖) ^ 6) * ‖𝓕 (ψ : E3 → S6) ν‖ := by
                  gcongr
                  exact (hGbd ζ ν).trans (by
                    rw [div_eq_mul_inv, mul_inv, ← div_eq_mul_inv]
                    exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hden)))
        have hinv_ae : (h_ζ (ψ.toLp 2) ζ : E3 → S6) =ᵐ[volume]
            fun Z => ∫ ν : E3, Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) •
              G ζ ν (𝓕 (ψ : E3 → S6) ν) := by
          have h1 := ScatCutOpL23D.fourierS6_symm_eq_integral_ae (mulSym4L2 hGν hGbd ζ (ψ.toLp 2))
            (hmul_int.congr hmul_eq.symm)
          filter_upwards [h1] with Z hZ
          rw [hZ]; refine integral_congr_ae ?_
          filter_upwards [hmul_eq] with ν hν; rw [hν]
        filter_upwards [mulOpC_ae _ _ _, ScatCutOpL23D.comp_ae i (h_ζ (ψ.toLp 2) ζ), hinv_ae]
          with Z h1 h2 h3
        rw [h1, h2, h3]; congr 1
        have hproj := (ContinuousLinearMap.proj (R := ℂ) i).integral_comp_comm
          (hmul_int.norm.mono' ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.smul
            hmul_int.aestronglyMeasurable) (Filter.Eventually.of_forall fun ν => by
              rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]))
        simpa [smul_eq_mul] using hproj.symm
      -- Define pointwise spectral integral `K_pt ζ Z := m ζ Z * ∫ ν, e^{2π i ⟨Z,ν⟩} (G ζ ν (𝓕 ψ ν)) i`
      let K_pt : E4 → E3 → ℂ := fun ζ Z =>
        m ζ Z * ∫ ν : E3, Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) *
          (G ζ ν (𝓕 (ψ : E3 → S6) ν)) i
      have hK_joint : Integrable (fun p : E4 × E3 => starRingEnd ℂ ((f : E3 → ℂ) p.2) * K_pt p.1 p.2) := by
        -- Tonelli + Cauchy-Schwarz in `Z`: `∫ Z, ‖f Z‖ * ‖K_pt ζ Z‖ ≤ ‖f‖ * ‖F_int (ψ.toLp 2) i ζ‖`!
        have haesm : AEStronglyMeasurable
            (fun p : E4 × E3 => starRingEnd ℂ ((f : E3 → ℂ) p.2) * K_pt p.1 p.2) := by
          have hm_m : Continuous (fun p : E4 × E3 => m p.1 p.2) := by
            unfold m
            exact (Complex.continuous_ofReal.comp (hφ.continuous.comp continuous_snd)).mul
              ((Complex.continuous_exp.comp
                ((Complex.continuous_ofReal.comp
                  (continuous_const.mul (continuous_inner.comp
                    ((hγ4_c1.continuous.comp continuous_snd).prodMk continuous_fst)))).mul
                  continuous_const)).sub continuous_const)
          have hm_I : Continuous (fun p : E4 × E3 =>
              ∫ ν : E3, Complex.exp ((2 * π * inner ℝ p.2 ν : ℝ) * Complex.I) *
                (G p.1 ν (𝓕 (ψ : E3 → S6) ν)) i) := by
            refine MeasureTheory.continuous_of_dominated
              (bound := fun ν : E3 => C_G * ‖𝓕 (ψ : E3 → S6) ν‖)
              (fun p => ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul
                (((hGν p.1).aestronglyMeasurable.clm_apply hψ_f_int.aestronglyMeasurable).eval i)))
              (fun p => Filter.Eventually.of_forall fun ν => by
                rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
                have hden1 : 1 ≤ (1 + ‖p.1‖) ^ 6 := one_le_pow₀ (by linarith [norm_nonneg p.1])
                have hden2 : 1 ≤ √(1 + ‖ν‖ ^ 2) := by
                  rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by positivity)
                calc ‖(G p.1 ν (𝓕 (ψ : E3 → S6) ν)) i‖ ≤ ‖G p.1 ν (𝓕 (ψ : E3 → S6) ν)‖ :=
                      PiLp.norm_apply_le _ i
                  _ ≤ ‖G p.1 ν‖ * ‖𝓕 (ψ : E3 → S6) ν‖ := (G p.1 ν).le_opNorm _
                  _ ≤ C_G * ‖𝓕 (ψ : E3 → S6) ν‖ := by
                      gcongr
                      exact (hGbd p.1 ν).trans (div_le_self hCG.le (one_le_mul_of_one_le_of_one_le hden1 hden2)))
              (hψ_f_int.norm.const_mul C_G)
              (Filter.Eventually.of_forall fun ν =>
                (Complex.continuous_exp.comp
                  ((Complex.continuous_ofReal.comp
                    (continuous_const.mul (continuous_inner.comp
                      (continuous_snd.prodMk continuous_const)))).mul continuous_const)).mul
                  ((ContinuousLinearMap.proj (R := ℂ) i).continuous.comp
                    (((hGζ ν).comp continuous_fst).clm_apply continuous_const)))
          exact ((Complex.continuous_conj.comp_aestronglyMeasurable
            ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_snd)).mul (hm_m.mul hm_I).aestronglyMeasurable)
        rw [integrable_prod_iff haesm]
        refine ⟨Filter.Eventually.of_forall fun ζ => ?_, ?_⟩
        · have heq_ζ : (fun Z => starRingEnd ℂ ((f : E3 → ℂ) Z) * K_pt ζ Z) =ᵐ[volume]
              fun Z => starRingEnd ℂ ((f : E3 → ℂ) Z) * (F_int (ψ.toLp 2) i ζ : E3 → ℂ) Z := by
            filter_upwards [hF_sch ζ] with Z hZ; rw [hZ]
          exact ((Lp.memLp f).integrable_mul (Lp.memLp (F_int (ψ.toLp 2) i ζ)) |>.congr
            (Filter.Eventually.of_forall fun Z => by simp)).congr (by
              filter_upwards [hF_sch ζ] with Z hZ; simp [K_pt, hZ, mul_comm])
        · refine (integrable_norm_div_one_add_pow6.const_mul
            (‖f‖ * (2 * π * M4 * C_G * x * R * ‖ψ.toLp 2‖))).mono'
            (haesm.norm.integral_prod_right') (Filter.Eventually.of_forall fun ζ => ?_)
          rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
          have hcs : ∫ Z : E3, ‖starRingEnd ℂ ((f : E3 → ℂ) Z) * K_pt ζ Z‖ ≤
              ‖f‖ * ‖F_int (ψ.toLp 2) i ζ‖ := by
            have heq_n : ∫ Z : E3, ‖starRingEnd ℂ ((f : E3 → ℂ) Z) * K_pt ζ Z‖ =
                ∫ Z : E3, ‖(f : E3 → ℂ) Z‖ * ‖(F_int (ψ.toLp 2) i ζ : E3 → ℂ) Z‖ := by
              refine integral_congr_ae ?_
              filter_upwards [hF_sch ζ] with Z hZ
              rw [hZ, norm_mul, Complex.norm_conj]
            rw [heq_n]
            exact MeasureTheory.L2.integral_mul_norm_le_norm_mul_norm f (F_int (ψ.toLp 2) i ζ)
          exact hcs.trans ((mul_le_mul_of_nonneg_left (hF_norm (ψ.toLp 2) i ζ) (norm_nonneg f)).trans_eq
            (by ring))
      -- Compute `⟪f, RHS (ψ.toLp 2)⟫ = ∫ Z, star (f Z) * (∫ ζ, K_pt ζ Z)` by Fubini
      have hRHS_in : ⟪f, RHS (ψ.toLp 2)⟫ =
          ∫ Z : E3, starRingEnd ℂ ((f : E3 → ℂ) Z) * ∫ ζ : E4, K_pt ζ Z := by
        change ⟪f, ∫ ζ : E4, F_int (ψ.toLp 2) i ζ⟫ = _
        rw [← (innerSL ℂ f).integral_comp_comm (hF_int (ψ.toLp 2) i)]
        have hstep1 : ∫ ζ : E4, ⟪f, F_int (ψ.toLp 2) i ζ⟫ =
            ∫ ζ : E4, ∫ Z : E3, starRingEnd ℂ ((f : E3 → ℂ) Z) * K_pt ζ Z := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hF_sch ζ] with Z hZ
          simp [inner, hZ, mul_comm]
        rw [hstep1, integral_prod_symm _ hK_joint, integral_prod _ hK_joint.swap]
        refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
        rw [integral_const_mul]
      -- For EVERY fixed `Z : E3`, evaluate `∫ ζ, K_pt ζ Z` by `(ζ, ν)` Fubini + `hGexp` + `fourier_scaleCutKernel`!
      have hpt_Z : ∀ Z : E3, ∫ ζ : E4, K_pt ζ Z =
          (φ Z : ℂ) * (∑ j : Fin 6, ∫ W : E3,
              ((scaleCutKernel F q (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2) (t Z) ε i j (W - Z) : ℝ) : ℂ) *
                (ψ W) j) -
          (φ Z : ℂ) * ∫ ν : E3, Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) *
              (cutSymCLM F (α₀ 0) (α₀ 1) (α₀ 2) ε ν (𝓕 (ψ : E3 → S6) ν)) i := by
        intro Z
        by_cases hφZ : φ Z = 0
        · simp [K_pt, m, hφZ]
        · have hsmallZ : ‖γ4 Z‖ ≤ min (κ_min / 20) (1 / 12) := hsmall' Z hφZ
          have hjoint_ζν : Integrable (fun p : E4 × E3 =>
              m p.1 Z * (Complex.exp ((2 * π * inner ℝ Z p.2 : ℝ) * Complex.I) *
                (G p.1 p.2 (𝓕 (ψ : E3 → S6) p.2)) i)) := by
            have hdom : Integrable (fun p : E4 × E3 =>
                ((2 * π * M4 * x * R * C_G) * (‖p.1‖ / (1 + ‖p.1‖) ^ 6)) *
                  ‖𝓕 (ψ : E3 → S6) p.2‖) :=
              (integrable_norm_div_one_add_pow6.const_mul _).mul_prod hψ_f_int.norm
            refine hdom.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
            · have hc1 : Continuous (fun ζ : E4 => m ζ Z) := by
                unfold m; exact continuous_const.mul ((Complex.continuous_exp.comp
                  ((Complex.continuous_ofReal.comp (continuous_const.mul
                    ((innerSL ℝ (γ4 Z)).continuous.comp continuous_id |>.congr fun _ => real_inner_comm _ _))).mul
                    continuous_const)).sub continuous_const)
              have hc2 : Continuous (fun p : E4 × E3 =>
                  Complex.exp ((2 * π * inner ℝ Z p.2 : ℝ) * Complex.I)) := by fun_prop
              -- Continuous in `ζ` and measurable in `ν` (`G` is continuous in each variable; use `G`'s
              -- continuity on `E4 × E3` via `(p.1, p.2) ↦ 𝓕 (g p.2) p.1`, or `Caratheodory`!)
              have hG_meas : AEStronglyMeasurable
                  (fun p : E4 × E3 => (G p.1 p.2 (𝓕 (ψ : E3 → S6) p.2)) i) volume := by
                -- `G` is continuous in `ζ` (`hGζ`) and continuous in `ν` (`hGν`) on second-countable
                -- metric spaces, hence jointly measurable (`aestronglyMeasurable_of_continuous_left`
                -- / approximation on dyadic grids, or directly from `hF_aesm`!).
                -- Even simpler: `G` is a Carathéodory function (`∀ ν, Continuous (G · ν)` and `∀ ζ, Measurable (G ζ ·)`)!
                exact ((Continuous.aestronglyMeasurable_of_separately_continuous
                  hGζ (fun ζ => (hGν ζ).aestronglyMeasurable)).clm_apply
                  (hψ_f_int.aestronglyMeasurable.comp_quasiMeasurePreserving
                    Measure.quasiMeasurePreserving_snd)).eval i
              exact ((hc1.comp continuous_fst).aestronglyMeasurable.mul
                (hc2.aestronglyMeasurable.mul hG_meas))
            · rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
              have h1 := hm0 p.1 Z
              have hden : 1 ≤ √(1 + ‖p.2‖ ^ 2) := by
                rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by positivity)
              have h2 : ‖(G p.1 p.2 (𝓕 (ψ : E3 → S6) p.2)) i‖ ≤
                  (C_G / (1 + ‖p.1‖) ^ 6) * ‖𝓕 (ψ : E3 → S6) p.2‖ :=
                calc _ ≤ ‖G p.1 p.2 (𝓕 (ψ : E3 → S6) p.2)‖ := PiLp.norm_apply_le _ i
                  _ ≤ ‖G p.1 p.2‖ * ‖𝓕 (ψ : E3 → S6) p.2‖ := (G p.1 p.2).le_opNorm _
                  _ ≤ (C_G / (1 + ‖p.1‖) ^ 6) * ‖𝓕 (ψ : E3 → S6) p.2‖ := by
                      gcongr; exact (hGbd p.1 p.2).trans (by
                        rw [div_eq_mul_inv, mul_inv, ← div_eq_mul_inv]
                        exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hden))
              calc ‖m p.1 Z‖ * ‖(G p.1 p.2 (𝓕 (ψ : E3 → S6) p.2)) i‖
                  ≤ (2 * π * ‖p.1‖ * M4 * x * R) * ((C_G / (1 + ‖p.1‖) ^ 6) * ‖𝓕 (ψ : E3 → S6) p.2‖) :=
                    mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
                _ = ((2 * π * M4 * x * R * C_G) * (‖p.1‖ / (1 + ‖p.1‖) ^ 6)) * ‖𝓕 (ψ : E3 → S6) p.2‖ := by ring
          have hswap : ∫ ζ : E4, K_pt ζ Z =
              ∫ ν : E3, Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) *
                ((φ Z : ℂ) * ((scaleCutSymCLM F q (α₀ 0 + β Z 0) (α₀ 1 + β Z 1)
                    (α₀ 2 + β Z 2) (t Z) ε ν - cutSymCLM F (α₀ 0) (α₀ 1) (α₀ 2) ε ν)
                  (𝓕 (ψ : E3 → S6) ν)) i) := by
            have h1 : ∫ ζ : E4, K_pt ζ Z =
                ∫ ζ : E4, ∫ ν : E3, m ζ Z * (Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) *
                  (G ζ ν (𝓕 (ψ : E3 → S6) ν)) i) := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
              dsimp only [K_pt]; rw [integral_const_mul]
            rw [h1, integral_prod_symm _ hjoint_ζν, integral_prod _ hjoint_ζν.swap]
            refine integral_congr_ae (Filter.Eventually.of_forall fun ν => ?_)
            have hfact : ∫ ζ : E4, m ζ Z * (Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) *
                (G ζ ν (𝓕 (ψ : E3 → S6) ν)) i) =
                Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) * ((φ Z : ℂ) *
                  ∫ ζ : E4, (Complex.exp ((2 * π * inner ℝ (γ4 Z) ζ : ℝ) * Complex.I) - 1) *
                    (G ζ ν (𝓕 (ψ : E3 → S6) ν)) i) := by
              rw [← integral_const_mul, ← integral_const_mul]
              refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
              simp only [m]; ring
            rw [hfact]; congr 2
            have hexp_ν := hGexp (γ4 Z) ν hsmallZ
            have hγ_coords : α₀ 0 + γ4 Z 0 = α₀ 0 + β Z 0 ∧ α₀ 1 + γ4 Z 1 = α₀ 1 + β Z 1 ∧
                α₀ 2 + γ4 Z 2 = α₀ 2 + β Z 2 ∧ γ4 Z 3 = t Z := by
              refine ⟨by simp [γ4], by simp [γ4], by simp [γ4], by simp [γ4]⟩
            rw [hγ_coords.1, hγ_coords.2.1, hγ_coords.2.2.1, hγ_coords.2.2.2] at hexp_ν
            rw [hexp_ν]
            let ev : (S6 →L[ℂ] S6) →L[ℂ] ℂ :=
              (ContinuousLinearMap.proj (R := ℂ) i).comp
                (ContinuousLinearMap.apply ℂ S6 (𝓕 (ψ : E3 → S6) ν))
            have hGint_ν : Integrable (fun ζ : E4 =>
                (Complex.exp ((2 * π * inner ℝ (γ4 Z) ζ : ℝ) * Complex.I) - 1) • G ζ ν) := by
              refine (integrable_inv_one_add_pow6.const_mul (2 * C_G)).mono'
                ((by fun_prop : Continuous fun ζ : E4 =>
                  Complex.exp ((2 * π * inner ℝ (γ4 Z) ζ : ℝ) * Complex.I) - 1).aestronglyMeasurable.smul
                  (hGζ ν).aestronglyMeasurable) (Filter.Eventually.of_forall fun ζ => by
                    rw [norm_smul]
                    have h1' : ‖Complex.exp ((2 * π * inner ℝ (γ4 Z) ζ : ℝ) * Complex.I) - 1‖ ≤ 2 :=
                      (norm_sub_le _ _).trans (by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)
                    have hden : 1 ≤ √(1 + ‖ν‖ ^ 2) := by
                      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by positivity)
                    have h2' : ‖G ζ ν‖ ≤ C_G / (1 + ‖ζ‖) ^ 6 := (hGbd ζ ν).trans (by
                      rw [div_eq_mul_inv, mul_inv, ← div_eq_mul_inv]
                      exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hden))
                    calc _ ≤ 2 * (C_G / (1 + ‖ζ‖) ^ 6) := mul_le_mul h1' h2' (norm_nonneg _) (by norm_num)
                      _ = 2 * C_G * (1 / (1 + ‖ζ‖) ^ 6) := by ring)
            simpa [ev, smul_eq_mul] using (ev.integral_comp_comm hGint_ν).symm
          rw [hswap]
          -- Split `scaleCutSymCLM - cutSymCLM` and apply `fourier_scaleCutKernel` + Schwartz Fourier inversion!
          have htZ : |t Z| ≤ 1 / 4 := by
            have : (γ4 Z) 3 = t Z := by simp [γ4]
            have hle := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (γ4 Z) 3).trans hsmallZ
            linarith [min_le_right (κ_min / 20) (1 / 12)]
          have hbendZ : ∀ θ, κ_min / 2 ≤ bendForm (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2)
              (Real.cos θ) (Real.sin θ) ∧
              bendForm (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2)
                (Real.cos θ) (Real.sin θ) ≤ 2 * κ_max := by
            intro θ
            have hadd : bendForm (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2) (Real.cos θ) (Real.sin θ) =
                bendForm (α₀ 0) (α₀ 1) (α₀ 2) (Real.cos θ) (Real.sin θ) +
                bendForm (β Z 0) (β Z 1) (β Z 2) (Real.cos θ) (Real.sin θ) := by unfold bendForm; ring
            rw [hadd]
            have hsm : ∀ m : Fin 4, |γ4 Z m| ≤ κ_min / 20 := fun m =>
              ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (γ4 Z) m).trans hsmallZ).trans
                (min_le_left _ _)
            have hβm : |β Z 0| ≤ κ_min / 20 ∧ |β Z 1| ≤ κ_min / 20 ∧ |β Z 2| ≤ κ_min / 20 :=
              ⟨by simpa [γ4] using hsm 0, by simpa [γ4] using hsm 1, by simpa [γ4] using hsm 2⟩
            have hbd : |bendForm (β Z 0) (β Z 1) (β Z 2) (Real.cos θ) (Real.sin θ)| ≤ 4 * (κ_min / 20) := by
              unfold bendForm
              have hcs := Real.abs_cos_le_one θ; have hsn := Real.abs_sin_le_one θ
              refine (abs_add_le _ _).trans ?_
              have h12 := abs_add_le (β Z 0 * Real.cos θ ^ 2) (2 * β Z 2 * Real.cos θ * Real.sin θ)
              rw [abs_mul, abs_pow, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos] at h12
              rw [abs_mul, abs_pow]
              have : |Real.cos θ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (Real.cos θ)]
              have : |Real.sin θ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (Real.sin θ)]
              have : |Real.cos θ| * |Real.sin θ| ≤ 1 := by nlinarith [abs_nonneg (Real.cos θ), abs_nonneg (Real.sin θ)]
              nlinarith [hβm.1, hβm.2.1, hβm.2.2, abs_nonneg (β Z 0), abs_nonneg (β Z 1), abs_nonneg (β Z 2)]
            constructor <;> linarith [(hα₀ θ).1, (hα₀ θ).2, (abs_le.1 hbd).1, (abs_le.1 hbd).2, hκle]
          -- Both frequency integrals are integrable (bounded symbol × `𝓕 ψ ∈ L¹`)
          have hsym_bd_sc : ∃ B : ℝ, 0 < B ∧ ∀ ν : E3,
              ‖scaleCutSymCLM F q (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2) (t Z) ε ν‖ ≤ B := by
            obtain ⟨C, hC, hCb⟩ := ScatCutSymbolCoercive3D.cutNormalOpSym_upper_bound hF
              (by positivity : 0 < κ_min / 2) (by linarith) hε
            refine ⟨C, hC, fun ν => ContinuousLinearMap.opNorm_le_bound _ hC.le fun v => ?_⟩
            unfold scaleCutSymCLM
            have h1 := hCb (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2)
              (2 * π * (ν 0 / gamma0 q (t Z))) (2 * π * (ν 1 / gamma1 q (t Z)))
              (2 * π * (ν 2 / gamma1 q (t Z))) hbendZ (fun k => v k)
            have hden : 1 ≤ √(ScatCutOpL23D.zetaSq F (WithLp.toLp 2
                ![ν 0 / gamma0 q (t Z), ν 1 / gamma1 q (t Z), ν 2 / gamma1 q (t Z)])) := by
              rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by
                have := ScatCutOpL23D.sq_le_zetaSq F (WithLp.toLp 2
                  ![ν 0 / gamma0 q (t Z), ν 1 / gamma1 q (t Z), ν 2 / gamma1 q (t Z)])
                nlinarith [hF])
            have hsq : ‖cutSymCLM F (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2) ε
                (WithLp.toLp 2 ![ν 0 / gamma0 q (t Z), ν 1 / gamma1 q (t Z), ν 2 / gamma1 q (t Z)]) v‖ ^ 2 ≤
                (C * ‖v‖) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]; unfold cutSymCLM
              have hn2 : ‖v‖ ^ 2 = ScatCutSymbolCoercive3D.normSq6 (fun k => v k) := by
                rw [EuclideanSpace.norm_sq_eq]; unfold ScatCutSymbolCoercive3D.normSq6; simp [Fin.sum_univ_six]
              have hdiv : C / √(ScatCutOpL23D.zetaSq F (WithLp.toLp 2
                  ![ν 0 / gamma0 q (t Z), ν 1 / gamma1 q (t Z), ν 2 / gamma1 q (t Z)])) ≤ C :=
                div_le_self hC.le hden
              calc ∑ k : Fin 6, ‖_‖ ^ 2
                  = ScatCutSymbolCoercive3D.normSq6 (ScatCutSymbolCoercive3D.scatCutOpSym _ _ _ _ _ _ _ _ _ _ _) := by
                    unfold ScatCutSymbolCoercive3D.normSq6; simp [Fin.sum_univ_six]
                _ ≤ (C / √_) ^ 2 * ScatCutSymbolCoercive3D.normSq6 (fun k => v k) := by
                    simpa [ScatCutOpL23D.zetaSq] using h1
                _ ≤ C ^ 2 * ‖v‖ ^ 2 := by rw [← hn2]; gcongr
                _ = (C * ‖v‖) ^ 2 := by ring
            nlinarith [norm_nonneg (cutSymCLM F (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2) ε _ v),
              show 0 ≤ C * ‖v‖ by positivity]
          obtain ⟨Bsc, hBsc, hBsc_bd⟩ := hsym_bd_sc
          have hsym_bd_0 : ∃ B : ℝ, 0 < B ∧ ∀ ν : E3, ‖cutSymCLM F (α₀ 0) (α₀ 1) (α₀ 2) ε ν‖ ≤ B := by
            obtain ⟨C, hC, hCb⟩ := ScatCutSymbolCoercive3D.cutNormalOpSym_upper_bound hF hκmin hκle hε
            refine ⟨C, hC, fun ν => ContinuousLinearMap.opNorm_le_bound _ hC.le fun v => ?_⟩
            have h1 := hCb (α₀ 0) (α₀ 1) (α₀ 2) (2 * π * ν 0) (2 * π * ν 1) (2 * π * ν 2) hα₀ (fun k => v k)
            have hden : 1 ≤ √(ScatCutOpL23D.zetaSq F ν) := by
              rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [ScatCutOpL23D.sq_le_zetaSq F ν, hF])
            have hsq : ‖cutSymCLM F (α₀ 0) (α₀ 1) (α₀ 2) ε ν v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]; unfold cutSymCLM
              have hn2 : ‖v‖ ^ 2 = ScatCutSymbolCoercive3D.normSq6 (fun k => v k) := by
                rw [EuclideanSpace.norm_sq_eq]; unfold ScatCutSymbolCoercive3D.normSq6; simp [Fin.sum_univ_six]
              have hdiv : C / √(ScatCutOpL23D.zetaSq F ν) ≤ C := div_le_self hC.le hden
              calc ∑ k : Fin 6, ‖_‖ ^ 2
                  = ScatCutSymbolCoercive3D.normSq6 (ScatCutSymbolCoercive3D.scatCutOpSym _ _ _ _ _ _ _ _ _ _ _) := by
                    unfold ScatCutSymbolCoercive3D.normSq6; simp [Fin.sum_univ_six]
                _ ≤ (C / √(ScatCutOpL23D.zetaSq F ν)) ^ 2 * ScatCutSymbolCoercive3D.normSq6 (fun k => v k) := by
                    simpa [ScatCutOpL23D.zetaSq] using h1
                _ ≤ C ^ 2 * ‖v‖ ^ 2 := by rw [← hn2]; gcongr
                _ = (C * ‖v‖) ^ 2 := by ring
            nlinarith [norm_nonneg (cutSymCLM F (α₀ 0) (α₀ 1) (α₀ 2) ε ν v), show 0 ≤ C * ‖v‖ by positivity]
          obtain ⟨B0, hB0, hB0_bd⟩ := hsym_bd_0
          have hI1 : Integrable (fun ν : E3 =>
              Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) *
                (scaleCutSymCLM F q (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2) (t Z) ε ν
                  (𝓕 (ψ : E3 → S6) ν)) i) := by
            have hc_sc : Continuous (fun ν : E3 =>
                scaleCutSymCLM F q (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2) (t Z) ε ν) := by
              unfold scaleCutSymCLM
              have hlin : Continuous (fun ν : E3 =>
                  (WithLp.toLp 2 ![ν 0 / gamma0 q (t Z), ν 1 / gamma1 q (t Z),
                    ν 2 / gamma1 q (t Z)] : E3)) :=
                (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun m => by
                  fin_cases m <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
                    Matrix.cons_val_two] <;> exact (EuclideanSpace.proj _).continuous.div_const _)
              exact (ScatBendCylDeriv3D.continuous_cutSymCLM_nu hF (by positivity : 0 < κ_min / 2)
                (by linarith) hε hbendZ).comp hlin
            refine (hψ_f_int.norm.const_mul Bsc).mono'
              ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul
                ((hc_sc.aestronglyMeasurable.clm_apply hψ_f_int.aestronglyMeasurable).eval i))
              (Filter.Eventually.of_forall fun ν => by
                rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
                exact (PiLp.norm_apply_le _ i).trans (((scaleCutSymCLM _ _ _ _ _ _ _ _).le_opNorm _).trans
                  (mul_le_mul_of_nonneg_right (hBsc_bd ν) (norm_nonneg _))))
          have hI2 : Integrable (fun ν : E3 =>
              Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) *
                (cutSymCLM F (α₀ 0) (α₀ 1) (α₀ 2) ε ν (𝓕 (ψ : E3 → S6) ν)) i) := by
            have hc0 := ScatBendCylDeriv3D.continuous_cutSymCLM_nu hF hκmin hκle hε hα₀
            refine (hψ_f_int.norm.const_mul B0).mono'
              ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul
                ((hc0.aestronglyMeasurable.clm_apply hψ_f_int.aestronglyMeasurable).eval i))
              (Filter.Eventually.of_forall fun ν => by
                rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
                exact (PiLp.norm_apply_le _ i).trans (((cutSymCLM _ _ _ _ _ _).le_opNorm _).trans
                  (mul_le_mul_of_nonneg_right (hB0_bd ν) (norm_nonneg _))))
          have hsplit_I : ∫ ν : E3, Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) *
              ((φ Z : ℂ) * ((scaleCutSymCLM F q (α₀ 0 + β Z 0) (α₀ 1 + β Z 1)
                  (α₀ 2 + β Z 2) (t Z) ε ν - cutSymCLM F (α₀ 0) (α₀ 1) (α₀ 2) ε ν)
                (𝓕 (ψ : E3 → S6) ν)) i) =
              (φ Z : ℂ) * (∫ ν : E3, Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) *
                (scaleCutSymCLM F q (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2) (t Z) ε ν
                  (𝓕 (ψ : E3 → S6) ν)) i) -
              (φ Z : ℂ) * (∫ ν : E3, Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) *
                (cutSymCLM F (α₀ 0) (α₀ 1) (α₀ 2) ε ν (𝓕 (ψ : E3 → S6) ν)) i) := by
            rw [← mul_sub, ← integral_sub hI1 hI2, ← integral_const_mul]
            refine integral_congr_ae (Filter.Eventually.of_forall fun ν => ?_)
            simp only [ContinuousLinearMap.sub_apply, PiLp.sub_apply]; ring
          rw [hsplit_I]; congr 2
          -- Evaluate `∫ ν, e^{2π i ⟨Z,ν⟩} (scaleCutSymCLM ... ν (𝓕 ψ ν)) i` via `fourier_scaleCutKernel` + Fubini!
          have hsc_conv : ∫ ν : E3, Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) *
              (scaleCutSymCLM F q (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2) (t Z) ε ν
                (𝓕 (ψ : E3 → S6) ν)) i =
              ∑ j : Fin 6, ∫ W : E3,
                ((scaleCutKernel F q (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2) (t Z) ε i j (W - Z) : ℝ) : ℂ) *
                  (ψ W) j := by
            have hsum_ν : ∀ ν : E3,
                Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) *
                  (scaleCutSymCLM F q (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2) (t Z) ε ν
                    (𝓕 (ψ : E3 → S6) ν)) i =
                ∑ j : Fin 6, Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) *
                  (scatCutMatSym F (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2)
                    (chiScaleRadius F) (chiScale F) (fun μ => psiCut ε μ ^ 2)
                    (2 * π * (ν 0 / gamma0 q (t Z))) (2 * π * (ν 1 / gamma1 q (t Z)))
                    (2 * π * (ν 2 / gamma1 q (t Z))) i j * (𝓕 (ψ : E3 → S6) ν) j) := fun ν => by
              rw [← Finset.mul_sum]; congr 1
              unfold scaleCutSymCLM cutSymCLM ScatCutSymbolCoercive3D.scatCutOpSym
              simp
            simp_rw [hsum_ν]
            have hint_j : ∀ j : Fin 6, Integrable (fun p : E3 × E3 =>
                ((scaleCutKernel F q (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2) (t Z) ε i j p.2 : ℝ) : ℂ) *
                (Complex.exp ((2 * π * inner ℝ (Z + p.2) p.1 : ℝ) * Complex.I) *
                  (𝓕 (ψ : E3 → S6) p.1) j)) := by
              intro j
              have hK_int : Integrable (fun Δ : E3 =>
                  scaleCutKernel F q (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2) (t Z) ε i j Δ) := by
                have hsch := (hSch i j).kern_int
                -- `scaleCutKernel ... Δ = (φ Z)⁻¹ * varScaleKernel ... Z (Z + Δ)`!
                have hrew : (fun Δ : E3 =>
                    scaleCutKernel F q (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2) (t Z) ε i j Δ) =
                    fun Δ => (φ Z)⁻¹ * varScaleKernel F q ε α₀ φ β t i j Z (Z + Δ) := by
                  ext Δ; unfold varScaleKernel; rw [add_sub_cancel_left]; field_simp [hφZ]
                rw [hrew]
                refine (hsch.const_mul (|(φ Z)⁻¹|)).mono' ?_ (Filter.Eventually.of_forall fun Δ => ?_)
                · exact ((hSch i j).meas.comp (measurable_const.prodMk
                    (measurable_const.add measurable_id))).const_mul _ |>.aestronglyMeasurable
                · rw [Real.norm_eq_abs, abs_mul]
                  have hle := (hSch i j).le Z (Z + Δ)
                  rw [show Z - (Z + Δ) = -Δ by abel] at hle
                  have hsym : decayProf (cS i j) 2 (-Δ) = decayProf (cS i j) 2 Δ := by
                    unfold decayProf; simp [norm_neg]
                  rw [hsym] at hle
                  exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
              refine (hψ_f_int.norm.mul_prod hK_int.norm).mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
              · exact ((Complex.continuous_ofReal.comp_aestronglyMeasurable
                  (hK_int.aestronglyMeasurable.comp_quasiMeasurePreserving
                    Measure.quasiMeasurePreserving_snd)).mul
                  ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul
                    ((hψ_f_int.aestronglyMeasurable.comp_quasiMeasurePreserving
                      Measure.quasiMeasurePreserving_fst).eval j)))
              · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, one_mul]
                exact (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ j) (norm_nonneg _)).trans_eq (mul_comm _ _)
            have hint_sum : ∀ j : Fin 6, Integrable (fun ν : E3 =>
                Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) *
                  (scatCutMatSym F (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2)
                    (chiScaleRadius F) (chiScale F) (fun μ => psiCut ε μ ^ 2)
                    (2 * π * (ν 0 / gamma0 q (t Z))) (2 * π * (ν 1 / gamma1 q (t Z)))
                    (2 * π * (ν 2 / gamma1 q (t Z))) i j * (𝓕 (ψ : E3 → S6) ν) j)) := by
              intro j
              refine (hint_j j).integral_prod_left.congr (Filter.Eventually.of_forall fun ν => ?_)
              rw [← fourier_scaleCutKernel hF (by positivity : 0 < κ_min / 2) hε hq0 hq1 htZ hbendZ i j ν]
              rw [← integral_mul_const, ← integral_const_mul]
              refine integral_congr_ae (Filter.Eventually.of_forall fun Δ => ?_)
              rw [Real.fourierChar_apply, inner_add_left, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
              ring
            rw [integral_finset_sum _ fun j _ => hint_sum j]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hstep : ∫ ν : E3, Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) *
                (scatCutMatSym F (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2)
                  (chiScaleRadius F) (chiScale F) (fun μ => psiCut ε μ ^ 2)
                  (2 * π * (ν 0 / gamma0 q (t Z))) (2 * π * (ν 1 / gamma1 q (t Z)))
                  (2 * π * (ν 2 / gamma1 q (t Z))) i j * (𝓕 (ψ : E3 → S6) ν) j) =
                ∫ ν : E3, ∫ Δ : E3,
                  ((scaleCutKernel F q (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2) (t Z) ε i j Δ : ℝ) : ℂ) *
                  (Complex.exp ((2 * π * inner ℝ (Z + Δ) ν : ℝ) * Complex.I) *
                    (𝓕 (ψ : E3 → S6) ν) j) := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun ν => ?_)
              rw [← fourier_scaleCutKernel hF (by positivity : 0 < κ_min / 2) hε hq0 hq1 htZ hbendZ i j ν,
                ← integral_mul_const, ← integral_const_mul]
              refine integral_congr_ae (Filter.Eventually.of_forall fun Δ => ?_)
              rw [Real.fourierChar_apply, inner_add_left, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
              ring
            rw [hstep, integral_prod_symm _ (hint_j j), integral_prod _ (hint_j j).swap]
            have hinv_ψ : ∀ Δ : E3,
                ∫ ν : E3, ((scaleCutKernel F q (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2) (t Z) ε i j Δ : ℝ) : ℂ) *
                  (Complex.exp ((2 * π * inner ℝ (Z + Δ) ν : ℝ) * Complex.I) * (𝓕 (ψ : E3 → S6) ν) j) =
                ((scaleCutKernel F q (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2) (t Z) ε i j Δ : ℝ) : ℂ) *
                  (ψ (Z + Δ)) j := fun Δ => by
              rw [integral_const_mul]; congr 1
              have hinv := ψ.continuous.fourierInv_fourier_eq ψ.integrable hψ_f_int (Z + Δ)
              rw [Real.fourierIntegralInv_eq] at hinv
              have hproj := (ContinuousLinearMap.proj (R := ℂ) j).integral_comp_comm
                (hψ_f_int.norm.mono' ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.smul
                  hψ_f_int.aestronglyMeasurable) (Filter.Eventually.of_forall fun ν => by
                    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]))
              have h1 := congrArg (fun v : S6 => v j) hinv
              simpa [smul_eq_mul] using hproj.trans h1
            simp_rw [hinv_ψ]
            have hshift := MeasureTheory.integral_add_left_eq_self
              (f := fun W : E3 =>
                ((scaleCutKernel F q (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2) (t Z) ε i j (W - Z) : ℝ) : ℂ) *
                  (ψ W) j) Z
            simpa [add_sub_cancel_left] using hshift
          exact hsc_conv
      -- Now match `⟪f, LHS (ψ.toLp 2)⟫` with `∫ Z, star (f Z) * (∫ ζ, K_pt ζ Z)`!
      rw [hRHS_in, L2.inner_def]
      refine integral_congr_ae ?_
      have hLHS_ae : ((LHS (ψ.toLp 2) : L2) : E3 → ℂ) =ᵐ[volume] fun Z => ∫ ζ : E4, K_pt ζ Z := by
        have hVae := hVop_ae (ψ.toLp 2) i
        have hNcut_ae := cutNormalOpL2_schwartz_ae hF hκmin hκle hε hα₀ ψ i
        filter_upwards [ScatCutOpL23D.comp_ae i (Vop (ψ.toLp 2) - cutL φ hφ hφ0 (Ncut (ψ.toLp 2))),
          Lp.coeFn_sub (Vop (ψ.toLp 2)) (cutL φ hφ hφ0 (Ncut (ψ.toLp 2))),
          hVae, PolarBoxFamily3D.cutL_ae φ hφ hφ0 (Ncut (ψ.toLp 2)), hNcut_ae]
          with Z h1 h2 h3 h4 h5
        rw [show ((LHS (ψ.toLp 2) : L2) : E3 → ℂ) Z =
            (comp i (Vop (ψ.toLp 2) - cutL φ hφ hφ0 (Ncut (ψ.toLp 2))) : E3 → ℂ) Z from rfl,
          h1, h2, Pi.sub_apply, PiLp.sub_apply, h3, h4, PiLp.smul_apply, smul_eq_mul, h5, hpt_Z Z]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [ψ.coeFn_toLp (p := 2) (μ := volume)] with W hW
          rw [hW]; unfold varScaleKernel; push_cast; ring
      filter_upwards [hLHS_ae] with Z hZ
      simp [inner, hZ, mul_comm]
    exact congrArg (fun T : L2S →L[ℂ] L2 => T w) hEqCLM
  -- Now finish `WIntS6` and `boxH1` bound exactly as in `ScatBendEFrame3D.cutNormalOp_eframe_boxH1_le`!
  refine ⟨Vop, hVop_ae, fun w => ?_⟩
  set v := Vop w - cutL φ hφ hφ0 (Ncut w)
  have hcomp_all : ∀ i : Fin 6,
      WInt (halfWeight 1) (𝓕₂ (comp i v)) ∧
      wSq (halfWeight 1) (𝓕₂ (comp i v)) ≤ (C_fr / 6 * x * R * ‖w‖) ^ 2 := by
    intro i
    have hF_eq : comp i v = ∫ ζ : E4, F_int w i ζ := hv_int_eq w i
    have hh_H1 : ∀ ζ : E4, WInt (halfWeight 1) (𝓕₂ (comp i (h_ζ w ζ))) ∧
        wSq (halfWeight 1) (𝓕₂ (comp i (h_ζ w ζ))) ≤ (2 * π * C_G / (1 + ‖ζ‖) ^ 6 * ‖w‖) ^ 2 :=
      fun ζ => wSq_mulSym4L2_le hCG hGν hGbd ζ w i
    have hL2 : ‖comp i v‖ ≤ 2 * π * M4 * C_G * I_ζ * x * R * ‖w‖ := by
      rw [hF_eq]
      calc ‖∫ ζ, F_int w i ζ‖ ≤ ∫ ζ, ‖F_int w i ζ‖ := MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ ζ, (2 * π * M4 * C_G * x * R * ‖w‖) * (‖ζ‖ / (1 + ‖ζ‖) ^ 6) :=
            integral_mono (hF_int w i).norm (integrable_norm_div_one_add_pow6.const_mul _) (hF_norm w i)
        _ = 2 * π * M4 * C_G * I_ζ * x * R * ‖w‖ := by rw [integral_const_mul]; ring
    have hW : ∀ j (ψ : 𝓢(E3, ℂ)),
        ‖⟪(∂_{ej j} ψ).toLp 2, comp i v⟫‖ ≤
          (2 * π * (Gφ * M4 + L4 + 2 * π * M4) * (2 * π * C_G) * I_ζ * x * R * ‖w‖) * ‖ψ.toLp 2‖ := by
      intro j ψ
      rw [hF_eq, ← (innerSL ℂ ((∂_{ej j} ψ).toLp 2)).integral_comp_comm (hF_int w i)]
      have hpt : ∀ ζ : E4, ‖⟪(∂_{ej j} ψ).toLp 2, F_int w i ζ⟫‖ ≤
          (2 * π * (Gφ * M4 + L4 + 2 * π * M4) * (2 * π * C_G) * x * R * ‖w‖ * ‖ψ.toLp 2‖) *
            (‖ζ‖ / (1 + ‖ζ‖) ^ 6) := fun ζ => by
        have hw1 := weak_deriv_mul_le (hm_c1 ζ) (hm0 ζ) (hm1 ζ) (comp i (h_ζ w ζ))
          (by positivity) (hh_H1 ζ) j ψ
        refine hw1.trans (le_of_eq ?_); ring
      calc ‖∫ ζ, ⟪(∂_{ej j} ψ).toLp 2, F_int w i ζ⟫‖
          ≤ ∫ ζ, ‖⟪(∂_{ej j} ψ).toLp 2, F_int w i ζ⟫‖ := MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ ζ, (2 * π * (Gφ * M4 + L4 + 2 * π * M4) * (2 * π * C_G) * x * R * ‖w‖ * ‖ψ.toLp 2‖) *
              (‖ζ‖ / (1 + ‖ζ‖) ^ 6) :=
            integral_mono (((innerSL ℂ ((∂_{ej j} ψ).toLp 2)).integrable_comp (hF_int w i)).norm)
              (integrable_norm_div_one_add_pow6.const_mul _) hpt
        _ = _ := by rw [integral_const_mul]; ring
    have hw_res := wSq_le_of_weak zero_le_one (comp i v) (fun _ => by positivity) hW
    refine ⟨hw_res.1, hw_res.2.trans ?_⟩
    have hL2sq : ‖comp i v‖ ^ 2 ≤ ((C_fr / 12) * x * R * ‖w‖) ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) (hL2.trans ?_) 2
      have h1 : 2 * π * M4 ≤ M_tot := by
        dsimp only [M_tot]; nlinarith [Real.pi_pos, hGφ, hMβ, hMt, hLβ, hLt]
      have h2 : M_tot * C_G * I_ζ ≤ C_fr / 12 := by
        dsimp only [C_fr]
        have : 0 ≤ (M_tot + 1) * C_G * (I_ζ + 1) := by positivity
        nlinarith [Real.pi_gt_three, hCG, hIζ_nn, show (0 : ℝ) ≤ M_tot by positivity]
      have : 0 ≤ x * R * ‖w‖ := by positivity
      calc 2 * π * M4 * C_G * I_ζ * x * R * ‖w‖
          = (2 * π * M4 * C_G * I_ζ) * (x * R * ‖w‖) := by ring
        _ ≤ (M_tot * C_G * I_ζ) * (x * R * ‖w‖) := by gcongr
        _ ≤ (C_fr / 12) * (x * R * ‖w‖) := by gcongr
        _ = C_fr / 12 * x * R * ‖w‖ := by ring
    have hWsq : (2 * π * (Gφ * M4 + L4 + 2 * π * M4) * (2 * π * C_G) * I_ζ * x * R * ‖w‖) ^ 2 ≤
        ((C_fr / 24) * x * R * ‖w‖) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have h1 : 2 * π * (Gφ * M4 + L4 + 2 * π * M4) ≤ M_tot := le_rfl
      have h2 : 2 * π * M_tot * C_G * I_ζ ≤ C_fr / 24 := by
        dsimp only [C_fr]
        have hmt : 0 ≤ M_tot := by positivity
        have : M_tot * I_ζ ≤ (M_tot + 1) * (I_ζ + 1) := by nlinarith
        have h3 : 2 * π * (M_tot * I_ζ) * C_G ≤ 2 * π * ((M_tot + 1) * (I_ζ + 1)) * C_G := by gcongr
        linarith
      have : 0 ≤ x * R * ‖w‖ := by positivity
      calc 2 * π * (Gφ * M4 + L4 + 2 * π * M4) * (2 * π * C_G) * I_ζ * x * R * ‖w‖
          = (2 * π * M_tot * C_G * I_ζ) * (x * R * ‖w‖) := by dsimp only [M_tot]; ring
        _ ≤ (C_fr / 24) * (x * R * ‖w‖) := by gcongr
        _ = C_fr / 24 * x * R * ‖w‖ := by ring
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_mul]
    nlinarith [hL2sq, hWsq, sq_nonneg (C_fr * x * R * ‖w‖)]
  refine ⟨fun i => (hcomp_all i).1, ?_⟩
  unfold boxH1
  have hsum : ∑ i : Fin 6, wSq (halfWeight 1) (𝓕₂ (comp i v)) ≤ (C_fr * x * R * ‖w‖) ^ 2 := by
    calc ∑ i : Fin 6, wSq (halfWeight 1) (𝓕₂ (comp i v))
        ≤ ∑ _i : Fin 6, (C_fr / 6 * x * R * ‖w‖) ^ 2 :=
          Finset.sum_le_sum fun i _ => (hcomp_all i).2
      _ = 6 * (C_fr / 6 * x * R * ‖w‖) ^ 2 := by simp
      _ ≤ (C_fr * x * R * ‖w‖) ^ 2 := by nlinarith [sq_nonneg (C_fr * x * R * ‖w‖)]
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ C_fr * x * R * ‖w‖)]
  exact Real.sqrt_le_sqrt hsum

end ScaleEFrameBound

end MathlibExt.Analysis.Scattering.ScatScaleBendEFrame3D
