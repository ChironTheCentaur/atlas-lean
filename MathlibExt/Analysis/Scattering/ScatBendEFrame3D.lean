/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatBendCylDeriv3D
public import MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D

/-!
# Variable-Bend Frame-Freeze Error `E_frame` (`P3-C2a`, Part 2)

Consumes `ScatBendCylDeriv3D.norm_iteratedFDeriv_cutSymCLM_le` (`C^5` bend derivatives with
uniform `C₅ / √(1 + ‖ν‖²)` decay) to prove:

1. **Real 3D Fourier expansion in bend parameter `s` (`bend_symbol_fourier_expansion`)**:
   multiplies `cutSymCLM(α₀ + s, ν) - cutSymCLM(α₀, ν)` by the smooth compactly supported 3D bump
   `chiBend r₀ s` (`r₀ = κ_min / 8`), performs 5 integrations by parts along each coordinate `s_m`,
   and applies `Continuous.fourierInv_fourier_eq` to obtain
   `cutSymCLM(α₀ + s, ν) - cutSymCLM(α₀, ν) = ∫ ξ, (e^{2π i ⟨s, ξ⟩} - 1) • G(ξ, ν)`
   with `‖G(ξ, ν)‖ ≤ C_G / ((1 + ‖ξ‖)^5 √(1 + ‖ν‖²))`.
2. **`C¹` complex multiplier weak-`H¹` bound (`weak_deriv_mul_le`)**: approximates `h ∈ H¹` by
   frequency-truncated Schwartz functions and applies 1D integration by parts.
3. **Main `E_frame` theorem (`cutNormalOp_eframe_boxH1_le`)**: bounds the variable-bend freezing
   difference `v(Z) = φ(Z) • (T_{α₀ + β(Z)} w (Z) - T_{α₀} w (Z))` in `boxH1` by
   `C_fr * x * R * ‖w‖` with `C_fr` completely independent of `R ≥ 1` and `x > 0`.

No mathematical novelty is claimed; this implements the frozen-coefficient parameter-freezing step
of Stefanov–Uhlmann–Vasy (J. Anal. Math. 136 (2018), arXiv:1410.5145).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ScatBendEFrame3D

open Real Set MeasureTheory Filter Topology SchwartzMap LineDeriv
open scoped InnerProductSpace ENNReal FourierTransform ComplexConjugate

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)
open MathlibExt.Analysis.Scattering.ScatCutKernelFourier3D (psiCut psiCut_eq_one psiCut_eq_zero
  contDiff_psiCut)
open MathlibExt.Analysis.Scattering.ScatCutOpL23D (L2S S6 cutSymCLM fourierS6 boxH1 comp)
open MathlibExt.Analysis.Scattering.ScatBendCylDeriv3D (norm_iteratedFDeriv_cutSymCLM_le
  continuous_cutSymCLM_nu)
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D (wSq WInt halfWeight)
open MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D (wSq_le_of_weak ej)
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (L2)

local notation "𝓕₂" => Lp.fourierTransformₗᵢ E3 ℂ

/-! ## Section 1: Compactly Supported `C^5` 3D Fourier IBP & Expansion -/

section BendFourierExpand

/-- Smooth compactly supported 3D bump `chiBend r₀ s = ∏_m psiCut (4 r₀) (s m)`:
equals `1` on `[-r₀, r₀]³`, vanishes outside `(-2 r₀, 2 r₀)³`. -/
def chiBend (r₀ : ℝ) (s : E3) : ℝ :=
  psiCut (4 * r₀) (s 0) * psiCut (4 * r₀) (s 1) * psiCut (4 * r₀) (s 2)

lemma contDiff_chiBend {r₀ : ℝ} (hr₀ : 0 < r₀) : ContDiff ℝ ∞ (chiBend r₀) := by
  unfold chiBend
  have hψ : ContDiff ℝ ∞ (psiCut (4 * r₀)) := contDiff_psiCut (by positivity)
  exact ((hψ.comp (EuclideanSpace.proj (0 : Fin 3)).contDiff).mul
    (hψ.comp (EuclideanSpace.proj (1 : Fin 3)).contDiff)).mul
    (hψ.comp (EuclideanSpace.proj (2 : Fin 3)).contDiff)

lemma chiBend_eq_one {r₀ : ℝ} (hr₀ : 0 < r₀) {s : E3} (hs : ∀ m : Fin 3, |s m| ≤ r₀) :
    chiBend r₀ s = 1 := by
  unfold chiBend
  rw [psiCut_eq_one (by positivity) (by linarith [hs 0]),
    psiCut_eq_one (by positivity) (by linarith [hs 1]),
    psiCut_eq_one (by positivity) (by linarith [hs 2]), mul_one, mul_one]

lemma chiBend_eq_zero_of_coord {r₀ : ℝ} (hr₀ : 0 < r₀) {s : E3} {m : Fin 3}
    (hm : 2 * r₀ ≤ |s m|) : chiBend r₀ s = 0 := by
  unfold chiBend
  fin_cases m
  · rw [psiCut_eq_zero (by positivity) (by linarith)]; simp
  · rw [psiCut_eq_zero (by positivity) (by linarith)]; simp
  · rw [psiCut_eq_zero (by positivity) (by linarith)]; simp

lemma chiBend_eq_zero_of_norm {r₀ : ℝ} (hr₀ : 0 < r₀) {s : E3} (hs : 4 * r₀ ≤ ‖s‖) :
    chiBend r₀ s = 0 := by
  have hex : ∃ m : Fin 3, 2 * r₀ ≤ |s m| := by
    by_contra hall; push Not at hall
    have hsq : ‖s‖ ^ 2 < (4 * r₀) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs]
      have h0 := hall 0; have h1 := hall 1; have h2 := hall 2
      nlinarith [abs_nonneg (s 0), abs_nonneg (s 1), abs_nonneg (s 2)]
    nlinarith [norm_nonneg s]
  obtain ⟨m, hm⟩ := hex
  exact chiBend_eq_zero_of_coord hr₀ hm

/-- 1D Fourier IBP along coordinate `m : Fin 3` for compactly supported `C¹` `g : E3 → E`:
`(2π i ξ_m) • 𝓕 g ξ = 𝓕 (fun s => fderiv ℝ g s (ej m)) ξ`. -/
lemma fourier_ibp_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {g : E3 → E} (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g) (m : Fin 3) (ξ : E3) :
    (((2 * π * ξ m : ℝ) : ℂ) * Complex.I) • 𝓕 g ξ =
      𝓕 (fun s => fderiv ℝ g s (ej m)) ξ := by
  -- Use `MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable` on the `m`-th coordinate
  -- via `volume_preserving_e3ToProd` + Fubini.
  have hg_int : Integrable g := hg.continuous.integrable_of_hasCompactSupport hsupp
  have hdg_cont : Continuous (fun s => fderiv ℝ g s (ej m)) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdg_supp : HasCompactSupport (fun s => fderiv ℝ g s (ej m)) :=
    (hsupp.fderiv ℝ).mono (fun s hs => by
      intro h0; exact hs (by simp [h0]))
  have hdg_int : Integrable (fun s => fderiv ℝ g s (ej m)) :=
    hdg_cont.integrable_of_hasCompactSupport hdg_supp
  -- Equate both sides after applying every continuous linear functional `φ : E →L[ℂ] ℂ`
  -- or directly via 1D IBP on the `m`-th fiber `t ↦ s + t • ej m`!
  rw [Real.fourierIntegral_eq, Real.fourierIntegral_eq, ← integral_smul]
  have h1d : ∀ s : E3,
      ∫ t : ℝ, (Complex.exp (-(2 * π * inner ℝ (s + t • ej m) ξ : ℝ) * Complex.I) •
          fderiv ℝ g (s + t • ej m) (ej m) -
        (((2 * π * ξ m : ℝ) : ℂ) * Complex.I) •
          (Complex.exp (-(2 * π * inner ℝ (s + t • ej m) ξ : ℝ) * Complex.I) •
            g (s + t • ej m))) = 0 := by
    intro s
    set φ : ℝ → E := fun t =>
      Complex.exp (-(2 * π * inner ℝ (s + t • ej m) ξ : ℝ) * Complex.I) • g (s + t • ej m)
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
        (Complex.exp (-(2 * π * inner ℝ (s + t • ej m) ξ : ℝ) * Complex.I) •
          fderiv ℝ g (s + t • ej m) (ej m) -
        (((2 * π * ξ m : ℝ) : ℂ) * Complex.I) •
          (Complex.exp (-(2 * π * inner ℝ (s + t • ej m) ξ : ℝ) * Complex.I) •
            g (s + t • ej m))) t := by
      intro t
      have hline : HasDerivAt (fun r : ℝ => s + r • ej m) (ej m) t := by
        simpa using (hasDerivAt_id t).smul_const (ej m) |>.const_add s
      have hgt : HasDerivAt (fun r : ℝ => g (s + r • ej m)) (fderiv ℝ g (s + t • ej m) (ej m)) t :=
        ((hg.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t hline
      have hinn : ∀ r : ℝ, inner ℝ (s + r • ej m) ξ = inner ℝ s ξ + r * ξ m := fun r => by
        rw [inner_add_left, real_inner_smul_left]
        congr 1; simp [ej, EuclideanSpace.inner_single_left]
      have hexp : HasDerivAt (fun r : ℝ =>
            Complex.exp (-(2 * π * inner ℝ (s + r • ej m) ξ : ℝ) * Complex.I))
          ((-(((2 * π * ξ m : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (-(2 * π * inner ℝ (s + t • ej m) ξ : ℝ) * Complex.I)) t := by
        simp_rw [hinn]
        have hlin : HasDerivAt (fun r : ℝ => -(2 * π * (inner ℝ s ξ + r * ξ m)))
            (-(2 * π * ξ m)) t := by
          have := (((hasDerivAt_id t).mul_const (ξ m)).const_add (inner ℝ s ξ)).const_mul
            (2 * π) |>.neg
          exact this.congr_deriv (by ring)
        simpa [mul_comm] using (hlin.ofReal_comp.mul_const Complex.I).cexp
      have hmul := hexp.smul hgt
      refine hmul.congr_deriv ?_
      rw [neg_mul, neg_smul, smul_smul]; abel
    have hφ_supp : HasCompactSupport φ := by
      obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : E3)
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := -(R + ‖s‖)) (b := R + ‖s‖)) fun t ht => ?_
      have hgne : g (s + t • ej m) ≠ 0 := by
        intro h0; exact ht (by simp [φ, h0])
      have hmem : ‖s + t • ej m‖ ≤ R := by
        have := hR (subset_tsupport g hgne)
        simpa [Metric.mem_closedBall, dist_zero_right] using this
      have htn : |t| ≤ R + ‖s‖ := by
        have h1 : ‖t • ej m‖ ≤ ‖s + t • ej m‖ + ‖s‖ := by
          calc ‖t • ej m‖ = ‖(s + t • ej m) - s‖ := by congr 1; abel
            _ ≤ ‖s + t • ej m‖ + ‖s‖ := norm_sub_le _ _
        rw [norm_smul, Real.norm_eq_abs, show ‖ej m‖ = 1 by simp [ej], mul_one] at h1
        linarith
      exact abs_le.1 htn
    have hφ_cont : Continuous φ :=
      (Complex.continuous_exp.comp (by fun_prop)).smul
        (hg.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
    have hφ_int : Integrable φ := hφ_cont.integrable_of_hasCompactSupport hφ_supp
    have hφ'_int : Integrable (fun t : ℝ =>
        Complex.exp (-(2 * π * inner ℝ (s + t • ej m) ξ : ℝ) * Complex.I) •
          fderiv ℝ g (s + t • ej m) (ej m) -
        (((2 * π * ξ m : ℝ) : ℂ) * Complex.I) • φ t) := by
      refine (Continuous.integrable_of_hasCompactSupport ?_ ?_).sub (hφ_int.smul _)
      · exact (Complex.continuous_exp.comp (by fun_prop)).smul
          (hdg_cont.comp (continuous_const.add (continuous_id.smul continuous_const)))
      · obtain ⟨R, hR⟩ := hdg_supp.isBounded.subset_closedBall (0 : E3)
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_Icc (a := -(R + ‖s‖)) (b := R + ‖s‖)) fun t ht => ?_
        have hne : fderiv ℝ g (s + t • ej m) (ej m) ≠ 0 := by
          intro h0; exact ht (by simp [h0])
        have hmem : ‖s + t • ej m‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hR (subset_tsupport _ hne)
        have htn : |t| ≤ R + ‖s‖ := by
          have h1 : ‖t • ej m‖ ≤ ‖s + t • ej m‖ + ‖s‖ := by
            calc ‖t • ej m‖ = ‖(s + t • ej m) - s‖ := by congr 1; abel
              _ ≤ ‖s + t • ej m‖ + ‖s‖ := norm_sub_le _ _
          rw [norm_smul, Real.norm_eq_abs, show ‖ej m‖ = 1 by simp [ej], mul_one] at h1
          linarith
        exact abs_le.1 htn
    exact MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hφ_deriv hφ'_int hφ_int
  -- Split `E3 ≃ᵐ ℝ × (Fin 2 → ℝ)` along coordinate `m` via `MeasurePreserving` and integrate `h1d`!
  have hdiff0 : ∫ s : E3,
      (Complex.exp (-(2 * π * inner ℝ s ξ : ℝ) * Complex.I) • fderiv ℝ g s (ej m) -
        (((2 * π * ξ m : ℝ) : ℂ) * Complex.I) •
          (Complex.exp (-(2 * π * inner ℝ s ξ : ℝ) * Complex.I) • g s)) = 0 := by
    have hIntF : Integrable (fun s : E3 =>
        Complex.exp (-(2 * π * inner ℝ s ξ : ℝ) * Complex.I) • fderiv ℝ g s (ej m) -
        (((2 * π * ξ m : ℝ) : ℂ) * Complex.I) •
          (Complex.exp (-(2 * π * inner ℝ s ξ : ℝ) * Complex.I) • g s)) := by
      refine (hdg_int.norm.mono' (by fun_prop) (Filter.Eventually.of_forall fun s => by
        rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])).sub
        ((hg_int.norm.mono' (by fun_prop) (Filter.Eventually.of_forall fun s => by
          rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])).smul _)
    let φE := (EuclideanSpace.volume_preserving_measurableEquiv (Fin 3)).trans
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) m)
    rw [← φE.symm.integral_comp φE.symm.measurableEmbedding,
      MeasureTheory.integral_prod_symm _ (φE.symm.integrable_comp_of_integrable hIntF)]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
    have hslice : ∀ t : ℝ, φE.symm (t, y) = φE.symm (0, y) + t • ej m := fun t => by
      ext i; by_cases hi : i = m
      · subst hi; simp [φE, ej]
      · simp [φE, ej, hi, Pi.single_eq_of_ne hi]
    simp_rw [hslice]
    exact h1d (φE.symm (0, y))
  have h1 : Integrable (fun s : E3 =>
      Complex.exp (-(2 * π * inner ℝ s ξ : ℝ) * Complex.I) • fderiv ℝ g s (ej m)) :=
    hdg_int.norm.mono' (by fun_prop) (Filter.Eventually.of_forall fun s => by
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
  have h2 : Integrable (fun s : E3 =>
      (((2 * π * ξ m : ℝ) : ℂ) * Complex.I) •
        (Complex.exp (-(2 * π * inner ℝ s ξ : ℝ) * Complex.I) • g s)) :=
    (hg_int.norm.mono' (by fun_prop) (Filter.Eventually.of_forall fun s => by
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])).smul _
  rw [integral_sub h1 h2] at hdiff0
  exact (sub_eq_zero.1 hdiff0).symm

/-- Iterated 5-fold coordinate IBP bound on compactly supported `C^5` functions `g : E3 → E`
supported in `closedBall 0 (4 * r₀)` with `‖iteratedFDeriv ℝ k g s‖ ≤ B` for `k ≤ 5`:
`‖𝓕 g ξ‖ ≤ C_ibp(r₀) * B / (1 + ‖ξ‖)^5`. -/
lemma norm_fourier_compact_C5_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {r₀ B : ℝ} (hr₀ : 0 < r₀) (hB : 0 ≤ B) {g : E3 → E}
    (hg : ContDiff ℝ 5 g) (hsupp : Function.support g ⊆ Metric.closedBall (0 : E3) (4 * r₀))
    (hbd : ∀ k ≤ 5, ∀ s : E3, ‖iteratedFDeriv ℝ k g s‖ ≤ B) (ξ : E3) :
    ‖𝓕 g ξ‖ ≤ 64 * 120 * (8 * r₀) ^ 3 * B / (1 + ‖ξ‖) ^ 5 := by
  have hvol : (volume (Metric.closedBall (0 : E3) (4 * r₀))).toReal ≤ (8 * r₀) ^ 3 := by
    have hsub : Metric.closedBall (0 : E3) (4 * r₀) ⊆
        Set.pi Set.univ fun _ : Fin 3 => Icc (-(4 * r₀)) (4 * r₀) := fun s hs m _ =>
      abs_le.1 ((PiLp.norm_apply_le s m).trans (by simpa [Metric.mem_closedBall] using hs))
    have hle := measure_mono hsub
    have hbox : volume (Set.pi Set.univ fun _ : Fin 3 => Icc (-(4 * r₀)) (4 * r₀)) =
        ENNReal.ofReal ((8 * r₀) ^ 3) := by
      rw [← (EuclideanSpace.volume_preserving_measurableEquiv (Fin 3)).measure_preimage
        (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet]
      simp [Measure.volume_pi, Real.volume_Icc, ENNReal.ofReal_pow (by positivity),
        show (4 * r₀ - -(4 * r₀)) = 8 * r₀ by ring]
    rw [← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (8 * r₀) ^ 3)]
    exact ENNReal.toReal_mono (by rw [hbox]; exact ENNReal.ofReal_ne_top) (hle.trans_eq hbox)
  -- Helper: `‖𝓕 h ξ‖ ≤ (8 r₀)^3 * B` for any continuous `h` supported in `closedBall 0 (4 r₀)`
  -- with `‖h s‖ ≤ B`.
  have h0_bound : ∀ (h : E3 → E), Continuous h →
      Function.support h ⊆ Metric.closedBall (0 : E3) (4 * r₀) → (∀ s, ‖h s‖ ≤ B) →
      ‖𝓕 h ξ‖ ≤ (8 * r₀) ^ 3 * B := by
    intro h hcont hs hle
    rw [Real.fourierIntegral_eq]
    calc ‖∫ s : E3, Complex.exp (-(2 * π * inner ℝ s ξ : ℝ) * Complex.I) • h s‖
        ≤ ∫ s : E3, ‖Complex.exp (-(2 * π * inner ℝ s ξ : ℝ) * Complex.I) • h s‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ s in Metric.closedBall (0 : E3) (4 * r₀), ‖h s‖ := by
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
          · refine setIntegral_congr_fun measurableSet_closedBall fun s _ => ?_
            rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
          · intro s hs'
            have h0 : h s = 0 := by by_contra hne; exact hs' (hs hne)
            simp [h0]
      _ ≤ ∫ _ in Metric.closedBall (0 : E3) (4 * r₀), B :=
          setIntegral_mono_on (hcont.norm.integrableOn_compact (isCompact_closedBall _ _))
            (integrableOn_const (by simp [measure_closedBall_lt_top.ne]))
            measurableSet_closedBall fun s _ => hle s
      _ = (volume (Metric.closedBall (0 : E3) (4 * r₀))).toReal * B := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ (8 * r₀) ^ 3 * B := mul_le_mul_of_nonneg_right hvol hB
  -- Order 0 bound: `‖𝓕 g ξ‖ ≤ (8 r₀)^3 * B`
  have hb0 : ‖𝓕 g ξ‖ ≤ (8 * r₀) ^ 3 * B :=
    h0_bound g hg.continuous hsupp fun s => by
      simpa [iteratedFDeriv_zero_eq_comp] using hbd 0 (by omega) s
  -- Order 5 bound along each coordinate `m : Fin 3`: `(2π |ξ m|)^5 ‖𝓕 g ξ‖ ≤ (8 r₀)^3 * B`
  have hb5 : ∀ m : Fin 3, (2 * π * |ξ m|) ^ 5 * ‖𝓕 g ξ‖ ≤ (8 * r₀) ^ 3 * B := by
    intro m
    let d1 : E3 → E := fun s => fderiv ℝ g s (ej m)
    let d2 : E3 → E := fun s => fderiv ℝ d1 s (ej m)
    let d3 : E3 → E := fun s => fderiv ℝ d2 s (ej m)
    let d4 : E3 → E := fun s => fderiv ℝ d3 s (ej m)
    let d5 : E3 → E := fun s => fderiv ℝ d4 s (ej m)
    have hcd1 : ContDiff ℝ 4 d1 := (hg.fderiv_right (m := 4) (by norm_num)).clm_apply contDiff_const
    have hcd2 : ContDiff ℝ 3 d2 :=
      (hcd1.fderiv_right (m := 3) (by norm_num)).clm_apply contDiff_const
    have hcd3 : ContDiff ℝ 2 d3 :=
      (hcd2.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
    have hcd4 : ContDiff ℝ 1 d4 :=
      (hcd3.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hcs0 : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall _ _) hsupp
    have hcs_step : ∀ {h : E3 → E}, Function.support h ⊆ Metric.closedBall (0 : E3) (4 * r₀) →
        Function.support (fun s => fderiv ℝ h s (ej m)) ⊆ Metric.closedBall (0 : E3) (4 * r₀) := by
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
    have hibp1 := fourier_ibp_coord (hg.of_le (by norm_num)) hcs0 m ξ
    have hibp2 := fourier_ibp_coord (hcd1.of_le (by norm_num))
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs1) m ξ
    have hibp3 := fourier_ibp_coord (hcd2.of_le (by norm_num))
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs2) m ξ
    have hibp4 := fourier_ibp_coord (hcd3.of_le (by norm_num))
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs3) m ξ
    have hibp5 := fourier_ibp_coord hcd4
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs4) m ξ
    have hpow : ((((2 * π * ξ m : ℝ) : ℂ) * Complex.I) ^ 5) • 𝓕 g ξ = 𝓕 d5 ξ := by
      rw [pow_succ, mul_smul, hibp1, pow_succ, mul_smul, hibp2, pow_succ, mul_smul, hibp3,
        pow_succ, mul_smul, hibp4, pow_one, hibp5]
    have hnorm_eq : ‖((((2 * π * ξ m : ℝ) : ℂ) * Complex.I) ^ 5) • 𝓕 g ξ‖ =
        (2 * π * |ξ m|) ^ 5 * ‖𝓕 g ξ‖ := by
      rw [norm_smul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    rw [← hnorm_eq, hpow]
    refine h0_bound d5 ((hcd4.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      hs5 fun s => ?_
    -- `‖d5 s‖ = ‖iteratedFDeriv ℝ 5 g s (fun _ => ej m)‖ ≤ ‖iteratedFDeriv ℝ 5 g s‖ * 1^5 ≤ B`
    have hd5_eq : d5 s = iteratedFDeriv ℝ 5 g s (fun _ => ej m) := by
      -- Iterated directional derivative along the constant unit vector `ej m`
      simp only [d5, d4, d3, d2, d1, iteratedFDeriv_succ_apply_left, fderiv_clm_apply]
      rfl
    rw [hd5_eq]
    calc ‖iteratedFDeriv ℝ 5 g s (fun _ => ej m)‖
        ≤ ‖iteratedFDeriv ℝ 5 g s‖ * ∏ _ : Fin 5, ‖ej m‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ B * 1 := by
          simp only [show ‖ej m‖ = 1 by simp [ej], Finset.prod_const_one, mul_one]
          exact hbd 5 le_rfl s
      _ = B := mul_one B
  -- Combine `hb0` and `hb5` via `(1 + ‖ξ‖)^5 ≤ 16 * (1 + 27 * ∑ m, |ξ m|^5)`
  rw [le_div_iff₀ (by positivity)]
  have hmax : ∃ m : Fin 3, ‖ξ‖ ≤ √3 * |ξ m| := by
    by_contra h; push Not at h
    have hsq : ‖ξ‖ ^ 2 < ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs]
      have h0 := pow_lt_pow_left₀ (h 0) (by positivity) two_ne_zero
      have h1 := pow_lt_pow_left₀ (h 1) (by positivity) two_ne_zero
      have h2 := pow_lt_pow_left₀ (h 2) (by positivity) two_ne_zero
      rw [mul_pow, Real.sq_sqrt (by norm_num)] at h0 h1 h2
      linarith
    exact lt_irrefl _ hsq
  obtain ⟨m, hm⟩ := hmax
  have h2pi : 1 ≤ 2 * π / √3 := by
    have : (3 : ℝ) < π := Real.pi_gt_three
    have : √3 ≤ 2 := by rw [show (2 : ℝ) = √4 by norm_num]; exact Real.sqrt_le_sqrt (by norm_num)
    rw [le_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]; linarith
  have hξ_le : ‖ξ‖ ≤ 2 * π * |ξ m| := by
    have h1 := mul_le_mul_of_nonneg_right h2pi (abs_nonneg (ξ m))
    have h2 : 2 * π / √3 * |ξ m| ≤ 2 * π * |ξ m| := by
      have : 1 ≤ √3 := by rw [show (1 : ℝ) = √1 by norm_num]; exact Real.sqrt_le_sqrt (by norm_num)
      have : 2 * π / √3 ≤ 2 * π := div_le_self (by positivity) this
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
    calc ‖ξ‖ ≤ √3 * |ξ m| := hm
      _ ≤ 2 * π * |ξ m| := by
          have : √3 ≤ 2 * π := by
            have := Real.pi_gt_three
            have : √3 ≤ 2 := by
              rw [show (2 : ℝ) = √4 by norm_num]; exact Real.sqrt_le_sqrt (by norm_num)
            linarith
          exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  have hpow5 : (1 + ‖ξ‖) ^ 5 ≤ 16 * (1 + (2 * π * |ξ m|) ^ 5) := by
    have h1 : (1 + ‖ξ‖) ^ 5 ≤ (1 + 2 * π * |ξ m|) ^ 5 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 5
    have h2 : (1 + 2 * π * |ξ m|) ^ 5 ≤ 16 * (1 + (2 * π * |ξ m|) ^ 5) := by
      set t := 2 * π * |ξ m|
      have ht : 0 ≤ t := by positivity
      nlinarith [sq_nonneg (t - 1), sq_nonneg (t ^ 2 - 1), mul_nonneg ht (sq_nonneg (t - 1)),
        mul_nonneg (sq_nonneg t) (sq_nonneg (t - 1)), pow_nonneg ht 3, pow_nonneg ht 4]
    exact h1.trans h2
  calc ‖𝓕 g ξ‖ * (1 + ‖ξ‖) ^ 5
      ≤ ‖𝓕 g ξ‖ * (16 * (1 + (2 * π * |ξ m|) ^ 5)) :=
        mul_le_mul_of_nonneg_left hpow5 (norm_nonneg _)
    _ = 16 * (‖𝓕 g ξ‖ + (2 * π * |ξ m|) ^ 5 * ‖𝓕 g ξ‖) := by ring
    _ ≤ 16 * ((8 * r₀) ^ 3 * B + (8 * r₀) ^ 3 * B) := by gcongr; exact hb5 m
    _ ≤ 64 * 120 * (8 * r₀) ^ 3 * B := by nlinarith [show (0 : ℝ) ≤ (8 * r₀) ^ 3 * B by positivity]

/-- **Real 3D Fourier expansion of `cutSymCLM (α₀ + s) ν - cutSymCLM α₀ ν`**
for `‖s‖ ≤ κ_min / 8`. -/
theorem bend_symbol_fourier_expansion {F κ_min κ_max ε : ℝ} (hF : 1 ≤ F) (hκmin : 0 < κ_min)
    (hκle : κ_min ≤ κ_max) (hε : 0 < ε) :
    ∃ C_G > 0, ∀ (α₀ : E3),
      (∀ θ, κ_min ≤ bendForm (α₀ 0) (α₀ 1) (α₀ 2) (Real.cos θ) (Real.sin θ) ∧
        bendForm (α₀ 0) (α₀ 1) (α₀ 2) (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      ∃ G : E3 → E3 → (S6 →L[ℂ] S6),
        (∀ ν, Continuous (fun ξ => G ξ ν)) ∧
        (∀ ξ, Continuous (fun ν => G ξ ν)) ∧
        (∀ ξ ν, ‖G ξ ν‖ ≤ C_G / ((1 + ‖ξ‖) ^ 5 * √(1 + ‖ν‖ ^ 2))) ∧
        (∀ (s ν : E3), ‖s‖ ≤ κ_min / 8 →
          cutSymCLM F (α₀ 0 + s 0) (α₀ 1 + s 1) (α₀ 2 + s 2) ε ν -
            cutSymCLM F (α₀ 0) (α₀ 1) (α₀ 2) ε ν =
          ∫ ξ : E3, (Complex.exp ((2 * π * inner ℝ s ξ : ℝ) * Complex.I) - 1) • G ξ ν) := by
  obtain ⟨C₅, hC₅, hD5⟩ := norm_iteratedFDeriv_cutSymCLM_le hF hκmin hκle hε
  set r₀ := κ_min / 8
  have hr₀ : 0 < r₀ := by positivity
  have htube : ∀ α₀ s : E3,
      (∀ θ, κ_min ≤ bendForm (α₀ 0) (α₀ 1) (α₀ 2) (Real.cos θ) (Real.sin θ) ∧
        bendForm (α₀ 0) (α₀ 1) (α₀ 2) (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      (∀ m : Fin 3, |s m| ≤ 2 * r₀) →
      ∀ θ, κ_min / 2 ≤ bendForm (α₀ 0 + s 0) (α₀ 1 + s 1) (α₀ 2 + s 2) (Real.cos θ) (Real.sin θ) ∧
        bendForm (α₀ 0 + s 0) (α₀ 1 + s 1) (α₀ 2 + s 2) (Real.cos θ) (Real.sin θ) ≤ 2 * κ_max := by
    intro α₀ s hα₀ hs θ
    have hadd : bendForm (α₀ 0 + s 0) (α₀ 1 + s 1) (α₀ 2 + s 2) (Real.cos θ) (Real.sin θ) =
        bendForm (α₀ 0) (α₀ 1) (α₀ 2) (Real.cos θ) (Real.sin θ) +
        bendForm (s 0) (s 1) (s 2) (Real.cos θ) (Real.sin θ) := by unfold bendForm; ring
    have hpert : |bendForm (s 0) (s 1) (s 2) (Real.cos θ) (Real.sin θ)| ≤ κ_min / 2 := by
      unfold bendForm
      have hc2 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have h2cs : |2 * Real.cos θ * Real.sin θ| ≤ 1 := by
        have : 2 * |Real.cos θ| * |Real.sin θ| ≤ Real.cos θ ^ 2 + Real.sin θ ^ 2 := by
          nlinarith [sq_nonneg (|Real.cos θ| - |Real.sin θ|), sq_abs (Real.cos θ),
            sq_abs (Real.sin θ)]
        rw [abs_mul, abs_mul, abs_two]; linarith
      have h0 : |s 0| ≤ κ_min / 4 := by linarith [hs 0]
      have h1 : |s 1| ≤ κ_min / 4 := by linarith [hs 1]
      have h2 : |s 2| ≤ κ_min / 4 := by linarith [hs 2]
      calc |s 0 * Real.cos θ ^ 2 + 2 * s 2 * Real.cos θ * Real.sin θ + s 1 * Real.sin θ ^ 2|
          ≤ |s 0 * Real.cos θ ^ 2| + |2 * s 2 * Real.cos θ * Real.sin θ| +
              |s 1 * Real.sin θ ^ 2| :=
            (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
        _ ≤ (κ_min / 4) * Real.cos θ ^ 2 + (κ_min / 4) * 1 + (κ_min / 4) * Real.sin θ ^ 2 := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_nonneg (sq_nonneg _),
              show 2 * s 2 * Real.cos θ * Real.sin θ = s 2 * (2 * Real.cos θ * Real.sin θ) by ring,
              abs_mul]
            gcongr
        _ = κ_min / 2 := by nlinarith
    rw [hadd]
    exact ⟨by linarith [(abs_le.1 hpert).1, (hα₀ θ).1],
      by linarith [(abs_le.1 hpert).2, (hα₀ θ).2, hκle]⟩
  obtain ⟨Mχ, hMχ, hχbd⟩ : ∃ Mχ > 0, ∀ k ≤ 5, ∀ s : E3,
      ‖iteratedFDeriv ℝ k (chiBend r₀) s‖ ≤ Mχ := by
    have hcomp : IsCompact (Metric.closedBall (0 : E3) (4 * r₀)) := isCompact_closedBall _ _
    have hex : ∀ k : Fin 6, ∃ Ck ≥ 0, ∀ s : E3, ‖iteratedFDeriv ℝ k.1 (chiBend r₀) s‖ ≤ Ck := by
      intro k
      obtain ⟨Ck, hCk⟩ := hcomp.exists_bound_of_continuousOn
        ((contDiff_chiBend hr₀).continuous_iteratedFDeriv (by simp)).continuousOn
      refine ⟨max Ck 0, le_max_right _ _, fun s => ?_⟩
      by_cases hs : ‖s‖ ≤ 4 * r₀
      · exact (hCk s (by simpa using hs)).trans (le_max_left _ _)
      · have hev : chiBend r₀ =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.1 hs)] with
            t ht
          exact chiBend_eq_zero_of_norm hr₀ ht.le
        rw [hev.iteratedFDeriv_eq]; simp
    choose Ck hCk0 hCk using hex
    refine ⟨(∑ k : Fin 6, Ck k) + 1, by positivity, fun k hk s => ?_⟩
    have h1 := hCk ⟨k, Nat.lt_succ_of_le hk⟩ s
    have h2 : Ck ⟨k, Nat.lt_succ_of_le hk⟩ ≤ ∑ j : Fin 6, Ck j :=
      Finset.single_le_sum (fun j _ => hCk0 j) (Finset.mem_univ _)
    linarith
  set B_leib : ℝ := 64 * Mχ * (2 * C₅)
  set C_G : ℝ := 64 * 120 * (8 * r₀) ^ 3 * B_leib
  have hCG : 0 < C_G := by positivity
  refine ⟨C_G, hCG, fun α₀ hα₀ => ?_⟩
  let f : E3 → E3 → (S6 →L[ℂ] S6) := fun s ν =>
    chiBend r₀ s • (cutSymCLM F (α₀ 0 + s 0) (α₀ 1 + s 1) (α₀ 2 + s 2) ε ν -
      cutSymCLM F (α₀ 0) (α₀ 1) (α₀ 2) ε ν)
  let G : E3 → E3 → (S6 →L[ℂ] S6) := fun ξ ν => 𝓕 (fun s => f s ν) ξ
  have hf_supp : ∀ ν, Function.support (fun s => f s ν) ⊆ Metric.closedBall (0 : E3) (4 * r₀) := by
    intro ν s hs
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    exact hs (by simp [f, chiBend_eq_zero_of_norm hr₀ (not_le.1 hgt)])
  have hf_c5 : ∀ ν, ContDiff ℝ 5 (fun s => f s ν) := by
    intro ν
    rw [contDiff_iff_contDiffAt]
    intro s
    by_cases hs : ∀ m : Fin 3, |s m| < 2 * r₀
    · have hmem := htube α₀ s hα₀ (fun m => (hs m).le)
      have hcd := (hD5 (α₀ + s) hmem ν).1
      have hshift : ContDiffAt ℝ 5 (fun t : E3 => cutSymCLM F (α₀ 0 + t 0) (α₀ 1 + t 1)
          (α₀ 2 + t 2) ε ν) s :=
        hcd.comp s ((contDiffAt_const.add contDiffAt_id))
      exact ((contDiff_chiBend hr₀).contDiffAt.of_le (by simp)).smul (hshift.sub contDiffAt_const)
    · push Not at hs
      obtain ⟨m, hm⟩ := hs
      by_cases hgt : 2 * r₀ < |s m|
      · have hev : (fun t => f t ν) =ᶠ[𝓝 s] fun _ => 0 := by
          have hop : IsOpen {t : E3 | 2 * r₀ < |t m|} :=
            isOpen_lt continuous_const (continuous_abs.comp (EuclideanSpace.proj m).continuous)
          filter_upwards [hop.mem_nhds hgt] with t ht
          simp [f, chiBend_eq_zero_of_coord hr₀ ht.le]
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · -- Boundary point `|s m| = 2 * r₀`: still inside the tube (`|s m| ≤ 2 * r₀`), wait:
        -- if ALL coordinates satisfy `|s k| ≤ 2 * r₀`, `hD5` STILL holds at `α₀ + s`!
        -- If some other coordinate has `|s k| > 2 * r₀`, `f =ᶠ 0` on a nbhd!
        by_cases hall : ∀ k : Fin 3, |s k| ≤ 2 * r₀
        · have hmem := htube α₀ s hα₀ hall
          have hcd := (hD5 (α₀ + s) hmem ν).1
          have hshift : ContDiffAt ℝ 5 (fun t : E3 => cutSymCLM F (α₀ 0 + t 0) (α₀ 1 + t 1)
              (α₀ 2 + t 2) ε ν) s :=
            hcd.comp s (contDiffAt_const.add contDiffAt_id)
          exact ((contDiff_chiBend hr₀).contDiffAt.of_le (by simp)).smul
            (hshift.sub contDiffAt_const)
        · push Not at hall
          obtain ⟨k, hk⟩ := hall
          have hev : (fun t => f t ν) =ᶠ[𝓝 s] fun _ => 0 := by
            have hop : IsOpen {t : E3 | 2 * r₀ < |t k|} :=
              isOpen_lt continuous_const (continuous_abs.comp (EuclideanSpace.proj k).continuous)
            filter_upwards [hop.mem_nhds hk] with t ht
            simp [f, chiBend_eq_zero_of_coord hr₀ ht.le]
          exact contDiffAt_const.congr_of_eventuallyEq hev
  have hf_bd : ∀ ν k (_ : k ≤ 5) (s : E3),
      ‖iteratedFDeriv ℝ k (fun t => f t ν) s‖ ≤ B_leib / √(1 + ‖ν‖ ^ 2) := by
    intro ν k hk s
    by_cases hall : ∀ m : Fin 3, |s m| ≤ 2 * r₀
    · have hmem := htube α₀ s hα₀ hall
      have hcd1 :=
        (contDiff_chiBend hr₀).contDiffAt (x := s) |>.of_le (by simp : (k : WithTop ℕ∞) ≤ ∞)
      have hcd2 : ContDiffAt ℝ k (fun t : E3 =>
          cutSymCLM F (α₀ 0 + t 0) (α₀ 1 + t 1) (α₀ 2 + t 2) ε ν -
          cutSymCLM F (α₀ 0) (α₀ 1) (α₀ 2) ε ν) s :=
        (((hD5 (α₀ + s) hmem ν).1.comp s (contDiffAt_const.add contDiffAt_id)).sub
          contDiffAt_const).of_le (by exact_mod_cast hk)
      have hleib := norm_iteratedFDeriv_smul_le hcd1 hcd2 (n := k) le_rfl
      refine hleib.trans ?_
      have hsum : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (chiBend r₀) s‖ *
          ‖iteratedFDeriv ℝ (k - i) (fun t : E3 =>
            cutSymCLM F (α₀ 0 + t 0) (α₀ 1 + t 1) (α₀ 2 + t 2) ε ν -
            cutSymCLM F (α₀ 0) (α₀ 1) (α₀ 2) ε ν) s‖ ≤
          (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * (Mχ * (2 * C₅ / √(1 + ‖ν‖ ^ 2))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi => ?_
        have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have h1 := hχbd i (hik.trans hk) s
        have h2 : ‖iteratedFDeriv ℝ (k - i) (fun t : E3 =>
            cutSymCLM F (α₀ 0 + t 0) (α₀ 1 + t 1) (α₀ 2 + t 2) ε ν -
            cutSymCLM F (α₀ 0) (α₀ 1) (α₀ 2) ε ν) s‖ ≤ 2 * C₅ / √(1 + ‖ν‖ ^ 2) := by
          cases hki : k - i with
          | zero =>
            rw [iteratedFDeriv_zero_eq_comp]
            have ha := (hD5 (α₀ + s) hmem ν).2 0 (by omega)
            have hb := (hD5 α₀ (htube α₀ 0 hα₀ (fun _ => by simp; positivity)) ν).2 0 (by omega)
            rw [iteratedFDeriv_zero_eq_comp] at ha hb
            simp only [LinearIsometryEquiv.norm_map, Function.comp_apply] at ha hb ⊢
            exact (norm_sub_le _ _).trans (by linarith)
          | succ m =>
            have hm5 : m + 1 ≤ 5 := by omega
            have hsub : iteratedFDeriv ℝ (m + 1) (fun t : E3 =>
                cutSymCLM F (α₀ 0 + t 0) (α₀ 1 + t 1) (α₀ 2 + t 2) ε ν -
                cutSymCLM F (α₀ 0) (α₀ 1) (α₀ 2) ε ν) s =
                iteratedFDeriv ℝ (m + 1) (fun a : E3 =>
                  cutSymCLM F (a 0) (a 1) (a 2) ε ν) (α₀ + s) := by
              rw [iteratedFDeriv_sub_const (Nat.succ_ne_zero m),
                iteratedFDeriv_comp_add_left]
            rw [hsub]
            have ha := (hD5 (α₀ + s) hmem ν).2 (m + 1) hm5
            linarith [show (0 : ℝ) ≤ C₅ / √(1 + ‖ν‖ ^ 2) by positivity]
        calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (chiBend r₀) s‖ * _
            ≤ (k.choose i : ℝ) * Mχ * (2 * C₅ / √(1 + ‖ν‖ ^ 2)) := by gcongr
          _ = (k.choose i : ℝ) * (Mχ * (2 * C₅ / √(1 + ‖ν‖ ^ 2))) := by ring
      have hbin : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) ≤ 64 := by
        have : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) = (2 : ℝ) ^ k := by
          exact_mod_cast Nat.sum_range_choose k
        rw [this]
        calc (2 : ℝ) ^ k ≤ (2 : ℝ) ^ 5 := pow_le_pow_right₀ (by norm_num) hk
          _ ≤ 64 := by norm_num
      refine hsum.trans ?_
      simp only [B_leib, mul_div_assoc']
      have : 0 ≤ Mχ * (2 * C₅ / √(1 + ‖ν‖ ^ 2)) := by positivity
      nlinarith
    · push Not at hall
      obtain ⟨m, hm⟩ := hall
      have hev : (fun t => f t ν) =ᶠ[𝓝 s] fun _ => 0 := by
        have hop : IsOpen {t : E3 | 2 * r₀ < |t m|} :=
          isOpen_lt continuous_const (continuous_abs.comp (EuclideanSpace.proj m).continuous)
        filter_upwards [hop.mem_nhds hm] with t ht
        simp [f, chiBend_eq_zero_of_coord hr₀ ht.le]
      rw [hev.iteratedFDeriv_eq]; simp; positivity
  have hG_bd : ∀ ξ ν, ‖G ξ ν‖ ≤ C_G / ((1 + ‖ξ‖) ^ 5 * √(1 + ‖ν‖ ^ 2)) := by
    intro ξ ν
    have h := norm_fourier_compact_C5_le hr₀ (by positivity) (hf_c5 ν) (hf_supp ν) (hf_bd ν) ξ
    simpa [C_G, div_div, mul_comm, mul_assoc, mul_left_comm] using h
  have hG_int : ∀ ν, Integrable (fun ξ : E3 => G ξ ν) := by
    intro ν
    have hdom : Integrable (fun ξ : E3 => C_G / ((1 + ‖ξ‖) ^ 5 * √(1 + ‖ν‖ ^ 2))) := by
      have h1 : Integrable (fun ξ : E3 => (1 : ℝ) / (1 + ‖ξ‖) ^ 5) := by
        have hdef : (fun ξ : E3 => (1 : ℝ) / (1 + ‖ξ‖) ^ 5) =
            fun ξ => (fun r : ℝ => 1 / (1 + r) ^ 5) ‖ξ‖ := rfl
        rw [hdef, integrable_fun_norm_addHaar volume]
        have hsp : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
        rw [hsp, integrableOn_union]
        refine ⟨ContinuousOn.integrableOn_Icc (by fun_prop) |>.mono_set Ioc_subset_Icc_self, ?_⟩
        refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).mono'
          (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).2
            (Filter.Eventually.of_forall fun r hr => ?_))
        have hr0 : 0 < r := zero_lt_one.trans hr
        simp only [Module.finrank_fin_fun, Nat.reduceSub, smul_eq_mul,
          Real.norm_of_nonneg (by positivity)]
        rw [Real.rpow_neg hr0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          ← one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have : r ^ 5 ≤ (1 + r) ^ 5 := pow_le_pow_left₀ hr0.le (by linarith) 5
        nlinarith [pow_nonneg hr0.le 5]
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        h1.const_mul (C_G / √(1 + ‖ν‖ ^ 2))
    refine hdom.mono' (Real.continuous_fourierIntegral
      ((hf_c5 ν).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
        (hf_supp ν)))).aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => hG_bd ξ ν)
  refine ⟨G, ?_, ?_, hG_bd, ?_⟩
  · intro ν
    exact Real.continuous_fourierIntegral ((hf_c5 ν).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) (hf_supp ν)))
  · intro ξ
    -- Continuous in `ν` by dominated convergence on `closedBall 0 (4 r₀)`
    refine MeasureTheory.continuous_of_dominated
      (bound := fun s => (Metric.closedBall (0 : E3) (4 * r₀)).indicator (fun _ => B_leib) s)
      (fun ν => ((Complex.continuous_exp.comp (by fun_prop)).smul
        (hf_c5 ν).continuous).aestronglyMeasurable)
      (fun ν => Filter.Eventually.of_forall fun s => ?_)
      (integrable_const B_leib |>.indicator measurableSet_closedBall)
      (Filter.Eventually.of_forall fun s => ?_)
    · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
      by_cases hs : s ∈ Metric.closedBall (0 : E3) (4 * r₀)
      · rw [Set.indicator_of_mem hs]
        have h0 := hf_bd ν 0 (by omega) s
        rw [iteratedFDeriv_zero_eq_comp] at h0
        simp only [LinearIsometryEquiv.norm_map, Function.comp_apply] at h0
        have hge : (1 : ℝ) ≤ √(1 + ‖ν‖ ^ 2) := by
          rw [Real.one_le_sqrt]; nlinarith [sq_nonneg ‖ν‖]
        exact h0.trans (div_le_self (by positivity) hge)
      · rw [Set.indicator_of_notMem hs]
        have h0 : f s ν = 0 := by by_contra hne; exact hs (hf_supp ν hne)
        simp [h0]
    · by_cases hall : ∀ m : Fin 3, |s m| ≤ 2 * r₀
      · have hc1 := continuous_cutSymCLM_nu hF hκmin hκle hε (htube α₀ s hα₀ hall)
        have hc0 := continuous_cutSymCLM_nu hF hκmin hκle hε
          (htube α₀ 0 hα₀ (fun _ => by simp; positivity))
        exact continuous_const.smul (continuous_const.smul (hc1.sub hc0))
      · push Not at hall
        obtain ⟨m, hm⟩ := hall
        have h0 : ∀ ν, f s ν = 0 := fun ν => by simp [f, chiBend_eq_zero_of_coord hr₀ hm.le]
        simp_rw [h0]; exact continuous_const
  · intro s ν hs
    have hcb1 : chiBend r₀ s = 1 := chiBend_eq_one hr₀ fun m => (PiLp.norm_apply_le s m).trans hs
    have hf_int : Integrable (fun t => f t ν) :=
      (hf_c5 ν).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) (hf_supp ν))
    have hinv := (hf_c5 ν).continuous.fourierInv_fourier_eq hf_int (hG_int ν)
    have hinv_s := congrFun hinv s
    have hinv_0 := congrFun hinv 0
    rw [Real.fourierIntegralInv_eq] at hinv_s hinv_0
    have hf0 : f 0 ν = 0 := by simp [f]
    have hfs : f s ν = cutSymCLM F (α₀ 0 + s 0) (α₀ 1 + s 1) (α₀ 2 + s 2) ε ν -
        cutSymCLM F (α₀ 0) (α₀ 1) (α₀ 2) ε ν := by simp [f, hcb1]
    rw [← hfs, ← sub_zero (f s ν), ← hf0, ← hinv_s, ← hinv_0]
    have hint_s : Integrable (fun ξ : E3 =>
        Complex.exp ((2 * π * inner ℝ s ξ : ℝ) * Complex.I) • G ξ ν) :=
      (hG_int ν).norm.mono' (by fun_prop) (Filter.Eventually.of_forall fun ξ => by
        rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
    have hint_0 : Integrable (fun ξ : E3 => G ξ ν) := hG_int ν
    simpa [Real.fourierChar_apply, inner_zero_left, sub_smul] using
      (integral_sub hint_s hint_0).symm

end BendFourierExpand

/-! ## Section 2: `C¹` Complex Multipliers & Main `E_frame` Bound (`cutNormalOp_eframe_boxH1_le`) -/

section EFrameBound

/-- Bounded measurable complex multiplier `m • f` on `L2 = Lp ℂ 2 volume`. -/
def mulOpC {m : E3 → ℂ} (hm : Measurable m) {M : ℝ} (hb : ∀ z, ‖m z‖ ≤ M) : L2 →L[ℂ] L2 :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ((Lp.memLp f).of_le (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
          (Filter.Eventually.of_forall fun z => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _))).toLp
          (fun z => m z * f z)
      map_add' := fun f g => Lp.ext (by
        filter_upwards [MemLp.coeFn_toLp _, MemLp.coeFn_toLp _, MemLp.coeFn_toLp _,
          Lp.coeFn_add f g, Lp.coeFn_add _ _] with z h1 h2 h3 h4 h5
        rw [h5, Pi.add_apply, h1, h2, h3, h4, Pi.add_apply, mul_add])
      map_smul' := fun a f => Lp.ext (by
        filter_upwards [MemLp.coeFn_toLp _, MemLp.coeFn_toLp _, Lp.coeFn_smul a f,
          Lp.coeFn_smul a _] with z h1 h2 h3 h4
        rw [RingHom.id_apply, h4, Pi.smul_apply, h1, h2, h3, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]; ring) }
    (max M 0) fun f => by
      have hM0 : 0 ≤ max M 0 := le_max_right _ _
      rw [Lp.norm_toLp, Lp.norm_def]
      have hle : eLpNorm (fun z => m z * f z) 2 volume ≤
          eLpNorm (fun z => (max M 0) • (f : E3 → ℂ) z) 2 volume :=
        eLpNorm_mono_ae (Filter.Eventually.of_forall fun z => by
          rw [norm_mul, norm_smul, Real.norm_of_nonneg hM0]
          exact mul_le_mul_of_nonneg_right ((hb z).trans (le_max_left _ _)) (norm_nonneg _))
      have hsc := eLpNorm_const_smul (max M 0) (f : E3 → ℂ) (p := 2) (μ := volume)
      rw [Real.enorm_eq_ofReal hM0] at hsc
      have hfin : eLpNorm (f : E3 → ℂ) 2 volume ≠ ⊤ := (Lp.memLp f).eLpNorm_ne_top
      calc (eLpNorm (fun z => m z * f z) 2 volume).toReal
          ≤ (ENNReal.ofReal (max M 0) * eLpNorm (f : E3 → ℂ) 2 volume).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) (hle.trans hsc.le)
        _ = max M 0 * (eLpNorm (f : E3 → ℂ) 2 volume).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0]

lemma mulOpC_ae {m : E3 → ℂ} (hm : Measurable m) {M : ℝ} (hb : ∀ z, ‖m z‖ ≤ M) (f : L2) :
    (mulOpC hm hb f : E3 → ℂ) =ᵐ[volume] fun z => m z * f z :=
  MemLp.coeFn_toLp _

lemma norm_mulOpC_le {m : E3 → ℂ} (hm : Measurable m) {M : ℝ} (hb : ∀ z, ‖m z‖ ≤ M) (f : L2) :
    ‖mulOpC hm hb f‖ ≤ M * ‖f‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0)
  simpa [max_eq_left hM] using (mulOpC hm hb).le_opNorm f

/-- Integrability of `‖ξ‖ / (1 + ‖ξ‖)^5` on `ℝ³`. -/
lemma integrable_norm_div_one_add_pow5 :
    Integrable (fun ξ : E3 => ‖ξ‖ / (1 + ‖ξ‖) ^ 5) := by
  have hdef : (fun ξ : E3 => ‖ξ‖ / (1 + ‖ξ‖) ^ 5) =
      fun ξ => (fun r : ℝ => r / (1 + r) ^ 5) ‖ξ‖ := rfl
  rw [hdef, integrable_fun_norm_addHaar volume]
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit, integrableOn_union]
  refine ⟨ContinuousOn.integrableOn_Icc (by fun_prop) |>.mono_set Ioc_subset_Icc_self, ?_⟩
  refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).mono'
    (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun r hr => ?_))
  have hr0 : 0 < r := zero_lt_one.trans hr
  simp only [Module.finrank_fin_fun, Nat.reduceSub, smul_eq_mul,
    Real.norm_of_nonneg (by positivity)]
  rw [Real.rpow_neg hr0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    ← one_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h1 : r ^ 5 ≤ (1 + r) ^ 5 := pow_le_pow_left₀ hr0.le (by linarith) 5
  nlinarith [pow_nonneg hr0.le 5]

/-- Product-rule gradient bound for `m(Z) = φ(Z) * (exp(2π i ⟨β Z, ξ⟩) - 1)`. -/
lemma norm_fderiv_mul_exp_le {φ : E3 → ℝ} {β : E3 → E3} {Gφ R Mβ Lβ x : ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφ0 : ∀ Z, |φ Z| ≤ 1) (hφ1 : ∀ Z, ‖fderiv ℝ φ Z‖ ≤ Gφ / R)
    (hβ : ContDiff ℝ 1 β) {ξ Z : E3} (hDβZ : ‖fderiv ℝ β Z‖ ≤ Lβ * x)
    (hexp : ‖Complex.exp ((2 * π * inner ℝ (β Z) ξ : ℝ) * Complex.I) - 1‖ ≤
      2 * π * ‖ξ‖ * Mβ * x * R) :
    ‖fderiv ℝ (fun Z' : E3 =>
        (φ Z' : ℂ) * (Complex.exp ((2 * π * inner ℝ (β Z') ξ : ℝ) * Complex.I) - 1)) Z‖ ≤
      (Gφ / R) * (2 * π * ‖ξ‖ * Mβ * x * R) + 1 * (2 * π * ‖ξ‖ * (Lβ * x)) := by
  set E : E3 → ℂ := fun Z' => Complex.exp ((2 * π * inner ℝ (β Z') ξ : ℝ) * Complex.I) - 1
  have hdφ : HasFDerivAt (fun Z' => (φ Z' : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ φ Z)) Z :=
    Complex.ofRealCLM.hasFDerivAt.comp Z ((hφ.differentiable one_ne_zero Z).hasFDerivAt)
  have hdE : HasFDerivAt E
      ((Complex.exp ((2 * π * inner ℝ (β Z) ξ : ℝ) * Complex.I) * Complex.I) •
        (Complex.ofRealCLM.comp ((2 * π : ℝ) • ((innerSL ℝ ξ).comp (fderiv ℝ β Z))))) Z := by
    have h1 : HasFDerivAt (fun Z' => 2 * π * inner ℝ (β Z') ξ)
        ((2 * π : ℝ) • ((innerSL ℝ ξ).comp (fderiv ℝ β Z))) Z :=
      ((innerSL ℝ ξ).hasFDerivAt.comp Z ((hβ.differentiable one_ne_zero Z).hasFDerivAt)).const_mul
        (2 * π)
    have h2 : HasFDerivAt (fun Z' => ((2 * π * inner ℝ (β Z') ξ : ℝ) : ℂ) * Complex.I)
        (Complex.I • (Complex.ofRealCLM.comp ((2 * π : ℝ) •
          ((innerSL ℝ ξ).comp (fderiv ℝ β Z))))) Z := by
      simpa [smul_comm] using (Complex.ofRealCLM.hasFDerivAt.comp Z h1).mul_const Complex.I
    have h3 := (h2.cexp).sub_const 1
    refine h3.congr_fderiv ?_
    ext v; simp [mul_assoc, mul_comm, mul_left_comm]
  have hprod := hdφ.mul hdE
  rw [hprod.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by
    have hG : 0 ≤ Gφ / R := (norm_nonneg _).trans (hφ1 Z)
    have hL : 0 ≤ Lβ * x := (norm_nonneg _).trans hDβZ
    have hE : 0 ≤ 2 * π * ‖ξ‖ * Mβ * x * R := (norm_nonneg _).trans hexp
    positivity) fun v => ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real]
    calc ‖E Z‖ * ‖fderiv ℝ φ Z v‖
        ≤ (2 * π * ‖ξ‖ * Mβ * x * R) * (‖fderiv ℝ φ Z‖ * ‖v‖) := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ (2 * π * ‖ξ‖ * Mβ * x * R) * ((Gφ / R) * ‖v‖) := by
          gcongr; exact hφ1 Z
      _ = (Gφ / R) * (2 * π * ‖ξ‖ * Mβ * x * R) * ‖v‖ := by ring
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_I, one_mul, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    have hinn : |inner ℝ ξ (fderiv ℝ β Z v)| ≤ ‖ξ‖ * (Lβ * x) * ‖v‖ := by
      calc |inner ℝ ξ (fderiv ℝ β Z v)| ≤ ‖ξ‖ * ‖fderiv ℝ β Z v‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖ξ‖ * (‖fderiv ℝ β Z‖ * ‖v‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖ξ‖ * ((Lβ * x) * ‖v‖) := by gcongr
        _ = ‖ξ‖ * (Lβ * x) * ‖v‖ := by ring
    calc |φ Z| * (2 * π * |inner ℝ ξ (fderiv ℝ β Z v)|)
        ≤ 1 * (2 * π * (‖ξ‖ * (Lβ * x) * ‖v‖)) := by gcongr; exact hφ0 Z
      _ = 1 * (2 * π * ‖ξ‖ * (Lβ * x)) * ‖v‖ := by ring

/-- **`C¹` bounded complex multiplier on an `H¹` function `h : L2`**:
`‖⟪(∂_{ej j} ψ).toLp 2, mulOpC m h⟫‖ ≤ (M₁ + 2π M₀) * B * ‖ψ.toLp 2‖`. -/
lemma weak_deriv_mul_le {m : E3 → ℂ} {M₀ M₁ : ℝ} (hm : ContDiff ℝ 1 m)
    (hM₀ : ∀ z, ‖m z‖ ≤ M₀) (hM₁ : ∀ z, ‖fderiv ℝ m z‖ ≤ M₁)
    (h : L2) {B : ℝ} (hB : 0 ≤ B)
    (hH1 : WInt (halfWeight 1) (𝓕₂ h) ∧ wSq (halfWeight 1) (𝓕₂ h) ≤ B ^ 2)
    (j : Fin 3) (ψ : 𝓢(E3, ℂ)) :
    ‖⟪(∂_{ej j} ψ).toLp 2, mulOpC hm.continuous.measurable hM₀ h⟫‖ ≤
      (M₁ + 2 * π * M₀) * B * ‖ψ.toLp 2‖ := by
  have hM₀0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0)
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
  -- On every Schwartz function `φ : 𝓢(E3, ℂ)`, 1D integration by parts gives
  -- `⟪∂_j ψ, m φ⟫ = -⟪ψ, (∂_j m) φ + m (∂_j φ)⟫`, hence
  -- `‖⟪∂_j ψ, m φ⟫‖ ≤ (M₁ ‖φ‖ + M₀ ‖∂_j φ‖) ‖ψ‖`.
  have hschwartz : ∀ φ : 𝓢(E3, ℂ),
      ‖⟪(∂_{ej j} ψ).toLp 2, mulOpC hm.continuous.measurable hM₀ (φ.toLp 2)⟫‖ ≤
        (M₁ * ‖φ.toLp 2‖ + M₀ * ‖(∂_{ej j} φ).toLp 2‖) * ‖ψ.toLp 2‖ := by
    intro φ
    have hprod_ibp : ⟪(∂_{ej j} ψ).toLp 2, mulOpC hm.continuous.measurable hM₀ (φ.toLp 2)⟫ =
        -(∫ z : E3, conj (ψ z) * (fderiv ℝ m z (ej j) * φ z + m z * (∂_{ej j} φ) z)) := by
      rw [L2.inner_def]
      have hlhs : ∫ z : E3, ⟪((∂_{ej j} ψ).toLp 2 : E3 → ℂ) z,
            (mulOpC hm.continuous.measurable hM₀ (φ.toLp 2) : E3 → ℂ) z⟫_ℂ =
          ∫ z : E3, conj ((∂_{ej j} ψ) z) * (m z * φ z) := by
        refine integral_congr_ae ?_
        filter_upwards [(∂_{ej j} ψ).coeFn_toLp 2 volume,
          mulOpC_ae hm.continuous.measurable hM₀ (φ.toLp 2), φ.coeFn_toLp 2 volume] with z h1 h2 h3
        rw [h1, h2, h3, RCLike.inner_apply', mul_comm]
      rw [hlhs]
      -- Total derivative of `t ↦ conj(ψ(z + t e_j)) * m(z + t e_j) * φ(z + t e_j)` integrates to 0
      -- along each line in direction `ej j` (via `volume_preserving_piFinSuccAbove`).
      have hInt1 : Integrable (fun z : E3 => conj ((∂_{ej j} ψ) z) * (m z * φ z)) := by
        have h1 := ((∂_{ej j} ψ).memLp 2 volume).integrable_mul (φ.memLp 2 volume)
        refine (h1.norm.const_mul M₀).mono' (by fun_prop) (Filter.Eventually.of_forall fun z => ?_)
        rw [norm_mul, norm_mul, RCLike.norm_conj]
        calc ‖(∂_{ej j} ψ) z‖ * (‖m z‖ * ‖φ z‖)
            ≤ ‖(∂_{ej j} ψ) z‖ * (M₀ * ‖φ z‖) := by gcongr; exact hM₀ z
          _ = M₀ * ‖(∂_{ej j} ψ) z * φ z‖ := by rw [norm_mul]; ring
      have hInt2 : Integrable (fun z : E3 =>
          conj (ψ z) * (fderiv ℝ m z (ej j) * φ z + m z * (∂_{ej j} φ) z)) := by
        have hA := (ψ.memLp 2 volume).integrable_mul (φ.memLp 2 volume)
        have hB' := (ψ.memLp 2 volume).integrable_mul ((∂_{ej j} φ).memLp 2 volume)
        refine ((hA.norm.const_mul M₁).add (hB'.norm.const_mul M₀)).mono'
          (((Complex.continuous_conj.comp ψ.continuous).mul
            (((hm.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul φ.continuous |>.add
              (hm.continuous.mul (∂_{ej j} φ).continuous))).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun z => ?_)
        rw [norm_mul, RCLike.norm_conj]
        have hdm : ‖fderiv ℝ m z (ej j)‖ ≤ M₁ := by
          calc ‖fderiv ℝ m z (ej j)‖ ≤ ‖fderiv ℝ m z‖ * ‖ej j‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ M₁ * 1 := by
              simp only [show ‖ej j‖ = 1 by simp [ej]]
              exact mul_le_mul_of_nonneg_right (hM₁ z) zero_le_one
            _ = M₁ := mul_one _
        calc ‖ψ z‖ * ‖fderiv ℝ m z (ej j) * φ z + m z * (∂_{ej j} φ) z‖
            ≤ ‖ψ z‖ * (‖fderiv ℝ m z (ej j)‖ * ‖φ z‖ + ‖m z‖ * ‖(∂_{ej j} φ) z‖) := by
              gcongr; exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
          _ ≤ ‖ψ z‖ * (M₁ * ‖φ z‖ + M₀ * ‖(∂_{ej j} φ) z‖) := by gcongr; exact hM₀ z
          _ = M₁ * ‖ψ z * φ z‖ + M₀ * ‖ψ z * (∂_{ej j} φ) z‖ := by rw [norm_mul, norm_mul]; ring
      suffices hzero : ∫ z : E3, (conj ((∂_{ej j} ψ) z) * (m z * φ z) +
          conj (ψ z) * (fderiv ℝ m z (ej j) * φ z + m z * (∂_{ej j} φ) z)) = 0 by
        rw [integral_add hInt1 hInt2] at hzero
        exact eq_neg_of_add_eq_zero_left hzero
      let φE := (EuclideanSpace.volume_preserving_measurableEquiv (Fin 3)).trans
        (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) j)
      rw [← φE.symm.integral_comp φE.symm.measurableEmbedding,
        MeasureTheory.integral_prod_symm _
          (φE.symm.integrable_comp_of_integrable (hInt1.add hInt2))]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
      set z₀ := φE.symm (0, y)
      have hslice : ∀ t : ℝ, φE.symm (t, y) = z₀ + t • ej j := fun t => by
        ext i; by_cases hi : i = j
        · subst hi; simp [φE, ej, z₀]
        · simp [φE, ej, hi, Pi.single_eq_of_ne hi, z₀]
      simp_rw [hslice]
      have hderiv : ∀ t : ℝ, HasDerivAt (fun r : ℝ => conj (ψ (z₀ + r • ej j)) *
            (m (z₀ + r • ej j) * φ (z₀ + r • ej j)))
          (conj ((∂_{ej j} ψ) (z₀ + t • ej j)) * (m (z₀ + t • ej j) * φ (z₀ + t • ej j)) +
            conj (ψ (z₀ + t • ej j)) * (fderiv ℝ m (z₀ + t • ej j) (ej j) * φ (z₀ + t • ej j) +
              m (z₀ + t • ej j) * (∂_{ej j} φ) (z₀ + t • ej j))) t := by
        intro t
        have hline : HasDerivAt (fun r : ℝ => z₀ + r • ej j) (ej j) t := by
          simpa using (hasDerivAt_id t).smul_const (ej j) |>.const_add z₀
        have hdψ : HasDerivAt (fun r => conj (ψ (z₀ + r • ej j)))
            (conj ((∂_{ej j} ψ) (z₀ + t • ej j))) t := by
          have h1 := ((ψ.differentiableAt).hasFDerivAt.comp_hasDerivAt t hline)
          have h2 := Complex.conjCLE.hasDerivAt.comp t h1
          simpa [LineDeriv.lineDerivOp_apply_eq_fderiv] using h2
        have hdm : HasDerivAt (fun r => m (z₀ + r • ej j))
            (fderiv ℝ m (z₀ + t • ej j) (ej j)) t :=
          ((hm.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t hline
        have hdφ : HasDerivAt (fun r => φ (z₀ + r • ej j)) ((∂_{ej j} φ) (z₀ + t • ej j)) t := by
          simpa [LineDeriv.lineDerivOp_apply_eq_fderiv] using
            (φ.differentiableAt.hasFDerivAt.comp_hasDerivAt t hline)
        exact (hdψ.mul (hdm.mul hdφ)).congr_deriv (by ring)
      have h1d_int : Integrable (fun t : ℝ => conj (ψ (z₀ + t • ej j)) *
          (m (z₀ + t • ej j) * φ (z₀ + t • ej j))) := by
        -- Schwartz rapid decay on the line `z₀ + t • ej j`
        obtain ⟨C, hC⟩ := ψ.decay' 0 2
        have hdom : Integrable (fun t : ℝ => C * (M₀ * ‖φ (z₀ + t • ej j)‖) / (1 + t ^ 2)) := by
          obtain ⟨Cφ, hCφ⟩ := φ.decay' 0 0
          have hbd_φ : ∀ t, ‖φ (z₀ + t • ej j)‖ ≤ Cφ := fun t => by simpa using hCφ (z₀ + t • ej j)
          exact (integrable_inv_one_add_sq.const_mul (C * (M₀ * Cφ))).mono' (by fun_prop)
            (Filter.Eventually.of_forall fun t => by
              rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
              gcongr; exact hbd_φ t)
        refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
        rw [norm_mul, norm_mul, RCLike.norm_conj]
        have hψt : (1 + t ^ 2) * ‖ψ (z₀ + t • ej j)‖ ≤ C := by
          have := hC (z₀ + t • ej j)
          have hnt : t ^ 2 ≤ ‖z₀ + t • ej j‖ ^ 2 + ‖z₀‖ ^ 2 * 2 + 1 := by
            nlinarith [norm_nonneg (z₀ + t • ej j), norm_nonneg z₀]
          -- Simpler: use `(1 + ‖z‖)^2 ≥ 1 + t^2` when `z₀ ⊥ ej j`! Notice `z₀ j = 0`!
          have hz0j : z₀ j = 0 := by simp [z₀, φE]
          have hnorm_ge : t ^ 2 ≤ ‖z₀ + t • ej j‖ ^ 2 := by
            have := PiLp.norm_apply_le (z₀ + t • ej j) j
            simp only [Pi.add_apply, Pi.smul_apply, hz0j, zero_add, ej, EuclideanSpace.single_apply,
              ↓reduceIte, smul_eq_mul, mul_one, Real.norm_eq_abs] at this
            nlinarith [sq_abs t, abs_nonneg t, norm_nonneg (z₀ + t • ej j)]
          have : 1 + t ^ 2 ≤ (1 + ‖z₀ + t • ej j‖) ^ 2 := by nlinarith [norm_nonneg (z₀ + t • ej j)]
          calc (1 + t ^ 2) * ‖ψ (z₀ + t • ej j)‖
              ≤ (1 + ‖z₀ + t • ej j‖) ^ 2 * ‖ψ (z₀ + t • ej j)‖ :=
                mul_le_mul_of_nonneg_right this (norm_nonneg _)
            _ ≤ C := by simpa using hC (z₀ + t • ej j)
        rw [le_div_iff₀ (by positivity)]
        calc ‖ψ (z₀ + t • ej j)‖ * (‖m (z₀ + t • ej j)‖ * ‖φ (z₀ + t • ej j)‖) * (1 + t ^ 2)
            = ((1 + t ^ 2) * ‖ψ (z₀ + t • ej j)‖) *
                (‖m (z₀ + t • ej j)‖ * ‖φ (z₀ + t • ej j)‖) := by
              ring
          _ ≤ C * (M₀ * ‖φ (z₀ + t • ej j)‖) := by gcongr; exact hM₀ _
      have h1d_int' : Integrable (fun t : ℝ =>
          conj ((∂_{ej j} ψ) (z₀ + t • ej j)) * (m (z₀ + t • ej j) * φ (z₀ + t • ej j)) +
          conj (ψ (z₀ + t • ej j)) * (fderiv ℝ m (z₀ + t • ej j) (ej j) * φ (z₀ + t • ej j) +
            m (z₀ + t • ej j) * (∂_{ej j} φ) (z₀ + t • ej j))) := by
        -- Same `1 / (1 + t^2)` domination from Schwartz rapid decay of `ψ` and `∂_{ej j} ψ`!
        obtain ⟨C1, hC1⟩ := (∂_{ej j} ψ).decay' 0 2
        obtain ⟨C2, hC2⟩ := ψ.decay' 0 2
        obtain ⟨D1, hD1⟩ := φ.decay' 0 0
        obtain ⟨D2, hD2⟩ := (∂_{ej j} φ).decay' 0 0
        have hz0j : z₀ j = 0 := by simp [z₀, φE]
        refine (integrable_inv_one_add_sq.const_mul (C1 * M₀ * D1 + C2 * (M₁ * D1 + M₀ * D2))).mono'
          (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
        have hnorm_ge : 1 + t ^ 2 ≤ (1 + ‖z₀ + t • ej j‖) ^ 2 := by
          have := PiLp.norm_apply_le (z₀ + t • ej j) j
          simp only [Pi.add_apply, Pi.smul_apply, hz0j, zero_add, ej, EuclideanSpace.single_apply,
            ↓reduceIte, smul_eq_mul, mul_one, Real.norm_eq_abs] at this
          nlinarith [sq_abs t, abs_nonneg t, norm_nonneg (z₀ + t • ej j)]
        have hp1 : ‖(∂_{ej j} ψ) (z₀ + t • ej j)‖ ≤ C1 / (1 + t ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          exact (mul_le_mul_of_nonneg_left hnorm_ge (norm_nonneg _)).trans
            (by simpa [mul_comm] using hC1 (z₀ + t • ej j))
        have hp2 : ‖ψ (z₀ + t • ej j)‖ ≤ C2 / (1 + t ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          exact (mul_le_mul_of_nonneg_left hnorm_ge (norm_nonneg _)).trans
            (by simpa [mul_comm] using hC2 (z₀ + t • ej j))
        have hdm : ‖fderiv ℝ m (z₀ + t • ej j) (ej j)‖ ≤ M₁ := by
          calc _ ≤ ‖fderiv ℝ m (z₀ + t • ej j)‖ * ‖ej j‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ M₁ * 1 := by
              simp only [show ‖ej j‖ = 1 by simp [ej]]
              exact mul_le_mul_of_nonneg_right (hM₁ _) zero_le_one
            _ = M₁ := mul_one _
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, RCLike.norm_conj, norm_mul, RCLike.norm_conj]
        have hq : ‖fderiv ℝ m (z₀ + t • ej j) (ej j) * φ (z₀ + t • ej j) +
            m (z₀ + t • ej j) * (∂_{ej j} φ) (z₀ + t • ej j)‖ ≤ M₁ * D1 + M₀ * D2 := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul]
            exact mul_le_mul hdm (by simpa using hD1 (z₀ + t • ej j)) (norm_nonneg _) hM₁0
          · rw [norm_mul]
            exact mul_le_mul (hM₀ _) (by simpa using hD2 (z₀ + t • ej j)) (norm_nonneg _) hM₀0
        calc _ ≤ (C1 / (1 + t ^ 2)) * (M₀ * D1) + (C2 / (1 + t ^ 2)) * (M₁ * D1 + M₀ * D2) := by
              gcongr; exact hM₀ _; simpa using hD1 (z₀ + t • ej j)
          _ = (C1 * M₀ * D1 + C2 * (M₁ * D1 + M₀ * D2)) * (1 + t ^ 2)⁻¹ := by ring
      exact MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hderiv h1d_int' h1d_int
    rw [hprod_ibp, norm_neg]
    -- Cauchy-Schwarz on `∫ conj(ψ) * ((∂_j m) φ + m (∂_j φ))`
    have hcs := norm_inner_le_norm (ψ.toLp 2)
      (mulOpC ((hm.continuous_fderiv one_ne_zero).clm_apply continuous_const).measurable
        (fun z => (ContinuousLinearMap.le_opNorm _ _).trans (by
          simp only [show ‖ej j‖ = 1 by simp [ej], mul_one]; exact hM₁ z)) (φ.toLp 2) +
        mulOpC hm.continuous.measurable hM₀ ((∂_{ej j} φ).toLp 2))
    have heq : ⟪ψ.toLp 2,
        mulOpC ((hm.continuous_fderiv one_ne_zero).clm_apply continuous_const).measurable
          (fun z => (ContinuousLinearMap.le_opNorm _ _).trans (by
            simp only [show ‖ej j‖ = 1 by simp [ej], mul_one]; exact hM₁ z)) (φ.toLp 2) +
          mulOpC hm.continuous.measurable hM₀ ((∂_{ej j} φ).toLp 2)⟫_ℂ =
        ∫ z : E3, conj (ψ z) * (fderiv ℝ m z (ej j) * φ z + m z * (∂_{ej j} φ) z) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ψ.coeFn_toLp 2 volume, Lp.coeFn_add _ _,
        mulOpC_ae _ _ (φ.toLp 2), mulOpC_ae _ _ ((∂_{ej j} φ).toLp 2),
        φ.coeFn_toLp 2 volume, (∂_{ej j} φ).coeFn_toLp 2 volume] with z h1 h2 h3 h4 h5 h6
      rw [h1, h2, Pi.add_apply, h3, h4, h5, h6, RCLike.inner_apply', mul_comm]
    rw [← heq]
    calc ‖⟪ψ.toLp 2, _⟫_ℂ‖ ≤ ‖ψ.toLp 2‖ * ‖_‖ := hcs
      _ ≤ ‖ψ.toLp 2‖ * (M₁ * ‖φ.toLp 2‖ + M₀ * ‖(∂_{ej j} φ).toLp 2‖) := by
          gcongr
          exact (norm_add_le _ _).trans (add_le_add (norm_mulOpC_le _ _ _) (norm_mulOpC_le _ _ _))
      _ = (M₁ * ‖φ.toLp 2‖ + M₀ * ‖(∂_{ej j} φ).toLp 2‖) * ‖ψ.toLp 2‖ := by ring
  -- Approximate `𝓕₂ h` in weighted `L²((halfWeight 1)² dν)` by Schwartz functions `χ_n`
  -- (`φ_n := 𝓕⁻ χ_n`), so `φ_n → h` in `L²` and `‖φ_n‖ ≤ B + ε`, `‖∂_j φ_n‖ ≤ 2 B + ε`!
  set μw : Measure E3 := volume.withDensity fun ν => ENNReal.ofReal (halfWeight 1 ν ^ 2)
  have hfin_comp : IsFiniteMeasureOnCompacts μw := by
    refine ⟨fun K hK => ?_⟩
    rw [withDensity_apply _ hK.measurableSet]
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      ((by unfold halfWeight; fun_prop : Continuous fun ν => halfWeight 1 ν ^ 2).continuousOn)
    calc ∫⁻ ν in K, ENNReal.ofReal (halfWeight 1 ν ^ 2)
        ≤ ∫⁻ _ in K, ENNReal.ofReal C := setLIntegral_mono measurable_const fun ν hν =>
          ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by simpa using hC ν hν))
      _ = ENNReal.ofReal C * volume K := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top
  -- Approximate `𝓕₂ h` in `L²(μw)` using `Lp.dense_hasCompactSupport_contDiff`
  have hmem_w : MemLp (𝓕₂ h : E3 → ℂ) 2 μw := by
    rw [memLp_two_iff_integrable_sq_norm
      ((Lp.aestronglyMeasurable (𝓕₂ h)).mono_ac (withDensity_absolutelyContinuous _ _))]
    rw [integrable_withDensity_iff_integrable_mul₀
      (ENNReal.measurable_ofReal.comp
        (by unfold halfWeight; fun_prop :
          Continuous fun ν => halfWeight 1 ν ^ 2).measurable).aemeasurable
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simpa [WInt, mul_pow, mul_comm, ENNReal.toReal_ofReal (sq_nonneg _)] using hH1.1
  set Hw : Lp ℂ 2 μw := hmem_w.toLp (𝓕₂ h)
  have hHw_norm : ‖Hw‖ ≤ B := by
    have hsq : ‖Hw‖ ^ 2 = wSq (halfWeight 1) (𝓕₂ h) := by
      rw [Lp.norm_toLp, L2.norm_sq_eq_integral, wSq]
      rw [integral_withDensity_eq_integral_toReal_smul
        (ENNReal.measurable_ofReal.comp
          (by unfold halfWeight; fun_prop : Continuous fun ν => halfWeight 1 ν ^ 2).measurable)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ν => ?_)
      simp [ENNReal.toReal_ofReal (sq_nonneg _), mul_pow, smul_eq_mul]
    exact le_of_sq_le_sq (hsq.symm ▸ hH1.2) hB
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hD := MeasureTheory.Lp.dense_hasCompactSupport_contDiff (E := E3) (F := ℂ) (μ := μw) (p := 2)
    ENNReal.ofNat_ne_top
  set Dden := (M₁ + 2 * π * M₀ + 1) * (‖ψ.toLp 2‖ + ‖(∂_{ej j} ψ).toLp 2‖ + 1) + 1
  have hDden : 0 < Dden := by positivity
  set ε' := δ / Dden
  have hε' : 0 < ε' := by positivity
  obtain ⟨g, ⟨θ, hgθ, hθc, hθd⟩, hdist⟩ :=
    Metric.mem_closure_iff.1 (hD.closure_eq ▸ mem_univ Hw) ε' hε'
  let χ : 𝓢(E3, ℂ) := hθc.toSchwartzMap hθd
  let φ : 𝓢(E3, ℂ) := 𝓕⁻ χ
  have hφ_sub : ‖φ.toLp 2 - h‖ ≤ ε' := by
    rw [← (𝓕₂).norm_map, map_sub, SchwartzMap.toLp_fourier_eq,
      FourierTransform.fourier_fourierInv_eq]
    have hle_meas : volume ≤ μw := by
      intro s hs
      rw [withDensity_apply _ hs]
      calc volume s = ∫⁻ _ in s, (1 : ℝ≥0∞) := (setLIntegral_one s).symm
        _ ≤ ∫⁻ ν in s, ENNReal.ofReal (halfWeight 1 ν ^ 2) :=
            setLIntegral_mono (by fun_prop) fun ν _ => by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (by
                unfold halfWeight; rw [Real.sq_sqrt (by positivity)]
                nlinarith [sq_nonneg ‖ν‖])
    calc ‖χ.toLp 2 - 𝓕₂ h‖ ≤ ‖g - Hw‖ := by
          rw [Lp.norm_def, Lp.norm_def]
          refine ENNReal.toReal_mono (Lp.memLp (g - Hw)).eLpNorm_ne_top ?_
          refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_mono_measure _ hle_meas)
          filter_upwards [Lp.coeFn_sub (χ.toLp 2) (𝓕₂ h), χ.coeFn_toLp 2 volume,
            Lp.coeFn_sub g Hw |> (withDensity_absolutelyContinuous _ _).ae_le,
            hgθ |> (withDensity_absolutelyContinuous _ _).ae_le,
            hmem_w.coeFn_toLp |> (withDensity_absolutelyContinuous _ _).ae_le]
            with ν a1 a2 a3 a4 a5
          rw [a1, a3, Pi.sub_apply, Pi.sub_apply, a2, a4, a5]; rfl
      _ = dist g Hw := (dist_eq_norm _ _).symm
      _ ≤ ε' := by rw [dist_comm]; exact hdist.le
  have hφ_norm : ‖φ.toLp 2‖ ≤ B + ε' := by
    calc ‖φ.toLp 2‖ ≤ ‖g‖ := by
          rw [← (𝓕₂).norm_map, SchwartzMap.toLp_fourier_eq,
            FourierTransform.fourier_fourierInv_eq]
          have hle_meas : volume ≤ μw := by
            intro s hs; rw [withDensity_apply _ hs]
            calc volume s = ∫⁻ _ in s, (1 : ℝ≥0∞) := (setLIntegral_one s).symm
              _ ≤ ∫⁻ ν in s, ENNReal.ofReal (halfWeight 1 ν ^ 2) :=
                  setLIntegral_mono (by fun_prop) fun ν _ => by
                    rw [← ENNReal.ofReal_one]
                    exact ENNReal.ofReal_le_ofReal (by
                      unfold halfWeight; rw [Real.sq_sqrt (by positivity)]
                      nlinarith [sq_nonneg ‖ν‖])
          rw [Lp.norm_def, Lp.norm_def]
          refine ENNReal.toReal_mono (Lp.memLp g).eLpNorm_ne_top ?_
          refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_mono_measure _ hle_meas)
          filter_upwards [χ.coeFn_toLp 2 volume,
            hgθ |> (withDensity_absolutelyContinuous _ _).ae_le] with ν a1 a2
          rw [a1, a2]; rfl
      _ ≤ ‖Hw‖ + dist g Hw := by rw [dist_eq_norm]; exact norm_le_insert' g Hw
      _ ≤ B + ε' := by rw [dist_comm] at hdist; linarith
  have hdφ_norm : ‖(∂_{ej j} φ).toLp 2‖ ≤ 2 * (B + ε') := by
    -- By Plancherel: `‖∂_{ej j} φ‖ = ‖2π i ν_j • χ‖ ≤ 2 ‖halfWeight 1 • χ‖ = 2 ‖g‖ ≤ 2 (B + ε')`!
    rw [← (𝓕₂).norm_map, SchwartzMap.toLp_fourier_eq, SchwartzMap.fourier_lineDerivOp_eq]
    have hsq : ‖((2 * π * Complex.I) •
          smulLeftCLM ℂ (fun ν : E3 => inner ℝ ν (ej j)) (𝓕 φ)).toLp 2‖ ^ 2 ≤
        (2 * ‖g‖) ^ 2 := by
      have hhw_meas : Measurable fun ν : E3 => ENNReal.ofReal (halfWeight 1 ν ^ 2) :=
        ENNReal.measurable_ofReal.comp
          (by unfold halfWeight; fun_prop : Continuous fun ν => halfWeight 1 ν ^ 2).measurable
      rw [L2.norm_sq_eq_integral, mul_pow, L2.norm_sq_eq_integral, ← integral_const_mul,
        integral_withDensity_eq_integral_toReal_smul hhw_meas
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_mono_ae (Lp.memLp _ |>.integrable_norm_pow two_ne_zero)
        (((Lp.memLp g).integrable_norm_pow two_ne_zero |> fun hi => by
          rw [integrable_withDensity_iff_integrable_mul₀ hhw_meas.aemeasurable
            (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
          simpa [smul_eq_mul] using hi.const_mul (2 ^ 2 : ℝ))) ?_
      filter_upwards [SchwartzMap.coeFn_toLp _ 2 volume,
        hgθ |> (withDensity_absolutelyContinuous _ _).ae_le] with ν h1 h2
      rw [h1, h2, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
      simp only [SchwartzMap.smul_apply,
        smulLeftCLM_apply_apply (Function.hasTemperateGrowth_inner_left _),
        FourierTransform.fourier_fourierInv_eq, norm_mul, norm_smul, Complex.norm_real,
        Complex.norm_I, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      have hνj : |inner ℝ ν (ej j)| ≤ ‖ν‖ := by
        simpa [show ‖ej j‖ = 1 by simp [ej]] using abs_real_inner_le_norm ν (ej j)
      have hhw : (2 * π * |inner ℝ ν (ej j)|) ^ 2 ≤ 4 * halfWeight 1 ν ^ 2 := by
        unfold halfWeight; rw [Real.sq_sqrt (by positivity)]
        have : |inner ℝ ν (ej j)| ^ 2 ≤ ‖ν‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hνj 2
        nlinarith [sq_nonneg Real.pi]
      have hθ : (χ : E3 → ℂ) ν = θ ν := rfl
      rw [hθ, mul_pow, mul_pow]
      nlinarith [sq_nonneg ‖θ ν‖]
    have hnorm_le : ‖((2 * π * Complex.I) •
          smulLeftCLM ℂ (fun ν : E3 => inner ℝ ν (ej j)) (𝓕 φ)).toLp 2‖ ≤ 2 * ‖g‖ :=
      le_of_sq_le_sq hsq (by positivity)
    have hg_le : ‖g‖ ≤ B + ε' := by
      calc ‖g‖ ≤ ‖Hw‖ + dist g Hw := by rw [dist_eq_norm]; exact norm_le_insert' g Hw
        _ ≤ B + ε' := by rw [dist_comm] at hdist; linarith
    linarith
  -- Triangle inequality between `h` and `φ.toLp 2`
  have htri : ‖⟪(∂_{ej j} ψ).toLp 2, mulOpC hm.continuous.measurable hM₀ h⟫‖ ≤
      ‖⟪(∂_{ej j} ψ).toLp 2, mulOpC hm.continuous.measurable hM₀ (φ.toLp 2)⟫‖ +
      ‖⟪(∂_{ej j} ψ).toLp 2, mulOpC hm.continuous.measurable hM₀ (h - φ.toLp 2)⟫‖ := by
    have : h = φ.toLp 2 + (h - φ.toLp 2) := by abel
    conv_lhs => rw [this, map_add, inner_add_right]
    exact norm_add_le _ _
  have herr : ‖⟪(∂_{ej j} ψ).toLp 2, mulOpC hm.continuous.measurable hM₀ (h - φ.toLp 2)⟫‖ ≤
      ‖(∂_{ej j} ψ).toLp 2‖ * M₀ * ε' := by
    calc _ ≤ ‖(∂_{ej j} ψ).toLp 2‖ * ‖mulOpC hm.continuous.measurable hM₀ (h - φ.toLp 2)‖ :=
          norm_inner_le_norm _ _
      _ ≤ ‖(∂_{ej j} ψ).toLp 2‖ * (M₀ * ‖h - φ.toLp 2‖) := by gcongr; exact norm_mulOpC_le _ _ _
      _ ≤ ‖(∂_{ej j} ψ).toLp 2‖ * (M₀ * ε') := by rw [norm_sub_rev]; gcongr
      _ = ‖(∂_{ej j} ψ).toLp 2‖ * M₀ * ε' := by ring
  have hpi1 : (2 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
  have hcoeff_le : (M₁ + 2 * M₀) * ‖ψ.toLp 2‖ + ‖(∂_{ej j} ψ).toLp 2‖ * M₀ ≤ Dden := by
    dsimp only [Dden]
    nlinarith [norm_nonneg (ψ.toLp 2), norm_nonneg ((∂_{ej j} ψ).toLp 2), hM₀_nn, hM₁_nn]
  have hrem_le : ((M₁ + 2 * M₀) * ‖ψ.toLp 2‖ + ‖(∂_{ej j} ψ).toLp 2‖ * M₀) * ε' ≤ δ := by
    calc _ ≤ Dden * ε' := by gcongr
      _ = δ := mul_div_cancel₀ δ hDden.ne'
  have hsch := hschwartz φ
  have hsch2 : (M₁ * ‖φ.toLp 2‖ + M₀ * ‖(∂_{ej j} φ).toLp 2‖) * ‖ψ.toLp 2‖ ≤
      (M₁ + 2 * M₀) * B * ‖ψ.toLp 2‖ + (M₁ + 2 * M₀) * ‖ψ.toLp 2‖ * ε' := by
    nlinarith [norm_nonneg (ψ.toLp 2), hM₀_nn, hM₁_nn, hφ_norm, hdφ_norm]
  have hB2 : (M₁ + 2 * M₀) * B * ‖ψ.toLp 2‖ ≤ (M₁ + 2 * π * M₀) * B * ‖ψ.toLp 2‖ := by
    nlinarith [norm_nonneg (ψ.toLp 2), hB, hM₀_nn, hpi1]
  linarith [htri, hsch, hsch2, herr, hrem_le, hB2]

/-- Fourier-side symbol multiplication `w ↦ (ν ↦ G ξ ν (fourierS6 w ν))` in `L2S`. -/
lemma memLp_mulSymL2 {G : E3 → E3 → (S6 →L[ℂ] S6)} {C_G : ℝ}
    (hGν : ∀ ξ, Continuous (fun ν => G ξ ν))
    (hGbd : ∀ ξ ν, ‖G ξ ν‖ ≤ C_G / ((1 + ‖ξ‖) ^ 5 * √(1 + ‖ν‖ ^ 2)))
    (ξ : E3) (w : L2S) :
    MemLp (fun ν => G ξ ν (fourierS6 w ν)) 2 volume := by
  have haesm : AEStronglyMeasurable (fun ν => G ξ ν (fourierS6 w ν)) volume :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((hGν ξ).aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable (fourierS6 w)))
  have hC0 : 0 ≤ C_G / (1 + ‖ξ‖) ^ 5 := by
    have h0 := (norm_nonneg (G ξ 0)).trans (hGbd ξ 0)
    simpa using h0
  refine (Lp.memLp (fourierS6 w)).of_le_mul (c := C_G / (1 + ‖ξ‖) ^ 5) haesm
    (Filter.Eventually.of_forall fun ν => ?_)
  have hsq1 : (1 : ℝ) ≤ √(1 + ‖ν‖ ^ 2) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖ν‖])
  have hle : ‖G ξ ν‖ ≤ C_G / (1 + ‖ξ‖) ^ 5 := by
    refine (hGbd ξ ν).trans ?_
    rw [div_mul_eq_div_div]
    exact div_le_self hC0 hsq1
  exact (G ξ ν).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

def mulSymL2 {G : E3 → E3 → (S6 →L[ℂ] S6)} {C_G : ℝ}
    (hGν : ∀ ξ, Continuous (fun ν => G ξ ν))
    (hGbd : ∀ ξ ν, ‖G ξ ν‖ ≤ C_G / ((1 + ‖ξ‖) ^ 5 * √(1 + ‖ν‖ ^ 2)))
    (ξ : E3) (w : L2S) : L2S :=
  (memLp_mulSymL2 hGν hGbd ξ w).toLp _

lemma wSq_mulSymL2_le {G : E3 → E3 → (S6 →L[ℂ] S6)} {C_G : ℝ} (hCG : 0 < C_G)
    (hGν : ∀ ξ, Continuous (fun ν => G ξ ν))
    (hGbd : ∀ ξ ν, ‖G ξ ν‖ ≤ C_G / ((1 + ‖ξ‖) ^ 5 * √(1 + ‖ν‖ ^ 2)))
    (ξ : E3) (w : L2S) (i : Fin 6) :
    WInt (halfWeight 1) (𝓕₂ (comp i (fourierS6.symm (mulSymL2 hGν hGbd ξ w)))) ∧
    wSq (halfWeight 1) (𝓕₂ (comp i (fourierS6.symm (mulSymL2 hGν hGbd ξ w)))) ≤
      (π * C_G / (1 + ‖ξ‖) ^ 5 * ‖w‖) ^ 2 := by
  set h := fourierS6.symm (mulSymL2 hGν hGbd ξ w)
  have hae : (𝓕₂ (comp i h) : E3 → ℂ) =ᵐ[volume] fun ν => (G ξ ν (fourierS6 w ν)) i := by
    have h1 := ScatCutOpL23D.comp_fourierS6_ae h i
    have h2 : (fourierS6 h : E3 → S6) =ᵐ[volume] fun ν => G ξ ν (fourierS6 w ν) := by
      dsimp only [h]
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact MemLp.coeFn_toLp _
    filter_upwards [h1, h2] with ν a1 a2
    rw [a1, a2]
  have hhw : ∀ ν : E3, halfWeight 1 ν ≤ π * √(1 + ‖ν‖ ^ 2) := fun ν => by
    unfold halfWeight
    have h1 : 1 + π ^ 2 * ‖ν‖ ^ 2 ≤ π ^ 2 * (1 + ‖ν‖ ^ 2) := by
      nlinarith [Real.pi_gt_three, sq_nonneg ‖ν‖]
    calc √(1 + π ^ 2 * ‖ν‖ ^ 2) ≤ √(π ^ 2 * (1 + ‖ν‖ ^ 2)) := Real.sqrt_le_sqrt h1
      _ = π * √(1 + ‖ν‖ ^ 2) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq Real.pi_pos.le]
  have hpt : ∀ᵐ ν ∂volume,
      ‖(halfWeight 1 ν * ‖(𝓕₂ (comp i h) : E3 → ℂ) ν‖) ^ 2‖ ≤
        (π * C_G / (1 + ‖ξ‖) ^ 5) ^ 2 * ‖(fourierS6 w : E3 → S6) ν‖ ^ 2 := by
    filter_upwards [hae] with ν hν
    rw [Real.norm_of_nonneg (sq_nonneg _), hν]
    have hsq_pos : 0 < √(1 + ‖ν‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
    have h1 : ‖(G ξ ν (fourierS6 w ν)) i‖ ≤ ‖G ξ ν (fourierS6 w ν)‖ :=
      EuclideanSpace.norm_proj_le i _
    have h2 : halfWeight 1 ν * ‖(G ξ ν (fourierS6 w ν)) i‖ ≤
        (π * C_G / (1 + ‖ξ‖) ^ 5) * ‖(fourierS6 w : E3 → S6) ν‖ := by
      calc halfWeight 1 ν * ‖(G ξ ν (fourierS6 w ν)) i‖
          ≤ (π * √(1 + ‖ν‖ ^ 2)) * (‖G ξ ν‖ * ‖(fourierS6 w : E3 → S6) ν‖) := by
            gcongr; exact hhw ν; exact h1.trans ((G ξ ν).le_opNorm _)
        _ ≤ (π * √(1 + ‖ν‖ ^ 2)) *
              (C_G / ((1 + ‖ξ‖) ^ 5 * √(1 + ‖ν‖ ^ 2)) * ‖(fourierS6 w : E3 → S6) ν‖) := by
            gcongr; exact hGbd ξ ν
        _ = (π * C_G / (1 + ‖ξ‖) ^ 5) * ‖(fourierS6 w : E3 → S6) ν‖ := by
            field_simp [hsq_pos.ne']
    have hsq := pow_le_pow_left₀ (by positivity) h2 2
    rwa [mul_pow] at hsq
  have hdom : Integrable (fun ν : E3 =>
      (π * C_G / (1 + ‖ξ‖) ^ 5) ^ 2 * ‖(fourierS6 w : E3 → S6) ν‖ ^ 2) :=
    ((Lp.memLp (fourierS6 w)).integrable_norm_pow two_ne_zero).const_mul _
  have hwint : WInt (halfWeight 1) (𝓕₂ (comp i h)) := by
    refine hdom.mono' ?_ hpt
    have hhw_c : Continuous (halfWeight 1) := by unfold halfWeight; fun_prop
    exact (hhw_c.aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (𝓕₂ (comp i h))).norm).pow 2
  refine ⟨hwint, ?_⟩
  unfold wSq
  calc ∫ ν : E3, (halfWeight 1 ν * ‖(𝓕₂ (comp i h) : E3 → ℂ) ν‖) ^ 2
      ≤ ∫ ν : E3, (π * C_G / (1 + ‖ξ‖) ^ 5) ^ 2 * ‖(fourierS6 w : E3 → S6) ν‖ ^ 2 := by
        refine integral_mono_ae hwint hdom ?_
        filter_upwards [hpt] with ν hν
        rwa [Real.norm_of_nonneg (sq_nonneg _)] at hν
    _ = (π * C_G / (1 + ‖ξ‖) ^ 5) ^ 2 * ∫ ν : E3, ‖(fourierS6 w : E3 → S6) ν‖ ^ 2 :=
        integral_const_mul _ _
    _ = (π * C_G / (1 + ‖ξ‖) ^ 5) ^ 2 * ‖fourierS6 w‖ ^ 2 := by
        rw [FrozenHodgeGrad3D.norm_sq_eq_integral]
    _ = (π * C_G / (1 + ‖ξ‖) ^ 5 * ‖w‖) ^ 2 := by rw [fourierS6.norm_map, mul_pow]

lemma norm_comp_mulSymL2_le {G : E3 → E3 → (S6 →L[ℂ] S6)} {C_G : ℝ} (hCG : 0 < C_G)
    (hGν : ∀ ξ, Continuous (fun ν => G ξ ν))
    (hGbd : ∀ ξ ν, ‖G ξ ν‖ ≤ C_G / ((1 + ‖ξ‖) ^ 5 * √(1 + ‖ν‖ ^ 2)))
    (ξ : E3) (w : L2S) (i : Fin 6) :
    ‖comp i (fourierS6.symm (mulSymL2 hGν hGbd ξ w))‖ ≤ C_G / (1 + ‖ξ‖) ^ 5 * ‖w‖ := by
  have hcomp_le : ‖comp i (fourierS6.symm (mulSymL2 hGν hGbd ξ w))‖ ≤
      ‖fourierS6.symm (mulSymL2 hGν hGbd ξ w)‖ := by
    have h1 := (EuclideanSpace.proj (𝕜 := ℂ) i).norm_compLp_le
      (fourierS6.symm (mulSymL2 hGν hGbd ξ w))
    have hproj : ‖EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 6) i‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        simpa using EuclideanSpace.norm_proj_le i v
    exact h1.trans (by nlinarith [norm_nonneg (fourierS6.symm (mulSymL2 hGν hGbd ξ w))])
  refine hcomp_le.trans ?_
  rw [LinearIsometryEquiv.norm_map]
  have hsq : ‖mulSymL2 hGν hGbd ξ w‖ ^ 2 ≤ (C_G / (1 + ‖ξ‖) ^ 5 * ‖w‖) ^ 2 := by
    rw [FrozenHodgeGrad3D.norm_sq_eq_integral, mul_pow, ← fourierS6.norm_map w,
      FrozenHodgeGrad3D.norm_sq_eq_integral, ← integral_const_mul]
    rw [integral_congr_ae ((MemLp.coeFn_toLp _).mono fun ν h => by rw [h])]
    refine integral_mono ((memLp_mulSymL2 hGν hGbd ξ w).integrable_norm_pow two_ne_zero)
      (((Lp.memLp (fourierS6 w)).integrable_norm_pow two_ne_zero).const_mul _) fun ν => ?_
    have hsq1 : (1 : ℝ) ≤ √(1 + ‖ν‖ ^ 2) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖ν‖])
    have hle : ‖G ξ ν‖ ≤ C_G / (1 + ‖ξ‖) ^ 5 := by
      refine (hGbd ξ ν).trans ?_
      rw [div_mul_eq_div_div]; exact div_le_self (by positivity) hsq1
    have h1 : ‖G ξ ν (fourierS6 w ν)‖ ≤ C_G / (1 + ‖ξ‖) ^ 5 * ‖fourierS6 w ν‖ :=
      (G ξ ν).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rwa [mul_pow] at h2
  exact le_of_sq_le_sq hsq (by positivity)

/-- Continuity (hence `AEStronglyMeasurable`) of `ξ ↦ mulOpC (m ξ) (comp i (h_ξ ξ))` in `L2`. -/
lemma continuous_eframe_integrand {G : E3 → E3 → (S6 →L[ℂ] S6)} {C_G : ℝ} (hCG : 0 < C_G)
    (hGξ : ∀ ν, Continuous (fun ξ => G ξ ν))
    (hGν : ∀ ξ, Continuous (fun ν => G ξ ν))
    (hGbd : ∀ ξ ν, ‖G ξ ν‖ ≤ C_G / ((1 + ‖ξ‖) ^ 5 * √(1 + ‖ν‖ ^ 2)))
    {φ : E3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ0 : ∀ Z, |φ Z| ≤ 1)
    {β : E3 → E3} (hβ : ContDiff ℝ 1 β) (w : L2S) (i : Fin 6) :
    Continuous (fun ξ : E3 =>
      mulOpC
        (((Complex.ofRealCLM.contDiff.comp hφ).mul
          ((Complex.contDiff_exp.comp
            ((Complex.ofRealCLM.contDiff.comp
              (((innerSL ℝ ξ).contDiff.comp hβ).const_mul (2 * π))).mul contDiff_const)).sub
            contDiff_const)).continuous.measurable)
        (fun Z => show
            ‖(φ Z : ℂ) * (Complex.exp ((2 * π * inner ℝ (β Z) ξ : ℝ) * Complex.I) - 1)‖ ≤ 2 by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc |φ Z| * ‖Complex.exp ((2 * π * inner ℝ (β Z) ξ : ℝ) * Complex.I) - 1‖
              ≤ 1 * (‖Complex.exp ((2 * π * inner ℝ (β Z) ξ : ℝ) * Complex.I)‖ + ‖(1 : ℂ)‖) := by
                gcongr; exact hφ0 Z; exact norm_sub_le _ _
            _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)
        (comp i (fourierS6.symm (mulSymL2 hGν hGbd ξ w)))) := by
  have hmul_cont : Continuous (fun ξ : E3 => mulSymL2 hGν hGbd ξ w) := by
    rw [continuous_iff_continuousAt]
    intro ξ₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    have htend : Filter.Tendsto (fun ξ : E3 =>
        ∫ ν : E3, ‖G ξ ν (fourierS6 w ν) - G ξ₀ ν (fourierS6 w ν)‖ ^ 2) (𝓝 ξ₀) (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ν : E3, (0 : ℝ) := by simp
      rw [h0]
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun ν => (2 * C_G) ^ 2 * ‖(fourierS6 w : E3 → S6) ν‖ ^ 2) ?_ ?_
        (((Lp.memLp (fourierS6 w)).integrable_norm_pow two_ne_zero).const_mul _) ?_
      · exact Filter.Eventually.of_forall fun ξ =>
          ((memLp_mulSymL2 hGν hGbd ξ w).aestronglyMeasurable.sub
            (memLp_mulSymL2 hGν hGbd ξ₀ w).aestronglyMeasurable).norm.pow 2
      · refine Filter.Eventually.of_forall fun ξ => Filter.Eventually.of_forall fun ν => ?_
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hle : ∀ ξ', ‖G ξ' ν‖ ≤ C_G := fun ξ' => by
          refine (hGbd ξ' ν).trans ?_
          have hden : (1 : ℝ) ≤ (1 + ‖ξ'‖) ^ 5 * √(1 + ‖ν‖ ^ 2) := by
            have h1 : (1 : ℝ) ≤ (1 + ‖ξ'‖) ^ 5 := one_le_pow₀ (by linarith [norm_nonneg ξ'])
            have h2 : (1 : ℝ) ≤ √(1 + ‖ν‖ ^ 2) := by
              rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖ν‖])
            nlinarith
          exact div_le_self hCG.le hden
        have hsub : ‖G ξ ν (fourierS6 w ν) - G ξ₀ ν (fourierS6 w ν)‖ ≤
            2 * C_G * ‖(fourierS6 w : E3 → S6) ν‖ := by
          calc _ ≤ ‖G ξ ν (fourierS6 w ν)‖ + ‖G ξ₀ ν (fourierS6 w ν)‖ := norm_sub_le _ _
            _ ≤ C_G * ‖(fourierS6 w : E3 → S6) ν‖ + C_G * ‖(fourierS6 w : E3 → S6) ν‖ :=
                add_le_add ((G ξ ν).le_opNorm _ |>.trans (by gcongr; exact hle ξ))
                  ((G ξ₀ ν).le_opNorm _ |>.trans (by gcongr; exact hle ξ₀))
            _ = 2 * C_G * ‖(fourierS6 w : E3 → S6) ν‖ := by ring
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hsub 2
        rwa [mul_pow] at hsq
      · refine Filter.Eventually.of_forall fun ν => ?_
        have hc : Continuous (fun ξ => ‖G ξ ν (fourierS6 w ν) - G ξ₀ ν (fourierS6 w ν)‖ ^ 2) :=
          ((((hGξ ν).clm_apply continuous_const).sub continuous_const).norm).pow 2
        simpa using hc.continuousAt.tendsto
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds.1 htend (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨δ, hδ, fun {ξ} hξ => ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖mulSymL2 hGν hGbd ξ w - mulSymL2 hGν hGbd ξ₀ w‖ ^ 2 =
        ∫ ν : E3, ‖G ξ ν (fourierS6 w ν) - G ξ₀ ν (fourierS6 w ν)‖ ^ 2 := by
      rw [FrozenHodgeGrad3D.norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (mulSymL2 hGν hGbd ξ w) (mulSymL2 hGν hGbd ξ₀ w),
        (memLp_mulSymL2 hGν hGbd ξ w).coeFn_toLp,
        (memLp_mulSymL2 hGν hGbd ξ₀ w).coeFn_toLp] with ν a1 a2 a3
      rw [a1, Pi.sub_apply, a2, a3]
    have hlt := hball hξ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hlt
    rw [← hsq] at hlt
    nlinarith [norm_nonneg (mulSymL2 hGν hGbd ξ w - mulSymL2 hGν hGbd ξ₀ w)]
  set h_fn : E3 → L2 := fun ξ => comp i (fourierS6.symm (mulSymL2 hGν hGbd ξ w))
  have hh_cont : Continuous h_fn :=
    (comp i).continuous.comp (fourierS6.symm.continuous.comp hmul_cont)
  set m : E3 → E3 → ℂ := fun ξ Z =>
    (φ Z : ℂ) * (Complex.exp ((2 * π * inner ℝ (β Z) ξ : ℝ) * Complex.I) - 1)
  have hm_bd : ∀ ξ Z, ‖m ξ Z‖ ≤ 2 := fun ξ Z => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |φ Z| * ‖Complex.exp ((2 * π * inner ℝ (β Z) ξ : ℝ) * Complex.I) - 1‖
        ≤ 1 * (‖Complex.exp ((2 * π * inner ℝ (β Z) ξ : ℝ) * Complex.I)‖ + ‖(1 : ℂ)‖) := by
          gcongr; exact hφ0 Z; exact norm_sub_le _ _
      _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
  have hm_meas : ∀ ξ, Measurable (m ξ) := fun ξ =>
    ((Complex.ofRealCLM.contDiff.comp hφ).mul
      ((Complex.contDiff_exp.comp
        ((Complex.ofRealCLM.contDiff.comp
          (((innerSL ℝ ξ).contDiff.comp hβ).const_mul (2 * π))).mul contDiff_const)).sub
        contDiff_const)).continuous.measurable
  rw [continuous_iff_continuousAt]
  intro ξ₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.1 hh_cont.continuousAt (ε / 4) (by positivity)
  have htend2 : Filter.Tendsto (fun ξ : E3 =>
      ∫ Z : E3, ‖(m ξ Z - m ξ₀ Z) * (h_fn ξ₀ : E3 → ℂ) Z‖ ^ 2) (𝓝 ξ₀) (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _Z : E3, (0 : ℝ) := by simp
    rw [h0]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun Z => (16 : ℝ) * ‖(h_fn ξ₀ : E3 → ℂ) Z‖ ^ 2) ?_ ?_
      (((Lp.memLp (h_fn ξ₀)).integrable_norm_pow two_ne_zero).const_mul _) ?_
    · exact Filter.Eventually.of_forall fun ξ =>
        ((((hm_meas ξ).sub (hm_meas ξ₀)).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable (h_fn ξ₀))).norm).pow 2
    · refine Filter.Eventually.of_forall fun ξ => Filter.Eventually.of_forall fun Z => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
      have hdiff : ‖m ξ Z - m ξ₀ Z‖ ^ 2 ≤ 16 := by
        have hle : ‖m ξ Z - m ξ₀ Z‖ ≤ 4 :=
          (norm_sub_le _ _).trans (by linarith [hm_bd ξ Z, hm_bd ξ₀ Z])
        nlinarith [norm_nonneg (m ξ Z - m ξ₀ Z)]
      nlinarith [sq_nonneg ‖(h_fn ξ₀ : E3 → ℂ) Z‖]
    · refine Filter.Eventually.of_forall fun Z => ?_
      have hc : Continuous (fun ξ => ‖(m ξ Z - m ξ₀ Z) * (h_fn ξ₀ : E3 → ℂ) Z‖ ^ 2) := by
        have hmξ : Continuous (fun ξ => m ξ Z) := by unfold m; fun_prop
        exact (((hmξ.sub continuous_const).mul continuous_const).norm).pow 2
      simpa using hc.continuousAt.tendsto
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.tendsto_nhds.1 htend2 ((ε / 2) ^ 2) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {ξ} hξ => ?_⟩
  rw [dist_eq_norm]
  have hsplit : mulOpC (hm_meas ξ) (hm_bd ξ) (h_fn ξ) - mulOpC (hm_meas ξ₀) (hm_bd ξ₀) (h_fn ξ₀) =
      mulOpC (hm_meas ξ) (hm_bd ξ) (h_fn ξ - h_fn ξ₀) +
        (mulOpC (hm_meas ξ) (hm_bd ξ) (h_fn ξ₀) - mulOpC (hm_meas ξ₀) (hm_bd ξ₀) (h_fn ξ₀)) := by
    rw [map_sub]; abel
  rw [hsplit]
  have hA : ‖mulOpC (hm_meas ξ) (hm_bd ξ) (h_fn ξ - h_fn ξ₀)‖ < ε / 2 := by
    have hlt := h1 (hξ.trans_le (min_le_left _ _))
    rw [dist_eq_norm] at hlt
    calc _ ≤ 2 * ‖h_fn ξ - h_fn ξ₀‖ := norm_mulOpC_le _ _ _
      _ < 2 * (ε / 4) := by linarith
      _ = ε / 2 := by ring
  have hB : ‖mulOpC (hm_meas ξ) (hm_bd ξ) (h_fn ξ₀) -
      mulOpC (hm_meas ξ₀) (hm_bd ξ₀) (h_fn ξ₀)‖ < ε / 2 := by
    have hsq : ‖mulOpC (hm_meas ξ) (hm_bd ξ) (h_fn ξ₀) -
        mulOpC (hm_meas ξ₀) (hm_bd ξ₀) (h_fn ξ₀)‖ ^ 2 =
        ∫ Z : E3, ‖(m ξ Z - m ξ₀ Z) * (h_fn ξ₀ : E3 → ℂ) Z‖ ^ 2 := by
      rw [L2.norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (mulOpC (hm_meas ξ) (hm_bd ξ) (h_fn ξ₀))
          (mulOpC (hm_meas ξ₀) (hm_bd ξ₀) (h_fn ξ₀)),
        mulOpC_ae (hm_meas ξ) (hm_bd ξ) (h_fn ξ₀),
        mulOpC_ae (hm_meas ξ₀) (hm_bd ξ₀) (h_fn ξ₀)] with Z a1 a2 a3
      rw [a1, Pi.sub_apply, a2, a3, sub_mul]
    have hlt := h2 (hξ.trans_le (min_le_right _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _), ← hsq] at hlt
    nlinarith [norm_nonneg (mulOpC (hm_meas ξ) (hm_bd ξ) (h_fn ξ₀) -
      mulOpC (hm_meas ξ₀) (hm_bd ξ₀) (h_fn ξ₀))]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- **Main P3-C2a Theorem (`E_frame` in `boxH1`)**: for any `F ≥ 1`, `0 < κ_min ≤ κ_max`, `ε > 0`,
and uniform cutoff / bend-deviation constants `Gφ, M_β, L_β ≥ 0`, there is ONE constant `C_fr > 0`
(INDEPENDENT of `R ≥ 1` and `x > 0`!) such that for every center bend `α₀` in `[κ_min, κ_max]`,
every `C¹` cutoff `φ : E3 → ℝ` (`|φ| ≤ 1`, `‖∇φ‖ ≤ Gφ / R`), every `C¹` bend deviation
`β : E3 → E3` (`‖β Z‖ ≤ M_β * x * R ≤ κ_min / 8` and `‖∇β Z‖ ≤ L_β * x` on `support φ`), and
every `w : L2S`, the variable-bend freezing difference `v(Z) = φ(Z) • (T_{α₀ + β(Z)} w - T_{α₀} w)`
satisfies `WInt (halfWeight 1) (𝓕₂ (comp i v))` and `boxH1 v ≤ C_fr * x * R * ‖w‖`. -/
theorem cutNormalOp_eframe_boxH1_le {F κ_min κ_max ε Gφ Mβ Lβ : ℝ} (hF : 1 ≤ F)
    (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hε : 0 < ε)
    (hGφ : 0 ≤ Gφ) (hMβ : 0 ≤ Mβ) (hLβ : 0 ≤ Lβ) :
    ∃ C_fr > 0, ∀ {R x : ℝ} (_hR : 1 ≤ R) (_hx : 0 < x),
      Mβ * x * R ≤ κ_min / 8 →
      ∀ (α₀ : E3)
        (_hα₀ : ∀ θ, κ_min ≤ bendForm (α₀ 0) (α₀ 1) (α₀ 2) (Real.cos θ) (Real.sin θ) ∧
          bendForm (α₀ 0) (α₀ 1) (α₀ 2) (Real.cos θ) (Real.sin θ) ≤ κ_max)
        (φ : E3 → ℝ) (_hφ : ContDiff ℝ 1 φ) (_hφ0 : ∀ Z, |φ Z| ≤ 1)
        (_hφ1 : ∀ Z, ‖fderiv ℝ φ Z‖ ≤ Gφ / R)
        (β : E3 → E3) (_hβ : ContDiff ℝ 1 β)
        (_hβ0 : ∀ Z, φ Z ≠ 0 → ‖β Z‖ ≤ Mβ * x * R)
        (_hβ1 : ∀ Z, φ Z ≠ 0 → ‖fderiv ℝ β Z‖ ≤ Lβ * x)
        (w v : L2S),
        let hEx := (bend_symbol_fourier_expansion hF hκmin hκle hε).choose_spec.2 α₀ _hα₀
        let h_ξ : E3 → L2S := fun ξ =>
          fourierS6.symm (mulSymL2 hEx.choose_spec.2.1 hEx.choose_spec.2.2.1 ξ w)
        (∀ i : Fin 6, comp i v =
          ∫ ξ : E3, mulOpC
            (((Complex.ofRealCLM.contDiff.comp _hφ).mul
              ((Complex.contDiff_exp.comp
                ((Complex.ofRealCLM.contDiff.comp
                  (((innerSL ℝ ξ).contDiff.comp _hβ).const_mul (2 * π))).mul contDiff_const)).sub
                contDiff_const)).continuous.measurable)
            (fun Z => show
                ‖(φ Z : ℂ) * (Complex.exp ((2 * π * inner ℝ (β Z) ξ : ℝ) * Complex.I) - 1)‖ ≤
                  2 by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              calc |φ Z| * ‖Complex.exp ((2 * π * inner ℝ (β Z) ξ : ℝ) * Complex.I) - 1‖
                  ≤ 1 * (‖Complex.exp ((2 * π * inner ℝ (β Z) ξ : ℝ) * Complex.I)‖ +
                      ‖(1 : ℂ)‖) := by
                    gcongr; exact _hφ0 Z; exact norm_sub_le _ _
                _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)
            (comp i (h_ξ ξ))) →
        (∀ i : Fin 6, WInt (halfWeight 1) (𝓕₂ (comp i v))) ∧
        boxH1 v ≤ C_fr * x * R * ‖w‖ := by
  obtain ⟨C_G, hCG, hExp⟩ := bend_symbol_fourier_expansion hF hκmin hκle hε
  set I_ξ := ∫ ξ : E3, ‖ξ‖ / (1 + ‖ξ‖) ^ 5
  have hIξ_nn : 0 ≤ I_ξ := integral_nonneg fun ξ => by positivity
  set M_tot := 2 * π * (Gφ * Mβ + Lβ + (1 + 2 * π) * Mβ)
  set C_fr := 24 * π * (M_tot + 1) * C_G * (I_ξ + 1)
  have hCfr : 0 < C_fr := by positivity
  refine ⟨C_fr, hCfr, fun {R x} hR hx hsmall α₀ hα₀ φ hφ hφ0 hφ1 β hβ hβ0 hβ1 w v hv_int => ?_⟩
  set hEx := hExp α₀ hα₀
  set G := hEx.choose
  have hGξ := hEx.choose_spec.1
  have hGν := hEx.choose_spec.2.1
  have hGbd := hEx.choose_spec.2.2.1
  set h_ξ : E3 → L2S := fun ξ => fourierS6.symm (mulSymL2 hGν hGbd ξ w)
  have hcomp_all : ∀ i : Fin 6,
      WInt (halfWeight 1) (𝓕₂ (comp i v)) ∧
      wSq (halfWeight 1) (𝓕₂ (comp i v)) ≤ (C_fr / 6 * x * R * ‖w‖) ^ 2 := by
    intro i
    set m : E3 → E3 → ℂ := fun ξ Z =>
      (φ Z : ℂ) * (Complex.exp ((2 * π * inner ℝ (β Z) ξ : ℝ) * Complex.I) - 1)
    have hm_c1 : ∀ ξ, ContDiff ℝ 1 (m ξ) := fun ξ =>
      (Complex.ofRealCLM.contDiff.comp hφ).mul
        ((Complex.contDiff_exp.comp
          ((Complex.ofRealCLM.contDiff.comp
            (((innerSL ℝ ξ).contDiff.comp hβ).const_mul (2 * π))).mul contDiff_const)).sub
          contDiff_const)
    have hm0 : ∀ ξ Z, ‖m ξ Z‖ ≤ 2 * π * ‖ξ‖ * Mβ * x * R := fun ξ Z => by
      by_cases hφZ : φ Z = 0
      · simp only [m, hφZ, Complex.ofReal_zero, zero_mul, norm_zero]; positivity
      · have hexp : ‖Complex.exp ((2 * π * inner ℝ (β Z) ξ : ℝ) * Complex.I) - 1‖ ≤
            2 * π * ‖β Z‖ * ‖ξ‖ := by
          calc _ ≤ |2 * π * inner ℝ (β Z) ξ| := Complex.norm_exp_ofReal_mul_I_sub_one_le _
            _ = 2 * π * |inner ℝ (β Z) ξ| := by rw [abs_mul, abs_of_pos (by positivity)]
            _ ≤ 2 * π * (‖β Z‖ * ‖ξ‖) := by gcongr; exact abs_real_inner_le_norm _ _
            _ = 2 * π * ‖β Z‖ * ‖ξ‖ := by ring
        calc ‖m ξ Z‖ = |φ Z| * ‖Complex.exp ((2 * π * inner ℝ (β Z) ξ : ℝ) * Complex.I) - 1‖ := by
              simp [m, norm_mul]
          _ ≤ 1 * (2 * π * (Mβ * x * R) * ‖ξ‖) := by
              gcongr; exact hφ0 Z; exact hexp.trans (by gcongr; exact hβ0 Z hφZ)
          _ = 2 * π * ‖ξ‖ * Mβ * x * R := by ring
    have hm1 : ∀ ξ Z, ‖fderiv ℝ (m ξ) Z‖ ≤ 2 * π * ‖ξ‖ * (Gφ * Mβ + Lβ) * x * R := by
      intro ξ Z
      by_cases hcl : Z ∈ closure {Z' | φ Z' ≠ 0}
      · have hβZ : ‖β Z‖ ≤ Mβ * x * R :=
          (isClosed_le hβ.continuous.norm continuous_const).closure_subset_iff.2
            (fun Z' hZ' => hβ0 Z' hZ') hcl
        have hDβZ : ‖fderiv ℝ β Z‖ ≤ Lβ * x :=
          (isClosed_le (hβ.continuous_fderiv one_ne_zero).norm
            continuous_const).closure_subset_iff.2
            (fun Z' hZ' => hβ1 Z' hZ') hcl
        have hexp : ‖Complex.exp ((2 * π * inner ℝ (β Z) ξ : ℝ) * Complex.I) - 1‖ ≤
            2 * π * ‖ξ‖ * Mβ * x * R := by
          calc _ ≤ |2 * π * inner ℝ (β Z) ξ| := Complex.norm_exp_ofReal_mul_I_sub_one_le _
            _ = 2 * π * |inner ℝ (β Z) ξ| := by rw [abs_mul, abs_of_pos (by positivity)]
            _ ≤ 2 * π * (‖β Z‖ * ‖ξ‖) := by gcongr; exact abs_real_inner_le_norm _ _
            _ ≤ 2 * π * ((Mβ * x * R) * ‖ξ‖) := by gcongr
            _ = 2 * π * ‖ξ‖ * Mβ * x * R := by ring
        have hprod := norm_fderiv_mul_exp_le hφ hφ0 hφ1 hβ hDβZ hexp
        have hcancel : (Gφ / R) * (2 * π * ‖ξ‖ * Mβ * x * R) = 2 * π * ‖ξ‖ * (Gφ * Mβ) * x := by
          field_simp [(by linarith : R ≠ 0)]; ring
        rw [hcancel] at hprod
        have h1 : 2 * π * ‖ξ‖ * (Gφ * Mβ + Lβ) * x ≤ 2 * π * ‖ξ‖ * (Gφ * Mβ + Lβ) * x * R := by
          nlinarith [show (0 : ℝ) ≤ 2 * π * ‖ξ‖ * (Gφ * Mβ + Lβ) * x by positivity]
        linarith
      · have hev : m ξ =ᶠ[𝓝 Z] fun _ => (0 : ℂ) := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with Z' hZ'
          have h0 : φ Z' = 0 := by by_contra hne; exact hZ' (subset_closure hne)
          simp [m, h0]
        rw [hev.fderiv_eq]; simp; positivity
    -- Bochner-integrability of `ξ ↦ mulOpC (m ξ) (comp i (h_ξ ξ))` in `L2`
    set F_int : E3 → L2 := fun ξ => mulOpC (hm_c1 ξ).continuous.measurable (hm0 ξ) (comp i (h_ξ ξ))
    have hF_eq : comp i v = ∫ ξ : E3, F_int ξ := by
      rw [hv_int i]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => Lp.ext ?_)
      filter_upwards [mulOpC_ae _ _ _, mulOpC_ae _ _ _] with Z h1 h2
      rw [h1, h2]
    have hh_H1 : ∀ ξ : E3, WInt (halfWeight 1) (𝓕₂ (comp i (h_ξ ξ))) ∧
        wSq (halfWeight 1) (𝓕₂ (comp i (h_ξ ξ))) ≤ (π * C_G / (1 + ‖ξ‖) ^ 5 * ‖w‖) ^ 2 :=
      fun ξ => wSq_mulSymL2_le hCG hGν hGbd ξ w i
    have hF_norm : ∀ ξ : E3,
        ‖F_int ξ‖ ≤ (2 * π * Mβ * C_G * x * R * ‖w‖) * (‖ξ‖ / (1 + ‖ξ‖) ^ 5) := by
      intro ξ
      have hhL2 : ‖comp i (h_ξ ξ)‖ ≤ C_G / (1 + ‖ξ‖) ^ 5 * ‖w‖ :=
        norm_comp_mulSymL2_le hCG hGν hGbd ξ w i
      calc ‖F_int ξ‖ ≤ (2 * π * ‖ξ‖ * Mβ * x * R) * ‖comp i (h_ξ ξ)‖ := norm_mulOpC_le _ _ _
        _ ≤ (2 * π * ‖ξ‖ * Mβ * x * R) * (C_G / (1 + ‖ξ‖) ^ 5 * ‖w‖) := by gcongr
        _ = (2 * π * Mβ * C_G * x * R * ‖w‖) * (‖ξ‖ / (1 + ‖ξ‖) ^ 5) := by ring
    have hF_aesm : AEStronglyMeasurable F_int volume := by
      have hc := (continuous_eframe_integrand hCG hGξ hGν hGbd hφ hφ0 hβ w i).aestronglyMeasurable
      refine hc.congr (Filter.Eventually.of_forall fun ξ => Lp.ext ?_)
      filter_upwards [mulOpC_ae _ _ _, mulOpC_ae _ _ _] with Z h1 h2
      rw [h1, h2]
    have hF_int : Integrable F_int :=
      (integrable_norm_div_one_add_pow5.const_mul _).mono' hF_aesm
        (Filter.Eventually.of_forall hF_norm)
    have hL2 : ‖comp i v‖ ≤ 2 * π * Mβ * C_G * I_ξ * x * R * ‖w‖ := by
      rw [hF_eq]
      calc ‖∫ ξ, F_int ξ‖ ≤ ∫ ξ, ‖F_int ξ‖ := MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ ξ, (2 * π * Mβ * C_G * x * R * ‖w‖) * (‖ξ‖ / (1 + ‖ξ‖) ^ 5) :=
            integral_mono hF_int.norm (integrable_norm_div_one_add_pow5.const_mul _) hF_norm
        _ = 2 * π * Mβ * C_G * I_ξ * x * R * ‖w‖ := by rw [integral_const_mul]; ring
    have hW : ∀ j (ψ : 𝓢(E3, ℂ)),
        ‖⟪(∂_{ej j} ψ).toLp 2, comp i v⟫‖ ≤
          (2 * π * (Gφ * Mβ + Lβ + 2 * π * Mβ) * (π * C_G) * I_ξ * x * R * ‖w‖) * ‖ψ.toLp 2‖ := by
      intro j ψ
      rw [hF_eq, ← (innerSL ℂ ((∂_{ej j} ψ).toLp 2)).integral_comp_comm hF_int]
      have hpt : ∀ ξ : E3, ‖⟪(∂_{ej j} ψ).toLp 2, F_int ξ⟫‖ ≤
          (2 * π * (Gφ * Mβ + Lβ + 2 * π * Mβ) * (π * C_G) * x * R * ‖w‖ * ‖ψ.toLp 2‖) *
            (‖ξ‖ / (1 + ‖ξ‖) ^ 5) := fun ξ => by
        have hw1 := weak_deriv_mul_le (hm_c1 ξ) (hm0 ξ) (hm1 ξ) (comp i (h_ξ ξ))
          (by positivity) (hh_H1 ξ) j ψ
        refine hw1.trans (le_of_eq ?_)
        ring
      calc ‖∫ ξ, ⟪(∂_{ej j} ψ).toLp 2, F_int ξ⟫‖
          ≤ ∫ ξ, ‖⟪(∂_{ej j} ψ).toLp 2, F_int ξ⟫‖ := MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ ξ, (2 * π * (Gφ * Mβ + Lβ + 2 * π * Mβ) * (π * C_G) * x * R * ‖w‖ * ‖ψ.toLp 2‖) *
              (‖ξ‖ / (1 + ‖ξ‖) ^ 5) :=
            integral_mono (((innerSL ℂ ((∂_{ej j} ψ).toLp 2)).integrable_comp hF_int).norm)
              (integrable_norm_div_one_add_pow5.const_mul _) hpt
        _ = _ := by rw [integral_const_mul]; ring
    have hw_res := wSq_le_of_weak zero_le_one (comp i v) (fun _ => by positivity) hW
    refine ⟨hw_res.1, hw_res.2.trans ?_⟩
    have hL2sq : ‖comp i v‖ ^ 2 ≤ ((C_fr / 12) * x * R * ‖w‖) ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) (hL2.trans ?_) 2
      have h1 : 2 * π * Mβ ≤ M_tot := by
        dsimp only [M_tot]; nlinarith [Real.pi_pos, hGφ, hMβ, hLβ]
      have h2 : M_tot * C_G * I_ξ ≤ (C_fr / 12) := by
        dsimp only [C_fr]
        have : 0 ≤ (M_tot + 1) * C_G * (I_ξ + 1) := by positivity
        nlinarith [Real.pi_gt_three, hCG, hIξ_nn, show (0 : ℝ) ≤ M_tot by positivity]
      have : 0 ≤ x * R * ‖w‖ := by positivity
      calc 2 * π * Mβ * C_G * I_ξ * x * R * ‖w‖
          = (2 * π * Mβ * C_G * I_ξ) * (x * R * ‖w‖) := by ring
        _ ≤ (M_tot * C_G * I_ξ) * (x * R * ‖w‖) := by gcongr
        _ ≤ (C_fr / 12) * (x * R * ‖w‖) := by gcongr
        _ = C_fr / 12 * x * R * ‖w‖ := by ring
    have hWsq : (2 * π * (Gφ * Mβ + Lβ + 2 * π * Mβ) * (π * C_G) * I_ξ * x * R * ‖w‖) ^ 2 ≤
        ((C_fr / 24) * x * R * ‖w‖) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have h1 : 2 * π * (Gφ * Mβ + Lβ + 2 * π * Mβ) ≤ M_tot := by
        dsimp only [M_tot]; nlinarith [Real.pi_pos, hMβ]
      have h2 : π * M_tot * C_G * I_ξ ≤ C_fr / 24 := by
        dsimp only [C_fr]
        have hmt : 0 ≤ M_tot := by positivity
        have : M_tot * I_ξ ≤ (M_tot + 1) * (I_ξ + 1) := by nlinarith
        have h3 : π * (M_tot * I_ξ) * C_G ≤ π * ((M_tot + 1) * (I_ξ + 1)) * C_G := by gcongr
        linarith
      have : 0 ≤ x * R * ‖w‖ := by positivity
      calc 2 * π * (Gφ * Mβ + Lβ + 2 * π * Mβ) * (π * C_G) * I_ξ * x * R * ‖w‖
          = (π * (2 * π * (Gφ * Mβ + Lβ + 2 * π * Mβ)) * C_G * I_ξ) * (x * R * ‖w‖) := by ring
        _ ≤ (π * M_tot * C_G * I_ξ) * (x * R * ‖w‖) := by gcongr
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

end EFrameBound

end MathlibExt.Analysis.Scattering.ScatBendEFrame3D
