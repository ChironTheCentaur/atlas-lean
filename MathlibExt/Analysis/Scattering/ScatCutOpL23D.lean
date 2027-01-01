/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatCutSymbolCoercive3D
public import MathlibExt.Analysis.Scattering.SCAT2bWiring3D
public import MathlibExt.Analysis.Scattering.ScatFrozenStarL2_3D
public import MathlibExt.Analysis.Scattering.DivL2Extension3D
public import MathlibExt.Analysis.Scattering.PolarBoxFamily3D

/-!
# `L²` ψ-Cut Frozen Normal Operator, `H-froz`, & `FrozenKernel` (`P3-A2c`)

Builds the `L²` ψ-cut frozen normal operator `cutNormalOpL2`, proves its `boxH1` upper bound
(`cutNormalOp_boxH1_le`), its `H-froz` coercivity directly in `boxH1 + Hm1F`
(`cutNormalOp_hFroz_L2`), its membership in `FrozenKernel` (`frozenKernel_cutNormal`), and
its physical-space kernel identity (`cutNormalOpL2_comp_eq_frozenOp`).

No mathematical novelty is claimed; this implements the `L²` ψ-cut frozen operator layer for
Stefanov–Uhlmann–Vasy (J. Anal. Math. 136 (2018)).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ScatCutOpL23D

open Real MeasureTheory Set Filter FourierTransform
open scoped Topology ENNReal
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D
open MathlibExt.Analysis.Scattering.ScatSymbolPolyCoercive3D
open MathlibExt.Analysis.Scattering.ScatCutKernelFourier3D
open MathlibExt.Analysis.Scattering.ScatCutSymbolCoercive3D
open MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D (S6 V3 L2S zetaSq zetaSq_pos
  sq_le_zetaSq Admissible dHat divHat dHat_upper divNegSq fourierS6)
open MathlibExt.Analysis.Scattering.DivL2Extension3D (Hm1F frozenDivL norm_frozenDivL)
open MathlibExt.Analysis.Scattering.PolarBoxFamily3D (comp boxH1)
open MathlibExt.Analysis.Scattering.ScatCommutatorBound3D (FrozenKernel)
open MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D (decayProf)
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D (wSq halfWeight)

/-! ## Section 5: `L²` Cut Normal Operator, `H-froz` (`boxH1` + `Hm1F`), & `FrozenKernel` -/

/-- Matrix symbol of the ψ-cut normal operator at Mathlib frequency `ν`, as a CLM on `S6`. -/
def cutSymCLM (F a₁ a₂ b ε : ℝ) (ν : E3) : S6 →L[ℂ] S6 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 (scatCutOpSym F a₁ a₂ b (chiScaleRadius F) (chiScale F)
        (fun μ => psiCut ε μ ^ 2) (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
        (fun i => u i))
      map_add' := fun u v => by
        ext i; simp [scatCutOpSym, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        ext i
        simp only [scatCutOpSym, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }

lemma continuous_cutSymCLM {F κ_min κ_max a₁ a₂ b ε : ℝ} (hF : 1 ≤ F) (hκmin : 0 < κ_min)
    (hε : 0 < ε)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) :
    Continuous (cutSymCLM F a₁ a₂ b ε) := by
  have hF0 : 0 < F := lt_of_lt_of_le one_pos hF
  have hS0 : 0 < chiScaleRadius F := chiScaleRadius_pos hF0
  have hψc : Continuous (fun μ => psiCut ε μ ^ 2) := (contDiff_psiCut hε).continuous.pow 2
  have hmat_c : ∀ i j : Fin 6, Continuous (fun ν : E3 =>
      scatCutMatSym F a₁ a₂ b (chiScaleRadius F) (chiScale F) (fun μ => psiCut ε μ ^ 2)
        (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) i j) := by
    intro i j
    have hint := integrable_cutNormalKernel hF0 hκmin hS0 hbend (continuous_chiScale F) hψc
      zero_le_one
      (fun t => by rw [abs_of_nonneg (psiCut_sq_nonneg _ _)]; exact psiCut_sq_le_one _ _)
      i j
    have heq : (fun ν : E3 => scatCutMatSym F a₁ a₂ b (chiScaleRadius F) (chiScale F)
        (fun μ => psiCut ε μ ^ 2) (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
        i j) = fun ν : E3 => 𝓕 (fun Δ : E3 =>
          ((cutNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F)
            (fun μ => psiCut ε μ ^ 2) i j (-Δ) : ℝ) : ℂ)) ν := by
      ext ν
      rw [Real.fourier_eq]
      have hsub := MeasureTheory.integral_neg_eq_self (μ := (volume : Measure E3))
        (fun Δ : E3 => Real.fourierChar (-inner ℝ Δ ν) •
          ((cutNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F)
            (fun μ => psiCut ε μ ^ 2) i j (-Δ) : ℝ) : ℂ))
      rw [← hsub]
      rw [← fourier_cutNormalKernel hF0 hκmin hS0 hbend (continuous_chiScale F) hψc
        (fun t => by simp [psiCut_even]) zero_le_one
        (fun t => by rw [abs_of_nonneg (psiCut_sq_nonneg _ _)]; exact psiCut_sq_le_one _ _)
        i j ν]
      refine integral_congr_ae (.of_forall fun Δ => ?_)
      simp [Circle.smul_def, mul_comm, inner_neg_left, neg_neg]
    rw [heq]
    refine VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ ?_
    exact Complex.ofRealCLM.integrable_comp (hint.comp_neg)
  -- Express `cutSymCLM` as a finite sum of rank-1 CLMs with continuous scalar coefficients
  have heq_sum : cutSymCLM F a₁ a₂ b ε = fun ν =>
      ∑ i : Fin 6, ∑ j : Fin 6,
        (scatCutMatSym F a₁ a₂ b (chiScaleRadius F) (chiScale F) (fun μ => psiCut ε μ ^ 2)
          (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) i j) •
          (ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℂ) j)
            (EuclideanSpace.single i (1 : ℂ))) := by
    funext ν; ext u i
    simp [cutSymCLM, scatCutOpSym, Pi.single_apply, mul_comm]
  rw [heq_sum]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (hmat_c i j).smul continuous_const

/-- The `L²` ψ-cut frozen normal operator on `L2S = Lp S6 2 volume` (`M_{ψ²}`). -/
def cutNormalOpL2 {F κ_min κ_max a₁ a₂ b ε : ℝ} (hF : 1 ≤ F) (hκmin : 0 < κ_min)
    (hκle : κ_min ≤ κ_max) (hε : 0 < ε)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) : L2S →L[ℂ] L2S := by
  have hF0 : 0 < F := lt_of_lt_of_le one_pos hF
  have hC := cutNormalOpSym_upper_bound hF hκmin hκle hε
  set C := hC.choose
  have hC0 : 0 < C := hC.choose_spec.1
  have hCbd := hC.choose_spec.2
  have hbound : ∀ (ν : E3) (v : S6), ‖cutSymCLM F a₁ a₂ b ε ν v‖ ≤ (C / F) * ‖v‖ := by
    intro ν v
    have h1 := hCbd a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
      hbend (fun k => v k)
    have hR_ge : F ≤ Real.sqrt (zetaSq F ν) :=
      calc F = Real.sqrt (F ^ 2) := (Real.sqrt_sq hF0.le).symm
        _ ≤ Real.sqrt (zetaSq F ν) := Real.sqrt_le_sqrt (sq_le_zetaSq F ν)
    have hdiv : C / Real.sqrt (zetaSq F ν) ≤ C / F :=
      div_le_div_of_nonneg_left hC0.le hF0 hR_ge
    have hsq : ‖cutSymCLM F a₁ a₂ b ε ν v‖ ^ 2 ≤ ((C / F) * ‖v‖) ^ 2 := by
      have hn1 : ‖cutSymCLM F a₁ a₂ b ε ν v‖ ^ 2 = normSq6 (scatCutOpSym F a₁ a₂ b
          (chiScaleRadius F) (chiScale F) (fun μ => psiCut ε μ ^ 2)
          (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) (fun k => v k)) := by
        rw [EuclideanSpace.norm_sq_eq]; unfold normSq6 cutSymCLM; simp [Fin.sum_univ_six]
      have hn2 : ‖v‖ ^ 2 = normSq6 (fun k => v k) := by
        rw [EuclideanSpace.norm_sq_eq]; unfold normSq6; simp [Fin.sum_univ_six]
      rw [hn1, mul_pow, hn2]
      exact h1.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hdiv 2) (normSq6_nonneg _))
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  have hmem : ∀ w : L2S, MemLp (fun ν => cutSymCLM F a₁ a₂ b ε ν (fourierS6 w ν)) 2 volume := by
    intro w
    have haesm : AEStronglyMeasurable (fun ν => cutSymCLM F a₁ a₂ b ε ν (fourierS6 w ν)) volume :=
      (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        ((continuous_cutSymCLM hF hκmin hε hbend).aestronglyMeasurable.prodMk
          (Lp.aestronglyMeasurable (fourierS6 w)))
    exact (Lp.memLp (fourierS6 w)).of_le_mul (c := C / F) haesm
      (.of_forall fun ν => hbound ν _)
  let mulLin : L2S →ₗ[ℂ] L2S :=
    { toFun := fun w => fourierS6.symm ((hmem w).toLp _)
      map_add' := fun w v => by
        rw [← map_add]; congr 1; refine Lp.ext ?_
        have hadd : (fourierS6 (w + v) : E3 → S6) =ᵐ[volume] fourierS6 w + fourierS6 v := by
          rw [map_add]; exact Lp.coeFn_add _ _
        filter_upwards [(hmem (w + v)).coeFn_toLp, (hmem w).coeFn_toLp, (hmem v).coeFn_toLp,
          Lp.coeFn_add ((hmem w).toLp _) ((hmem v).toLp _), hadd] with ν h1 h2 h3 h4 h5
        rw [h4, h1, Pi.add_apply, h2, h3, h5, Pi.add_apply, map_add]
      map_smul' := fun c w => by
        rw [RingHom.id_apply, ← map_smul]; congr 1; refine Lp.ext ?_
        have hsm : (fourierS6 (c • w) : E3 → S6) =ᵐ[volume] c • fourierS6 w := by
          rw [map_smul]; exact Lp.coeFn_smul _ _
        filter_upwards [(hmem (c • w)).coeFn_toLp, (hmem w).coeFn_toLp,
          Lp.coeFn_smul c ((hmem w).toLp _), hsm] with ν h1 h2 h3 h4
        rw [h3, h1, Pi.smul_apply, h2, h4, Pi.smul_apply, map_smul] }
  exact mulLin.mkContinuous (C / F) fun w => by
    change ‖fourierS6.symm ((hmem w).toLp _)‖ ≤ (C / F) * ‖w‖
    rw [LinearIsometryEquiv.norm_map, ← fourierS6.norm_map w]
    have hsq : ‖(hmem w).toLp _‖ ^ 2 ≤ ((C / F) * ‖fourierS6 w‖) ^ 2 := by
      rw [FrozenHodgeGrad3D.norm_sq_eq_integral, mul_pow, FrozenHodgeGrad3D.norm_sq_eq_integral,
        ← integral_const_mul]
      rw [integral_congr_ae (((hmem w).coeFn_toLp).mono fun ν h => by rw [h])]
      refine integral_mono ((hmem w).integrable_norm_pow two_ne_zero)
        (((Lp.memLp (fourierS6 w)).integrable_norm_pow two_ne_zero).const_mul _) fun ν => ?_
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hbound ν (fourierS6 w ν)) 2
      rwa [mul_pow] at h1
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

lemma fourierS6_cutNormalOpL2 {F κ_min κ_max a₁ a₂ b ε : ℝ} (hF : 1 ≤ F) (hκmin : 0 < κ_min)
    (hκle : κ_min ≤ κ_max) (hε : 0 < ε)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) (w : L2S) :
    (fourierS6 (cutNormalOpL2 hF hκmin hκle hε hbend w) : E3 → S6) =ᵐ[volume]
      fun ν => cutSymCLM F a₁ a₂ b ε ν (fourierS6 w ν) := by
  change (fourierS6 (fourierS6.symm _) : E3 → S6) =ᵐ[volume] _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact MemLp.coeFn_toLp _

/-- Component `i` of `fourierS6 v` equals `𝓕₂ (comp i v)` a.e. -/
lemma comp_fourierS6_ae (v : L2S) (i : Fin 6) :
    ((Lp.fourierTransformₗᵢ E3 ℂ (comp i v) : Lp ℂ 2 volume) : E3 → ℂ) =ᵐ[volume]
      fun ν => ((fourierS6 v : E3 → S6) ν) i := by
  have hT : (comp i).comp fourierS6.toContinuousLinearEquiv.toContinuousLinearMap =
      (Lp.fourierTransformₗᵢ E3 ℂ).toContinuousLinearEquiv.toContinuousLinearMap.comp (comp i) := by
    refine DivL2Extension3D.eq_of_eq_on_smooth fun g hgc hgd => ?_
    set u := hgc.toSchwartzMap hgd
    have hL : DivL2Extension3D.toL2 (DivL2Extension3D.smoothC1c g hgc hgd) = u.toLp 2 := by
      rw [DivL2Extension3D.toL2_smoothC1c]
      exact Lp.ext ((MemLp.coeFn_toLp _).trans (u.coeFn_toLp 2 (μ := volume)).symm)
    rw [hL]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    have hF1 : fourierS6 (u.toLp 2) = (𝓕 u).toLp 2 := SchwartzMap.toLp_fourier_eq u
    have hF2 : comp i (u.toLp 2) = (FrozenHodgeGrad3D.compS u i).toLp 2 := by
      refine Lp.ext ?_
      filter_upwards [(EuclideanSpace.proj (𝕜 := ℂ) i).coeFn_compLpL (u.toLp 2),
        u.coeFn_toLp 2, (FrozenHodgeGrad3D.compS u i).coeFn_toLp 2] with x h1 h2 h3
      change ((EuclideanSpace.proj (𝕜 := ℂ) i).compLpL 2 volume (u.toLp 2) : E3 → ℂ) x = _
      rw [h1, h3, h2]; rfl
    have hF3 : Lp.fourierTransformₗᵢ E3 ℂ ((FrozenHodgeGrad3D.compS u i).toLp 2) =
        (𝓕 (FrozenHodgeGrad3D.compS u i)).toLp 2 :=
      SchwartzMap.toLp_fourier_eq (FrozenHodgeGrad3D.compS u i)
    rw [hF1, hF2, hF3]
    refine Lp.ext ?_
    filter_upwards [(EuclideanSpace.proj (𝕜 := ℂ) i).coeFn_compLpL ((𝓕 u).toLp 2),
      (𝓕 u).coeFn_toLp 2, (𝓕 (FrozenHodgeGrad3D.compS u i)).coeFn_toLp 2] with ν h1 h2 h3
    change ((EuclideanSpace.proj (𝕜 := ℂ) i).compLpL 2 volume ((𝓕 u).toLp 2) : E3 → ℂ) ν = _
    rw [h1, h3, h2, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
      FrozenHodgeGrad3D.fourier_compS]
    rfl
  have hmap : comp i (fourierS6 v) = Lp.fourierTransformₗᵢ E3 ℂ (comp i v) := by
    have := ContinuousLinearMap.ext_iff.1 hT v
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv] using this
  rw [← hmap]
  exact (EuclideanSpace.proj (𝕜 := ℂ) i).coeFn_compLpL (fourierS6 v)

lemma halfWeight_one_sq_le_zetaSq {F : ℝ} (hF : 1 ≤ F) (ν : E3) :
    halfWeight 1 ν ^ 2 ≤ zetaSq F ν := by
  unfold halfWeight zetaSq
  rw [Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  have hF2 : 1 ≤ F ^ 2 := by nlinarith
  have h0 := sq_nonneg (ν 0); have h1 := sq_nonneg (ν 1); have h2 := sq_nonneg (ν 2)
  have hpi := sq_nonneg Real.pi
  nlinarith

lemma zetaSq_le_halfWeight_one_sq {F : ℝ} (hF : 1 ≤ F) (ν : E3) :
    zetaSq F ν ≤ 4 * F ^ 2 * halfWeight 1 ν ^ 2 := by
  unfold halfWeight zetaSq
  rw [Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  have hF2 : 1 ≤ F ^ 2 := by nlinarith
  have h0 := sq_nonneg (ν 0); have h1 := sq_nonneg (ν 1); have h2 := sq_nonneg (ν 2)
  have hpi := sq_nonneg Real.pi
  nlinarith

/-- Helper: pointwise weighted upper bound & componentwise `WInt` for `cutNormalOpL2`. -/
private lemma cutNormalOpL2_wint_aux {F κ_min κ_max a₁ a₂ b ε C : ℝ} (hF : 1 ≤ F)
    (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hε : 0 < ε)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    (hup : ∀ (ξ e₁ e₂ : ℝ) (u : Fin 6 → ℂ),
      normSq6 (scatCutOpSym F a₁ a₂ b (chiScaleRadius F) (chiScale F)
        (fun μ => psiCut ε μ ^ 2) ξ e₁ e₂ u) ≤
        (C / Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2)) ^ 2 * normSq6 u)
    (w : L2S) :
    (∀ ν : E3, zetaSq F ν * ‖cutSymCLM F a₁ a₂ b ε ν (fourierS6 w ν)‖ ^ 2 ≤
      C ^ 2 * ‖(fourierS6 w : E3 → S6) ν‖ ^ 2) ∧
    (∀ i : Fin 6, HalfSobolevDomainWiring3D.WInt (halfWeight 1)
      (Lp.fourierTransformₗᵢ E3 ℂ (comp i (cutNormalOpL2 hF hκmin hκle hε hbend w)))) := by
  have hF0 : 0 < F := lt_of_lt_of_le one_pos hF
  set v : L2S := cutNormalOpL2 hF hκmin hκle hε hbend w
  have hv_ae := fourierS6_cutNormalOpL2 hF hκmin hκle hε hbend w
  have hcomp_ae : ∀ i : Fin 6,
      ((Lp.fourierTransformₗᵢ E3 ℂ (comp i v) : Lp ℂ 2 volume) : E3 → ℂ) =ᵐ[volume]
        fun ν => (cutSymCLM F a₁ a₂ b ε ν (fourierS6 w ν)) i := fun i =>
    (comp_fourierS6_ae v i).trans (hv_ae.mono fun ν hν => by dsimp only [v]; rw [hν])
  have hw_int : Integrable (fun ν : E3 => ‖(fourierS6 w : E3 → S6) ν‖ ^ 2) :=
    (Lp.memLp (fourierS6 w)).integrable_norm_pow two_ne_zero
  have hpt_tot : ∀ ν : E3, zetaSq F ν * ‖cutSymCLM F a₁ a₂ b ε ν (fourierS6 w ν)‖ ^ 2 ≤
      C ^ 2 * ‖(fourierS6 w : E3 → S6) ν‖ ^ 2 := by
    intro ν
    have h1 := hup (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
      (fun k => (fourierS6 w : E3 → S6) ν k)
    have hn1 : ‖cutSymCLM F a₁ a₂ b ε ν (fourierS6 w ν)‖ ^ 2 = normSq6 (scatCutOpSym F a₁ a₂ b
        (chiScaleRadius F) (chiScale F) (fun μ => psiCut ε μ ^ 2)
        (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
        (fun k => (fourierS6 w : E3 → S6) ν k)) := by
      rw [EuclideanSpace.norm_sq_eq]; unfold normSq6 cutSymCLM; simp [Fin.sum_univ_six]
    have hn2 : ‖(fourierS6 w : E3 → S6) ν‖ ^ 2 =
        normSq6 (fun k => (fourierS6 w : E3 → S6) ν k) := by
      rw [EuclideanSpace.norm_sq_eq]; unfold normSq6; simp [Fin.sum_univ_six]
    rw [hn1, hn2]
    have hz := zetaSq_pos hF0 ν
    have hsq : Real.sqrt (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 +
        (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2) ^ 2 = zetaSq F ν :=
      Real.sq_sqrt (by unfold zetaSq at hz; exact hz.le)
    have hm := mul_le_mul_of_nonneg_left h1 hz.le
    rw [div_pow, hsq] at hm
    calc zetaSq F ν * normSq6 _
        ≤ zetaSq F ν * (C ^ 2 / zetaSq F ν * normSq6 (fun k => (fourierS6 w : E3 → S6) ν k)) := hm
      _ = C ^ 2 * normSq6 (fun k => (fourierS6 w : E3 → S6) ν k) := by field_simp [hz.ne']
  refine ⟨hpt_tot, fun i => ?_⟩
  have hm_c : AEStronglyMeasurable (fun ν : E3 => halfWeight 1 ν ^ 2 *
      ‖((Lp.fourierTransformₗᵢ E3 ℂ (comp i v) : Lp ℂ 2 volume) : E3 → ℂ) ν‖ ^ 2) volume :=
    (((by unfold halfWeight; fun_prop : Continuous (halfWeight 1)).aestronglyMeasurable.pow 2).mul
      ((Lp.aestronglyMeasurable _).norm.pow 2))
  refine (hw_int.const_mul (C ^ 2)).mono' hm_c ?_
  filter_upwards [hcomp_ae i] with ν hν
  rw [Real.norm_of_nonneg (by positivity), hν]
  have hcomp_le : ‖(cutSymCLM F a₁ a₂ b ε ν (fourierS6 w ν)) i‖ ^ 2 ≤
      ‖cutSymCLM F a₁ a₂ b ε ν (fourierS6 w ν)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ i) 2
  have h1 := mul_le_mul (halfWeight_one_sq_le_zetaSq hF ν) hcomp_le (sq_nonneg _)
    (zetaSq_pos hF0 ν).le
  exact h1.trans (hpt_tot ν)

/-- **`L² → boxH1` upper bound for `cutNormalOpL2`** (uniform over admissible bends). -/
theorem cutNormalOp_boxH1_le {F κ_min κ_max ε : ℝ} (hF : 1 ≤ F) (hκmin : 0 < κ_min)
    (hκle : κ_min ≤ κ_max) (hε : 0 < ε) :
    ∃ Cf > 0, ∀ (a₁ a₂ b : ℝ)
      (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) (w : L2S),
      boxH1 (cutNormalOpL2 hF hκmin hκle hε hbend w) ≤ Cf * ‖w‖ := by
  obtain ⟨C, hC, hup⟩ := cutNormalOpSym_upper_bound hF hκmin hκle hε
  refine ⟨C, hC, fun a₁ a₂ b hbend w => ?_⟩
  set v : L2S := cutNormalOpL2 hF hκmin hκle hε hbend w
  have hv_ae := fourierS6_cutNormalOpL2 hF hκmin hκle hε hbend w
  have hcomp_ae : ∀ i : Fin 6,
      ((Lp.fourierTransformₗᵢ E3 ℂ (comp i v) : Lp ℂ 2 volume) : E3 → ℂ) =ᵐ[volume]
        fun ν => (cutSymCLM F a₁ a₂ b ε ν (fourierS6 w ν)) i := fun i =>
    (comp_fourierS6_ae v i).trans (hv_ae.mono fun ν hν => by dsimp only [v]; rw [hν])
  have hw_int : Integrable (fun ν : E3 => ‖(fourierS6 w : E3 → S6) ν‖ ^ 2) :=
    (Lp.memLp (fourierS6 w)).integrable_norm_pow two_ne_zero
  obtain ⟨hpt_tot, hi_int⟩ :=
    cutNormalOpL2_wint_aux hF hκmin hκle hε hbend (fun ξ e₁ e₂ u => hup a₁ a₂ b ξ e₁ e₂ hbend u) w
  have hsum_le : ∑ i : Fin 6, wSq (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ (comp i v)) ≤
      C ^ 2 * ‖w‖ ^ 2 := by
    unfold wSq
    rw [← integral_finsetSum _ fun i _ => hi_int i, ← fourierS6.norm_map w,
      FrozenHodgeGrad3D.norm_sq_eq_integral, ← integral_const_mul]
    refine integral_mono_ae (integrable_finsetSum _ fun i _ => hi_int i)
      (hw_int.const_mul (C ^ 2)) ?_
    filter_upwards [ae_all_iff.2 hcomp_ae] with ν hν
    have hsum : ∑ i : Fin 6, halfWeight 1 ν ^ 2 *
        ‖((Lp.fourierTransformₗᵢ E3 ℂ (comp i v) : Lp ℂ 2 volume) : E3 → ℂ) ν‖ ^ 2 =
        halfWeight 1 ν ^ 2 * ‖cutSymCLM F a₁ a₂ b ε ν (fourierS6 w ν)‖ ^ 2 := by
      simp_rw [hν, ← Finset.mul_sum]
      congr 1; rw [EuclideanSpace.norm_sq_eq]
    rw [hsum]
    exact (mul_le_mul_of_nonneg_right (halfWeight_one_sq_le_zetaSq hF ν) (sq_nonneg _)).trans
      (hpt_tot ν)
  calc boxH1 v
      = Real.sqrt (∑ i : Fin 6, wSq (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ (comp i v))) := rfl
    _ ≤ Real.sqrt ((C * ‖w‖) ^ 2) := by rw [mul_pow]; exact Real.sqrt_le_sqrt hsum_le
    _ = C * ‖w‖ := Real.sqrt_sq (mul_nonneg hC.le (norm_nonneg w))

/-- **`H-froz` directly on `L2S` for the ψ-cut normal operator** (`boxH1` + `frozenDivL`):
for all `F ≥ F₀(κ_min, κ_max, ε)`, every admissible bend, and every `w ∈ L²(ℝ³; Sym6)`,
`‖w‖² ≤ C_*(F)² * (boxH1 (cutNormalOpL2 w)² + ‖frozenDivL hp w‖²_{Hm1F})`. -/
theorem cutNormalOp_hFroz_L2 {κ_min κ_max ε : ℝ} (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max)
    (hε : 0 < ε) :
    ∃ (F₀ : ℝ) (hF₀ : max 1 (12 * κ_max) ≤ F₀), ∀ (F : ℝ) (hF : F₀ ≤ F),
      ∃ Cs > 0, ∀ (a₁ a₂ b : ℝ)
        (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
          bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
        (hp : Admissible κ_max F a₁ a₂ b) (w : L2S),
        ‖w‖ ^ 2 ≤ Cs ^ 2 *
          (boxH1 (cutNormalOpL2 (((le_max_left 1 (12 * κ_max)).trans hF₀).trans hF)
            hκmin hκle hε hbend w) ^ 2 + ‖frozenDivL hp w‖ ^ 2) := by
  obtain ⟨F₀, hF₀_ge, c_cut, hc_cut, hlo⟩ := cutFullOpSym_lower_bound hκmin hκle hε
  refine ⟨F₀, hF₀_ge, fun F hF => ?_⟩
  have hF1 : 1 ≤ F := ((le_max_left 1 (12 * κ_max)).trans hF₀_ge).trans hF
  have hF0 : 0 < F := lt_of_lt_of_le one_pos hF1
  set cF : ℝ := c_cut / F ^ 24
  have hcF : 0 < cF := by positivity
  set Cs : ℝ := Real.sqrt (max (8 * F ^ 2) 6) / cF
  obtain ⟨C_up, _, hup⟩ := cutNormalOpSym_upper_bound hF1 hκmin hκle hε
  refine ⟨Cs, by positivity, fun a₁ a₂ b hbend hp w => ?_⟩
  set v : L2S := cutNormalOpL2 hF1 hκmin hκle hε hbend w
  have hv_ae := fourierS6_cutNormalOpL2 hF1 hκmin hκle hε hbend w
  have hcomp_ae : ∀ i : Fin 6,
      ((Lp.fourierTransformₗᵢ E3 ℂ (comp i v) : Lp ℂ 2 volume) : E3 → ℂ) =ᵐ[volume]
        fun ν => (cutSymCLM F a₁ a₂ b ε ν (fourierS6 w ν)) i := fun i =>
    (comp_fourierS6_ae v i).trans (hv_ae.mono fun ν hν => by dsimp only [v]; rw [hν])
  have hw_int : Integrable (fun ν : E3 => ‖(fourierS6 w : E3 → S6) ν‖ ^ 2) :=
    (Lp.memLp (fourierS6 w)).integrable_norm_pow two_ne_zero
  have hi_int := (cutNormalOpL2_wint_aux hF1 hκmin hκle hε hbend
    (fun ξ e₁ e₂ u => hup a₁ a₂ b ξ e₁ e₂ hbend u) w).2
  -- Pointwise lower bound: `cF² ‖ŵ(ν)‖² ≤ 8 F² halfWeight(1)² ‖M_cut ŵ‖² + 6 ‖divHat ŵ‖² / zetaSq`
  have hpt : ∀ᵐ ν : E3, cF ^ 2 * ‖(fourierS6 w : E3 → S6) ν‖ ^ 2 ≤
      (8 * F ^ 2) * ∑ i : Fin 6, halfWeight 1 ν ^ 2 *
          ‖((Lp.fourierTransformₗᵢ E3 ℂ (comp i v) : Lp ℂ 2 volume) : E3 → ℂ) ν‖ ^ 2 +
        6 * (‖divHat F a₁ a₂ b ν (fourierS6 w ν)‖ ^ 2 / zetaSq F ν) := by
    filter_upwards [ae_all_iff.2 hcomp_ae] with ν hν
    have hz := zetaSq_pos hF0 ν
    have h1 := hlo F hF a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
      hbend (fun k => (fourierS6 w : E3 → S6) ν k)
    have hn_w : ‖(fourierS6 w : E3 → S6) ν‖ ^ 2 =
        normSq6 (fun k => (fourierS6 w : E3 → S6) ν k) := by
      rw [EuclideanSpace.norm_sq_eq]; unfold normSq6; simp [Fin.sum_univ_six]
    have hmul : cF ^ 2 * ‖(fourierS6 w : E3 → S6) ν‖ ^ 2 ≤
        zetaSq F ν * normSq6 (scatCutFullOpSym F a₁ a₂ b ε (2 * Real.pi * ν 0)
          (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) (fun k => (fourierS6 w : E3 → S6) ν k)) := by
      rw [hn_w]
      have hsq : Real.sqrt (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 +
          (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2) ^ 2 = zetaSq F ν :=
        Real.sq_sqrt (by unfold zetaSq at hz; exact hz.le)
      have hm := mul_le_mul_of_nonneg_left h1 hz.le
      rw [div_pow, hsq] at hm
      calc cF ^ 2 * normSq6 (fun k => (fourierS6 w : E3 → S6) ν k)
          = zetaSq F ν * (cF ^ 2 / zetaSq F ν *
              normSq6 (fun k => (fourierS6 w : E3 → S6) ν k)) := by field_simp [hz.ne']
        _ ≤ _ := hm
    set vA : S6 := cutSymCLM F a₁ a₂ b ε ν (fourierS6 w ν)
    set vG : S6 := WithLp.toLp 2 (scatGaugeOpSym F a₁ a₂ b (2 * Real.pi * ν 0)
        (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) (fun k => (fourierS6 w : E3 → S6) ν k))
    have hfull_eq : normSq6 (scatCutFullOpSym F a₁ a₂ b ε (2 * Real.pi * ν 0)
        (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) (fun k => (fourierS6 w : E3 → S6) ν k)) =
        ‖vA + vG‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; unfold normSq6 scatCutFullOpSym vA vG cutSymCLM
      simp [Fin.sum_univ_six]
    have hsq2 : ‖vA + vG‖ ^ 2 ≤ 2 * ‖vA‖ ^ 2 + 2 * ‖vG‖ ^ 2 := by
      have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le vA vG) 2
      nlinarith [sq_nonneg (‖vA‖ - ‖vG‖)]
    have hvG_eq : vG = ((1 / Real.sqrt (zetaSq F ν) ^ 3 : ℝ) : ℂ) •
        dHat F a₁ a₂ b ν (divHat F a₁ a₂ b ν (fourierS6 w ν)) := by
      ext i
      simp only [vG, PiLp.smul_apply, smul_eq_mul, scatGaugeOpSym,
        FrozenHodgeGrad3D.dHat_apply, FrozenHodgeGrad3D.divHat_apply, zetaSq, norm_sq_zParam]
    have hvG_bd : zetaSq F ν * ‖vG‖ ^ 2 ≤
        3 * (‖divHat F a₁ a₂ b ν (fourierS6 w ν)‖ ^ 2 / zetaSq F ν) := by
      rw [hvG_eq, norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hd := dHat_upper hp ν (divHat F a₁ a₂ b ν (fourierS6 w ν))
      have hden : (1 / Real.sqrt (zetaSq F ν) ^ 3) ^ 2 = 1 / zetaSq F ν ^ 3 := by
        rw [div_pow, one_pow, ← pow_mul, show 3 * 2 = 2 * 3 by norm_num, pow_mul,
          Real.sq_sqrt hz.le]
      rw [hden]
      have h1' : zetaSq F ν * (1 / zetaSq F ν ^ 3 *
          ‖dHat F a₁ a₂ b ν (divHat F a₁ a₂ b ν (fourierS6 w ν))‖ ^ 2) ≤
          zetaSq F ν * (1 / zetaSq F ν ^ 3 *
            (3 * zetaSq F ν * ‖divHat F a₁ a₂ b ν (fourierS6 w ν)‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (by positivity)) hz.le
      have hsimp : zetaSq F ν * (1 / zetaSq F ν ^ 3 *
          (3 * zetaSq F ν * ‖divHat F a₁ a₂ b ν (fourierS6 w ν)‖ ^ 2)) =
          3 * (‖divHat F a₁ a₂ b ν (fourierS6 w ν)‖ ^ 2 / zetaSq F ν) := by
        field_simp [hz.ne']
      linarith
    have hsumA : ∑ i : Fin 6, halfWeight 1 ν ^ 2 *
        ‖((Lp.fourierTransformₗᵢ E3 ℂ (comp i v) : Lp ℂ 2 volume) : E3 → ℂ) ν‖ ^ 2 =
        halfWeight 1 ν ^ 2 * ‖vA‖ ^ 2 := by
      simp_rw [hν, ← Finset.mul_sum]; congr 1; rw [EuclideanSpace.norm_sq_eq]
    have hvA_bd : zetaSq F ν * ‖vA‖ ^ 2 ≤ 4 * F ^ 2 * ∑ i : Fin 6, halfWeight 1 ν ^ 2 *
        ‖((Lp.fourierTransformₗᵢ E3 ℂ (comp i v) : Lp ℂ 2 volume) : E3 → ℂ) ν‖ ^ 2 := by
      rw [hsumA, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (zetaSq_le_halfWeight_one_sq hF1 ν) (sq_nonneg _)
    rw [hfull_eq] at hmul
    have hsplit := mul_le_mul_of_nonneg_left hsq2 hz.le
    linarith only [hmul, hsplit, hvA_bd, hvG_bd]
  -- Integrate `hpt` over `ν : E3`!
  have hdiv_int := FrozenHodgeGrad3D.integrable_divNeg hp w
  have hint_rhs : Integrable (fun ν : E3 =>
      (8 * F ^ 2) * (∑ i : Fin 6, halfWeight 1 ν ^ 2 *
          ‖((Lp.fourierTransformₗᵢ E3 ℂ (comp i v) : Lp ℂ 2 volume) : E3 → ℂ) ν‖ ^ 2) +
        6 * (‖divHat F a₁ a₂ b ν (fourierS6 w ν)‖ ^ 2 / zetaSq F ν)) :=
    ((integrable_finsetSum _ fun i _ => hi_int i).const_mul _).add (hdiv_int.const_mul 6)
  have hint_tot := integral_mono_ae (hw_int.const_mul (cF ^ 2)) hint_rhs hpt
  rw [integral_const_mul, ← FrozenHodgeGrad3D.norm_sq_eq_integral, fourierS6.norm_map w,
    integral_add ((integrable_finsetSum _ fun i _ => hi_int i).const_mul _) (hdiv_int.const_mul 6),
    integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ => hi_int i] at hint_tot
  have hbox_sq : boxH1 v ^ 2 = ∑ i : Fin 6, ∫ ν : E3, halfWeight 1 ν ^ 2 *
      ‖((Lp.fourierTransformₗᵢ E3 ℂ (comp i v) : Lp ℂ 2 volume) : E3 → ℂ) ν‖ ^ 2 := by
    unfold boxH1 wSq
    exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => integral_nonneg fun _ => by positivity)
  have hdiv_sq : ‖frozenDivL hp w‖ ^ 2 = ∫ ν : E3,
      ‖divHat F a₁ a₂ b ν (fourierS6 w ν)‖ ^ 2 / zetaSq F ν := by
    rw [norm_frozenDivL]; unfold divNegSq
    exact Real.sq_sqrt (integral_nonneg fun ν =>
      div_nonneg (sq_nonneg _) (le_of_lt (zetaSq_pos hF0 ν)))
  rw [← hbox_sq, ← hdiv_sq] at hint_tot
  have hCs_sq : Cs ^ 2 = max (8 * F ^ 2) 6 / cF ^ 2 := by
    dsimp only [Cs]; rw [div_pow, Real.sq_sqrt (by positivity)]
  have hle_max : 8 * F ^ 2 * boxH1 v ^ 2 + 6 * ‖frozenDivL hp w‖ ^ 2 ≤
      max (8 * F ^ 2) 6 * (boxH1 v ^ 2 + ‖frozenDivL hp w‖ ^ 2) := by
    have h1 := le_max_left (8 * F ^ 2) 6
    have h2 := le_max_right (8 * F ^ 2) 6
    nlinarith [sq_nonneg (boxH1 v), sq_nonneg ‖frozenDivL hp w‖]
  rw [hCs_sq, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hcF)]
  linarith only [hint_tot, hle_max]

/-! ## Section 6: `FrozenKernel` Class for `cutNormalKernel` (`R`-Independent Commutators) -/

/-- Two-point kernel `(x, y) ↦ K_{cut, ij}(y - x)` for `psiCut ε ^ 2` and `(S_F, chiScale F)`. -/
def cutK2 (F a₁ a₂ b ε : ℝ) (i j : Fin 6) (x y : E3) : ℂ :=
  ((cutNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F) (fun μ => psiCut ε μ ^ 2)
    i j (y - x) : ℝ) : ℂ)

/-- Its `x`-derivative `-D K_{cut, ij}(y - x)`. -/
def cutK2' (F a₁ a₂ b ε : ℝ) (i j : Fin 6) (x y : E3) : E3 →L[ℝ] ℂ :=
  -(Complex.ofRealCLM.comp (fderiv ℝ (cutNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F)
    (fun μ => psiCut ε μ ^ 2) i j) (y - x)))

lemma differentiableAt_cutNormalKernel {F κ_min κ_max a₁ a₂ b ε : ℝ} (hF : 0 < F)
    (hκmin : 0 < κ_min) (hε : 0 < ε)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    (i j : Fin 6) {Δ : E3} (hΔ : Δ ≠ 0) :
    DifferentiableAt ℝ (cutNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F)
      (fun μ => psiCut ε μ ^ 2) i j) Δ := by
  have hS0 : 0 < chiScaleRadius F := chiScaleRadius_pos hF
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκmin ((hbend 0).1.trans (hbend 0).2)
  by_cases haxis : Δ 1 ^ 2 + Δ 2 ^ 2 = 0
  · -- Near any punctured axis point, `|Δ₀ / r - κ r| > ε / 2`, so `cutNormalKernel ≡ 0` locally!
    have h1 : Δ 1 = 0 := by nlinarith [sq_nonneg (Δ 1), sq_nonneg (Δ 2)]
    have h2 : Δ 2 = 0 := by nlinarith [sq_nonneg (Δ 1), sq_nonneg (Δ 2)]
    have h0ne : Δ 0 ≠ 0 := by
      intro h0; apply hΔ; ext k; fin_cases k <;> simp [h0, h1, h2]
    have h0pos : 0 < |Δ 0| := abs_pos.2 h0ne
    set δ : ℝ := min (|Δ 0| / 2) (min 1 ((|Δ 0| / 2) / (ε / 2 + κ_max + 1)))
    have hδ : 0 < δ := by positivity
    have hev : cutNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F)
        (fun μ => psiCut ε μ ^ 2) i j =ᶠ[𝓝 Δ] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds Δ hδ] with x hx
      rw [Metric.mem_ball, dist_eq_norm] at hx
      by_cases hxr : x 1 ^ 2 + x 2 ^ 2 = 0
      · simp [cutNormalKernel, hxr]
      · set r : ℝ := Real.sqrt (x 1 ^ 2 + x 2 ^ 2)
        have hr_pos : 0 < r := Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm hxr))
        have hr_lt : r < δ := by
          have hsq : r ^ 2 ≤ ‖x - Δ‖ ^ 2 := by
            rw [Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
            simp only [PiLp.sub_apply, h1, h2, sub_zero, Real.norm_eq_abs, sq_abs]
            nlinarith [sq_nonneg (x 0 - Δ 0)]
          have hle : r ≤ ‖x - Δ‖ :=
            (pow_le_pow_iff_left₀ hr_pos.le (norm_nonneg _) two_ne_zero).1 hsq
          exact lt_of_le_of_lt hle hx
        have hx0_ge : |Δ 0| / 2 ≤ |x 0| := by
          have h0 : |x 0 - Δ 0| ≤ ‖x - Δ‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - Δ) 0
          have hδ1 : δ ≤ |Δ 0| / 2 := min_le_left _ _
          have htri := abs_sub_abs_le_abs_sub (Δ 0) (x 0)
          rw [abs_sub_comm] at htri
          linarith
        have hκ_le : |bendForm a₁ a₂ b (x 1 / r) (x 2 / r)| ≤ κ_max := by
          have hw : (x 1 / r) ^ 2 + (x 2 / r) ^ 2 = 1 := by
            rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (by positivity)]; exact div_self hxr
          set ζ : ℂ := ⟨x 1 / r, x 2 / r⟩
          have hζ : ‖ζ‖ = 1 := by rw [Complex.norm_eq_sqrt_sq_add_sq]; simp [ζ, hw]
          have hζ0 : ζ ≠ 0 := fun h => by rw [h, norm_zero] at hζ; norm_num at hζ
          have hc : Real.cos (Complex.arg ζ) = x 1 / r := by rw [Complex.cos_arg hζ0, hζ, div_one]
          have hs : Real.sin (Complex.arg ζ) = x 2 / r := by rw [Complex.sin_arg, hζ, div_one]
          rw [← hc, ← hs]
          rw [abs_of_pos (lt_of_lt_of_le hκmin (hbend (Complex.arg ζ)).1)]
          exact (hbend (Complex.arg ζ)).2
        have hbig : ε / 2 ≤ |x 0 / r - bendForm a₁ a₂ b (x 1 / r) (x 2 / r) * r| := by
          have hr1 : r ≤ 1 := hr_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
          have hr2 : r ≤ (|Δ 0| / 2) / (ε / 2 + κ_max + 1) :=
            hr_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
          have hdiv : ε / 2 + κ_max + 1 ≤ |x 0| / r := by
            rw [le_div_iff₀ hr_pos]
            have h1' := (le_div_iff₀ (by positivity : 0 < ε / 2 + κ_max + 1)).1 hr2
            linarith
          have hkr : |bendForm a₁ a₂ b (x 1 / r) (x 2 / r) * r| ≤ κ_max := by
            rw [abs_mul, abs_of_pos hr_pos]
            nlinarith [abs_nonneg (bendForm a₁ a₂ b (x 1 / r) (x 2 / r))]
          have htri := abs_sub_abs_le_abs_sub (x 0 / r) (bendForm a₁ a₂ b (x 1 / r) (x 2 / r) * r)
          rw [abs_div, abs_of_pos hr_pos] at htri
          linarith
        unfold cutNormalKernel
        rw [ite_eq_right_iff.2 fun h0 => absurd h0 hxr]
        dsimp only
        rw [psiCut_eq_zero hε hbig]; simp
    exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hev
  · -- Off the axis: product of `differentiableAt_frozenNormalKernel` and `psiCut ε ^ 2 ∘ μ`
    set rq : E3 → ℝ := fun x => x 1 ^ 2 + x 2 ^ 2
    set rr : E3 → ℝ := fun x => Real.sqrt (rq x)
    set w₁ : E3 → ℝ := fun x => x 1 / rr x
    set w₂ : E3 → ℝ := fun x => x 2 / rr x
    set κ : E3 → ℝ := fun x => bendForm a₁ a₂ b (w₁ x) (w₂ x)
    set u : E3 → ℝ := fun x => x 0 / rr x
    have hopen : IsOpen {x : E3 | x 1 ^ 2 + x 2 ^ 2 ≠ 0} :=
      isOpen_ne_fun (by fun_prop : Continuous fun x : E3 => x 1 ^ 2 + x 2 ^ 2) continuous_const
    have hev : cutNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F)
        (fun μ => psiCut ε μ ^ 2) i j =ᶠ[𝓝 Δ]
        fun x => frozenNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F) i j x *
          psiCut ε (u x - κ x * rr x) ^ 2 := by
      filter_upwards [hopen.mem_nhds haxis] with x hx
      unfold cutNormalKernel
      rw [ite_eq_right_iff.2 fun h0 => absurd h0 hx]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    have hK := SCAT2bWiring3D.differentiableAt_frozenNormalKernel hF hκmin hS0 hbend
      (continuous_chiScale F) i j hΔ
    have hrq : 0 < rq Δ := lt_of_le_of_ne (by positivity) (Ne.symm haxis)
    have hrr : 0 < rr Δ := Real.sqrt_pos.2 hrq
    have hdrq : DifferentiableAt ℝ rq Δ := by fun_prop
    have hdrr : DifferentiableAt ℝ rr Δ := hdrq.sqrt haxis
    have hdw₁ : DifferentiableAt ℝ w₁ Δ :=
      (by fun_prop : DifferentiableAt ℝ (fun x : E3 => x 1) Δ).mul
      (hdrr.inv hrr.ne')
    have hdw₂ : DifferentiableAt ℝ w₂ Δ :=
      (by fun_prop : DifferentiableAt ℝ (fun x : E3 => x 2) Δ).mul
      (hdrr.inv hrr.ne')
    have hdu : DifferentiableAt ℝ u Δ :=
      (by fun_prop : DifferentiableAt ℝ (fun x : E3 => x 0) Δ).mul
      (hdrr.inv hrr.ne')
    have hdκ : DifferentiableAt ℝ κ Δ := by unfold κ bendForm; fun_prop
    have hdψ : DifferentiableAt ℝ (fun x => psiCut ε (u x - κ x * rr x) ^ 2) Δ :=
      (((contDiff_psiCut hε).pow 2).differentiable (by simp) _).comp Δ (hdu.sub (hdκ.mul hdrr))
    exact hK.mul hdψ

lemma measurable_cutNormalKernel {F κ_min κ_max a₁ a₂ b ε : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hε : 0 < ε)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) (i j : Fin 6) :
    Measurable (cutNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F)
      (fun μ => psiCut ε μ ^ 2) i j) :=
  measurable_of_continuousOn_compl_singleton 0 fun _ hΔ =>
    (differentiableAt_cutNormalKernel hF hκmin hε hbend i j hΔ).continuousAt.continuousWithinAt

private lemma fderiv_muFn_le {κ_min κ_max a₁ a₂ b ε : ℝ} (hκmin : 0 < κ_min)
    (hκle : κ_min ≤ κ_max) (hε : 0 < ε)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    (ha₁ : |a₁| ≤ κ_max) (ha₂ : |a₂| ≤ κ_max) (hb : |b| ≤ κ_max)
    {Δ : E3} (haxis : Δ 1 ^ 2 + Δ 2 ^ 2 ≠ 0) :
    let μfn : E3 → ℝ := fun z => z 0 / Real.sqrt (z 1 ^ 2 + z 2 ^ 2) -
      (a₁ * z 1 ^ 2 + 2 * b * z 1 * z 2 + a₂ * z 2 ^ 2) / Real.sqrt (z 1 ^ 2 + z 2 ^ 2)
    DifferentiableAt ℝ μfn Δ ∧
      (|μfn Δ| < ε / 2 →
        ‖fderiv ℝ μfn Δ‖ ≤ 2 * (1 + ε / 2 + κ_max * ‖Δ‖) ^ 2 / ‖Δ‖ + 12 * κ_max) := by
  intro μfn
  have hκmax : 0 < κ_max := hκmin.trans_le hκle
  let rq : E3 → ℝ := fun z => z 1 ^ 2 + z 2 ^ 2
  let rr : E3 → ℝ := fun z => Real.sqrt (rq z)
  let Q : E3 → ℝ := fun z => a₁ * z 1 ^ 2 + 2 * b * z 1 * z 2 + a₂ * z 2 ^ 2
  have hrq : 0 < rq Δ := lt_of_le_of_ne (by positivity) (Ne.symm haxis)
  have hrr : 0 < rr Δ := Real.sqrt_pos.2 hrq
  have hrr_le : rr Δ ≤ ‖Δ‖ := by
    rw [← Real.sqrt_sq (norm_nonneg Δ), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Δ 0)])
  have hΔn : 0 < ‖Δ‖ := hrr.trans_le hrr_le
  let p0 : E3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let p1 : E3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let p2 : E3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  have hc0 : HasFDerivAt (fun z : E3 => z 0) p0 Δ := p0.hasFDerivAt
  have hc1 : HasFDerivAt (fun z : E3 => z 1) p1 Δ := p1.hasFDerivAt
  have hc2 : HasFDerivAt (fun z : E3 => z 2) p2 Δ := p2.hasFDerivAt
  have hpc : ∀ k : Fin 3, ‖(EuclideanSpace.proj (𝕜 := ℝ) k : E3 →L[ℝ] ℝ)‖ ≤ 1 := fun k =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]; exact PiLp.norm_apply_le v k
  have hdrr : HasFDerivAt rr ((Δ 1 / rr Δ) • p1 + (Δ 2 / rr Δ) • p2) Δ := by
    have h1 : HasFDerivAt rq ((2 * Δ 1) • p1 + (2 * Δ 2) • p2) Δ := by
      have hs1 : HasFDerivAt (fun z : E3 => z 1 ^ 2) ((2 * Δ 1) • p1) Δ := by
        convert hc1.mul hc1 using 1
        · ext z; exact sq _
        · ext v; simp [p1, smul_eq_mul]; ring
      have hs2 : HasFDerivAt (fun z : E3 => z 2 ^ 2) ((2 * Δ 2) • p2) Δ := by
        convert hc2.mul hc2 using 1
        · ext z; exact sq _
        · ext v; simp [p2, smul_eq_mul]; ring
      exact hs1.add hs2
    have h2 := (Real.hasDerivAt_sqrt haxis).comp_hasFDerivAt Δ h1
    refine h2.congr_fderiv ?_
    ext v; simp [rr, p1, p2, smul_eq_mul]; field_simp [hrr.ne']; ring
  have hdrr_norm : ‖fderiv ℝ rr Δ‖ ≤ 2 := by
    rw [hdrr.fderiv]
    have hw1 : |Δ 1 / rr Δ| ≤ 1 := by
      rw [abs_div, abs_of_pos hrr, div_le_one hrr]
      have : Δ 1 ^ 2 ≤ rr Δ ^ 2 := by rw [Real.sq_sqrt hrq.le]; linarith [sq_nonneg (Δ 2)]
      rw [← sq_abs (Δ 1)] at this
      exact (pow_le_pow_iff_left₀ (abs_nonneg _) hrr.le two_ne_zero).1 this
    have hw2 : |Δ 2 / rr Δ| ≤ 1 := by
      rw [abs_div, abs_of_pos hrr, div_le_one hrr]
      have : Δ 2 ^ 2 ≤ rr Δ ^ 2 := by rw [Real.sq_sqrt hrq.le]; linarith [sq_nonneg (Δ 1)]
      rw [← sq_abs (Δ 2)] at this
      exact (pow_le_pow_iff_left₀ (abs_nonneg _) hrr.le two_ne_zero).1 this
    calc ‖(Δ 1 / rr Δ) • p1 + (Δ 2 / rr Δ) • p2‖
        ≤ ‖(Δ 1 / rr Δ) • p1‖ + ‖(Δ 2 / rr Δ) • p2‖ := norm_add_le _ _
      _ ≤ 1 * 1 + 1 * 1 := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact add_le_add (mul_le_mul hw1 (hpc 1) (norm_nonneg _) zero_le_one)
            (mul_le_mul hw2 (hpc 2) (norm_nonneg _) zero_le_one)
      _ = 2 := by norm_num
  have hinvrr : HasFDerivAt (fun z : E3 => (rr z)⁻¹) (-(rr Δ ^ 2)⁻¹ • fderiv ℝ rr Δ) Δ := by
    have h1 := (hasDerivAt_inv hrr.ne').comp_hasFDerivAt Δ (hdrr.congr_fderiv hdrr.fderiv.symm)
    refine h1.congr_fderiv ?_
    ext v; simp [smul_eq_mul]
  have hdu : HasFDerivAt (fun z : E3 => z 0 / rr z)
      ((1 / rr Δ) • p0 - (Δ 0 / rr Δ ^ 2) • fderiv ℝ rr Δ) Δ := by
    have h1 : HasFDerivAt (fun z : E3 => z 0 * (rr z)⁻¹) _ Δ := hc0.mul hinvrr
    refine (h1.congr_of_eventuallyEq (.of_forall fun z => div_eq_mul_inv _ _)).congr_fderiv ?_
    ext v; simp [p0, smul_eq_mul]; field_simp [hrr.ne']; ring
  have hdQ : HasFDerivAt Q ((2 * a₁ * Δ 1 + 2 * b * Δ 2) • p1 +
      (2 * b * Δ 1 + 2 * a₂ * Δ 2) • p2) Δ := by
    have h1 : HasFDerivAt (fun z : E3 => a₁ * z 1 ^ 2) ((2 * a₁ * Δ 1) • p1) Δ := by
      have ha : HasFDerivAt (fun z : E3 => a₁ * (z 1 * z 1)) _ Δ := (hc1.mul hc1).const_mul a₁
      refine (ha.congr_of_eventuallyEq (.of_forall fun z => by ring)).congr_fderiv ?_
      ext v; simp [p1, smul_eq_mul]; ring
    have h2 : HasFDerivAt (fun z : E3 => 2 * b * z 1 * z 2)
        ((2 * b * Δ 2) • p1 + (2 * b * Δ 1) • p2) Δ := by
      have hb' : HasFDerivAt (fun z : E3 => (2 * b) * (z 1 * z 2)) _ Δ :=
        (hc1.mul hc2).const_mul (2 * b)
      refine (hb'.congr_of_eventuallyEq (.of_forall fun z => by ring)).congr_fderiv ?_
      ext v; simp [p1, p2, smul_eq_mul]; ring
    have h3 : HasFDerivAt (fun z : E3 => a₂ * z 2 ^ 2) ((2 * a₂ * Δ 2) • p2) Δ := by
      have hc : HasFDerivAt (fun z : E3 => a₂ * (z 2 * z 2)) _ Δ := (hc2.mul hc2).const_mul a₂
      refine (hc.congr_of_eventuallyEq (.of_forall fun z => by ring)).congr_fderiv ?_
      ext v; simp [p2, smul_eq_mul]; ring
    refine ((h1.add h2).add h3).congr_fderiv ?_
    ext v; simp [p1, p2, smul_eq_mul]; ring
  have hdQr : HasFDerivAt (fun z : E3 => Q z / rr z)
      ((1 / rr Δ) • fderiv ℝ Q Δ - (Q Δ / rr Δ ^ 2) • fderiv ℝ rr Δ) Δ := by
    have h1 : HasFDerivAt (fun z : E3 => Q z * (rr z)⁻¹) _ Δ :=
      (hdQ.congr_fderiv hdQ.fderiv.symm).mul hinvrr
    refine (h1.congr_of_eventuallyEq (.of_forall fun z => div_eq_mul_inv _ _)).congr_fderiv ?_
    ext v; simp [smul_eq_mul]; field_simp [hrr.ne']; ring
  have hdμ : HasFDerivAt μfn
      (((1 / rr Δ) • p0 - (Δ 0 / rr Δ ^ 2) • fderiv ℝ rr Δ) -
        ((1 / rr Δ) • fderiv ℝ Q Δ - (Q Δ / rr Δ ^ 2) • fderiv ℝ rr Δ)) Δ :=
    hdu.sub hdQr
  refine ⟨hdμ.differentiableAt, fun hμ => ?_⟩
  have hΔ1 : |Δ 1| ≤ rr Δ := by
    have : Δ 1 ^ 2 ≤ rr Δ ^ 2 := by rw [Real.sq_sqrt hrq.le]; linarith [sq_nonneg (Δ 2)]
    rw [← sq_abs (Δ 1)] at this
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) hrr.le two_ne_zero).1 this
  have hΔ2 : |Δ 2| ≤ rr Δ := by
    have : Δ 2 ^ 2 ≤ rr Δ ^ 2 := by rw [Real.sq_sqrt hrq.le]; linarith [sq_nonneg (Δ 1)]
    rw [← sq_abs (Δ 2)] at this
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) hrr.le two_ne_zero).1 this
  have hQr_bd : |Q Δ / rr Δ| ≤ κ_max * rr Δ := by
    have hQeq : Q Δ / rr Δ = bendForm a₁ a₂ b (Δ 1 / rr Δ) (Δ 2 / rr Δ) * rr Δ := by
      dsimp only [Q, bendForm]; field_simp [hrr.ne']
    rw [hQeq, abs_mul, abs_of_pos hrr]
    have hw : (Δ 1 / rr Δ) ^ 2 + (Δ 2 / rr Δ) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hrq.le]; exact div_self haxis
    let ζ : ℂ := ⟨Δ 1 / rr Δ, Δ 2 / rr Δ⟩
    have hζ : ‖ζ‖ = 1 := by rw [Complex.norm_eq_sqrt_sq_add_sq]; simp [ζ, hw]
    have hζ0 : ζ ≠ 0 := fun h => by rw [h, norm_zero] at hζ; norm_num at hζ
    have hc : Real.cos (Complex.arg ζ) = Δ 1 / rr Δ := by rw [Complex.cos_arg hζ0, hζ, div_one]
    have hs : Real.sin (Complex.arg ζ) = Δ 2 / rr Δ := by rw [Complex.sin_arg, hζ, div_one]
    rw [← hc, ← hs, abs_of_pos (lt_of_lt_of_le hκmin (hbend (Complex.arg ζ)).1)]
    exact mul_le_mul_of_nonneg_right (hbend (Complex.arg ζ)).2 hrr.le
  have hu_le : |Δ 0 / rr Δ| ≤ ε / 2 + κ_max * ‖Δ‖ := by
    have htri' : |Δ 0 / rr Δ| ≤ |μfn Δ| + |Q Δ / rr Δ| := by
      have : Δ 0 / rr Δ = μfn Δ + Q Δ / rr Δ := by dsimp only [μfn, Q]; ring
      rw [this]; exact abs_add_le _ _
    have hkrr : κ_max * rr Δ ≤ κ_max * ‖Δ‖ := mul_le_mul_of_nonneg_left hrr_le hκmax.le
    linarith only [htri', hμ, hQr_bd, hkrr]
  have hnorm_div_r : ‖Δ‖ / rr Δ ≤ 1 + ε / 2 + κ_max * ‖Δ‖ := by
    have hsq : (‖Δ‖ / rr Δ) ^ 2 ≤ (1 + |Δ 0 / rr Δ|) ^ 2 := by
      rw [div_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.sq_sqrt hrq.le]
      simp only [Real.norm_eq_abs, sq_abs]
      have hr2 : Δ 0 ^ 2 + Δ 1 ^ 2 + Δ 2 ^ 2 = Δ 0 ^ 2 + rq Δ := by dsimp only [rq]; ring
      have hq : Δ 0 ^ 2 / rq Δ = |Δ 0 / rr Δ| ^ 2 := by
        rw [sq_abs, div_pow, Real.sq_sqrt hrq.le]
      rw [hr2, add_div, div_self haxis, hq]
      nlinarith [abs_nonneg (Δ 0 / rr Δ)]
    have h1' : ‖Δ‖ / rr Δ ≤ 1 + |Δ 0 / rr Δ| :=
      (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
    linarith only [h1', hu_le]
  have hdQ_norm : ‖fderiv ℝ Q Δ‖ ≤ 8 * κ_max * rr Δ := by
    rw [hdQ.fderiv]
    have h1' : |2 * a₁ * Δ 1 + 2 * b * Δ 2| ≤ 4 * κ_max * rr Δ := by
      calc |2 * a₁ * Δ 1 + 2 * b * Δ 2|
          ≤ |2 * a₁ * Δ 1| + |2 * b * Δ 2| := abs_add_le _ _
        _ = 2 * |a₁| * |Δ 1| + 2 * |b| * |Δ 2| := by simp [abs_mul]
        _ ≤ 2 * κ_max * rr Δ + 2 * κ_max * rr Δ := by gcongr
        _ = 4 * κ_max * rr Δ := by ring
    have h2' : |2 * b * Δ 1 + 2 * a₂ * Δ 2| ≤ 4 * κ_max * rr Δ := by
      calc |2 * b * Δ 1 + 2 * a₂ * Δ 2|
          ≤ |2 * b * Δ 1| + |2 * a₂ * Δ 2| := abs_add_le _ _
        _ = 2 * |b| * |Δ 1| + 2 * |a₂| * |Δ 2| := by simp [abs_mul]
        _ ≤ 2 * κ_max * rr Δ + 2 * κ_max * rr Δ := by gcongr
        _ = 4 * κ_max * rr Δ := by ring
    calc ‖(2 * a₁ * Δ 1 + 2 * b * Δ 2) • p1 + (2 * b * Δ 1 + 2 * a₂ * Δ 2) • p2‖
        ≤ ‖(2 * a₁ * Δ 1 + 2 * b * Δ 2) • p1‖ + ‖(2 * b * Δ 1 + 2 * a₂ * Δ 2) • p2‖ :=
        norm_add_le _ _
      _ ≤ 4 * κ_max * rr Δ * 1 + 4 * κ_max * rr Δ * 1 := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact add_le_add (mul_le_mul h1' (hpc 1) (norm_nonneg _) (by positivity))
            (mul_le_mul h2' (hpc 2) (norm_nonneg _) (by positivity))
      _ = 8 * κ_max * rr Δ := by ring
  rw [hdμ.fderiv]
  have hA : ‖(1 / rr Δ) • p0 - (Δ 0 / rr Δ ^ 2) • fderiv ℝ rr Δ‖ ≤
      2 * (1 + |Δ 0 / rr Δ|) / rr Δ := by
    calc _ ≤ ‖(1 / rr Δ) • p0‖ + ‖(Δ 0 / rr Δ ^ 2) • fderiv ℝ rr Δ‖ := norm_sub_le _ _
      _ = (1 / rr Δ) * ‖p0‖ + |Δ 0 / rr Δ ^ 2| * ‖fderiv ℝ rr Δ‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
      _ ≤ (1 / rr Δ) * 1 + (|Δ 0 / rr Δ| / rr Δ) * 2 := by
          have hrew : |Δ 0 / rr Δ ^ 2| = |Δ 0 / rr Δ| / rr Δ := by
            rw [abs_div, abs_div, abs_of_pos (sq_pos_of_pos hrr), abs_of_pos hrr, sq,
              div_mul_eq_div_div]
          rw [hrew]
          exact add_le_add (mul_le_mul_of_nonneg_left (hpc 0) (by positivity))
            (mul_le_mul_of_nonneg_left hdrr_norm (by positivity))
      _ ≤ 2 * (1 + |Δ 0 / rr Δ|) / rr Δ := by
          have hrr0 : 0 ≤ 1 / rr Δ := by positivity
          have : (1 / rr Δ) * 1 + |Δ 0 / rr Δ| / rr Δ * 2 =
              2 * (1 + |Δ 0 / rr Δ|) / rr Δ - 1 / rr Δ := by ring
          linarith only [this, hrr0]
  have hA' : 2 * (1 + |Δ 0 / rr Δ|) / rr Δ ≤ 2 * (1 + ε / 2 + κ_max * ‖Δ‖) ^ 2 / ‖Δ‖ := by
    have heq : 2 * (1 + |Δ 0 / rr Δ|) / rr Δ = 2 * (1 + |Δ 0 / rr Δ|) * (‖Δ‖ / rr Δ) / ‖Δ‖ := by
      field_simp [hΔn.ne', hrr.ne']
    rw [heq]
    refine div_le_div_of_nonneg_right ?_ hΔn.le
    have h1' : 1 + |Δ 0 / rr Δ| ≤ 1 + ε / 2 + κ_max * ‖Δ‖ := by linarith only [hu_le]
    have h2' := mul_le_mul h1' hnorm_div_r (by positivity) (by positivity)
    nlinarith only [h2']
  have hB : ‖(1 / rr Δ) • fderiv ℝ Q Δ - (Q Δ / rr Δ ^ 2) • fderiv ℝ rr Δ‖ ≤ 12 * κ_max := by
    calc _ ≤ ‖(1 / rr Δ) • fderiv ℝ Q Δ‖ + ‖(Q Δ / rr Δ ^ 2) • fderiv ℝ rr Δ‖ := norm_sub_le _ _
      _ = (1 / rr Δ) * ‖fderiv ℝ Q Δ‖ + |Q Δ / rr Δ ^ 2| * ‖fderiv ℝ rr Δ‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
      _ ≤ (1 / rr Δ) * (8 * κ_max * rr Δ) + κ_max * 2 := by
          have hq2 : |Q Δ / rr Δ ^ 2| ≤ κ_max := by
            have : |Q Δ / rr Δ ^ 2| = |Q Δ / rr Δ| / rr Δ := by
              rw [abs_div, abs_div, abs_of_pos (sq_pos_of_pos hrr), abs_of_pos hrr, sq,
                div_mul_eq_div_div]
            rw [this, div_le_iff₀ hrr]; exact hQr_bd
          exact add_le_add (mul_le_mul_of_nonneg_left hdQ_norm (by positivity))
            (mul_le_mul hq2 hdrr_norm (norm_nonneg _) hκmax.le)
      _ ≤ 12 * κ_max := by
          have hcancel : (1 / rr Δ) * (8 * κ_max * rr Δ) = 8 * κ_max := by field_simp [hrr.ne']
          linarith only [hcancel, hκmax]
  exact (norm_sub_le _ _).trans (add_le_add (hA.trans hA') hB)

/-- **`FrozenKernel` for the ψ-cut normal kernel** (rate `F / 8`, uniform over admissible bends):
feeds directly into `ScatCommutatorBound3D.h1_commutator_le` for `R`-independent `[φ_j, N_cut]`! -/
theorem frozenKernel_cutNormal {F κ_min κ_max ε : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hκle : κ_min ≤ κ_max) (hε : 0 < ε) :
    ∃ A > 0, ∀ (a₁ a₂ b : ℝ),
      (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      ∀ i j : Fin 6, FrozenKernel (cutK2 F a₁ a₂ b ε i j) (cutK2' F a₁ a₂ b ε i j) A (F / 8) := by
  have hS0 : 0 < chiScaleRadius F := chiScaleRadius_pos hF
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκmin hκle
  obtain ⟨C₁, hC₁, h₁⟩ := abs_frozenNormalKernel_le hF hκmin hκle hS0 (continuous_chiScale F)
  obtain ⟨C₂, hC₂, h₂⟩ :=
    norm_fderiv_frozenNormalKernel_le hF hκmin hκle hS0 (continuous_chiScale F)
  obtain ⟨Mψ, hMψ0, hMψ⟩ := exists_deriv_psiCut_bound hε
  -- Gradient bound for `K_cut` off the axis: `‖D(K_froz * ψ²(u - κ r))‖ ≤ C₃ e^{-(F/8)‖Δ‖} / ‖Δ‖³`
  set B_ab : ℝ := 12 * κ_max
  set c₈ : ℝ := F / 8
  have hc₈ : 0 < c₈ := by positivity
  set P₂ : ℝ := (1 + ε / 2) ^ 2 + 2 * (1 + ε / 2) * κ_max * (1 / c₈) + κ_max ^ 2 * (2 / c₈) ^ 2
  set C₃ : ℝ := C₂ + C₁ * (2 * Mψ) * (2 * P₂ + B_ab * (1 / c₈))
  set A : ℝ := max C₁ C₃
  refine ⟨A, lt_max_of_lt_left hC₁, fun a₁ a₂ b hbend i j => ?_⟩
  have hmK := measurable_cutNormalKernel hF hκmin hε hbend i j
  have hsub : Measurable fun p : E3 × E3 => p.2 - p.1 := measurable_snd.sub measurable_fst
  have ha₁_le : |a₁| ≤ κ_max := by
    have h0 := hbend 0; unfold bendForm at h0
    rw [Real.cos_zero, Real.sin_zero] at h0
    have h1 : a₁ * 1 ^ 2 + 2 * b * 1 * 0 + a₂ * 0 ^ 2 = a₁ := by ring
    rw [h1] at h0
    rw [abs_of_pos (lt_of_lt_of_le hκmin h0.1)]; exact h0.2
  have ha₂_le : |a₂| ≤ κ_max := by
    have h0 := hbend (Real.pi / 2); unfold bendForm at h0
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two] at h0
    have h1 : a₁ * 0 ^ 2 + 2 * b * 0 * 1 + a₂ * 1 ^ 2 = a₂ := by ring
    rw [h1] at h0
    rw [abs_of_pos (lt_of_lt_of_le hκmin h0.1)]; exact h0.2
  have hb_le : |b| ≤ κ_max := by
    have h1' := hbend (Real.pi / 4); have h2' := hbend (-(Real.pi / 4))
    unfold bendForm at h1' h2'
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four] at h1'
    rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four] at h2'
    have hs : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hmul : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
      rw [← sq]; exact hs
    rw [hs] at h1' h2'
    have heq1 : a₁ * (1 / 2) + 2 * b * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) + a₂ * (1 / 2) =
        a₁ * (1 / 2) + b + a₂ * (1 / 2) := by
      rw [mul_assoc (2 * b), hmul]; ring
    have heq2 : a₁ * (1 / 2) + 2 * b * (Real.sqrt 2 / 2) * -(Real.sqrt 2 / 2) +
        a₂ * (-(Real.sqrt 2 / 2)) ^ 2 = a₁ * (1 / 2) - b + a₂ * (1 / 2) := by
      rw [neg_sq, hs, mul_neg, mul_assoc (2 * b), hmul]; ring
    rw [heq1] at h1'
    rw [heq2] at h2'
    exact abs_le.2 ⟨by linarith [h1'.1, h2'.2], by linarith [h1'.2, h2'.1]⟩
  refine ⟨by positivity, (lt_max_of_lt_left hC₁).le, ?_, fun v => ?_, fun x y hxy => ?_,
    fun x y => ?_, fun x y hxy => ?_⟩
  · exact Complex.measurable_ofReal.comp (hmK.comp hsub)
  · have := (measurable_fderiv_apply_const ℝ (cutNormalKernel F a₁ a₂ b (chiScaleRadius F)
      (chiScale F) (fun μ => psiCut ε μ ^ 2) i j) v).comp hsub
    simpa [cutK2', Function.comp_def] using Complex.measurable_ofReal.comp this
  · have hne : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
    have hK := (differentiableAt_cutNormalKernel hF hκmin hε hbend i j hne).hasFDerivAt
    have hl : HasFDerivAt (fun x : E3 => y - x) (-ContinuousLinearMap.id ℝ E3) x := by
      simpa using (hasFDerivAt_id x).const_sub y
    refine (Complex.ofRealCLM.hasFDerivAt.comp x (hK.comp x hl)).congr_fderiv ?_
    ext w; simp [cutK2']
  · by_cases hxy : x = y
    · subst hxy
      simp only [cutK2, sub_self, cutNormalKernel_zero, Complex.ofReal_zero, norm_zero]
      exact mul_nonneg (lt_max_of_lt_left hC₁).le (by unfold decayProf; positivity)
    · have hne : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
      rw [cutK2, Complex.norm_real, Real.norm_eq_abs, SCAT2bWiring3D.decayProf_two_eq,
        norm_sub_rev x y]
      have hcut_le := abs_cutNormalKernel_le (F := F) (a₁ := a₁) (a₂ := a₂) (b := b)
        (S := chiScaleRadius F) (χ := chiScale F) (w := fun μ => psiCut ε μ ^ 2)
        zero_le_one
        (fun t => by rw [abs_of_nonneg (psiCut_sq_nonneg _ _)]; exact psiCut_sq_le_one _ _)
        i j (y - x)
      rw [one_mul] at hcut_le
      have hexp : Real.exp (-(F / 4) * ‖y - x‖) ≤ Real.exp (-(F / 8) * ‖y - x‖) :=
        Real.exp_le_exp.2 (by nlinarith [norm_nonneg (y - x)])
      have hbase := h₁ a₁ a₂ b hbend i j (y - x) hne
      calc |cutNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F)
              (fun μ => psiCut ε μ ^ 2) i j (y - x)|
          ≤ |frozenNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F) i j (y - x)| := hcut_le
        _ ≤ C₁ * Real.exp (-(F / 4) * ‖y - x‖) / ‖y - x‖ ^ 2 := hbase
        _ ≤ A * (Real.exp (-(F / 8) * ‖y - x‖) / ‖y - x‖ ^ 2) := by
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right
              (mul_le_mul (le_max_left _ _) hexp (Real.exp_pos _).le (le_max_of_le_left hC₁.le))
              (sq_nonneg _)
  · -- Derivative bound `‖D K_cut(Δ)‖ ≤ A e^{-(F/8)‖Δ‖} / ‖Δ‖³`
    have hne : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
    set Δ : E3 := y - x
    rw [cutK2', norm_neg, SCAT2bWiring3D.decayProf_three_eq, norm_sub_rev x y]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [Complex.ofRealCLM_norm, one_mul]
    have hΔn : 0 < ‖Δ‖ := norm_pos_iff.2 hne
    by_cases haxis : Δ 1 ^ 2 + Δ 2 ^ 2 = 0
    · -- On punctured axis `K_cut ≡ 0` locally, so `fderiv = 0`!
      have h1' : Δ 1 = 0 := by nlinarith [sq_nonneg (Δ 1), sq_nonneg (Δ 2)]
      have h2' : Δ 2 = 0 := by nlinarith [sq_nonneg (Δ 1), sq_nonneg (Δ 2)]
      have h0ne : Δ 0 ≠ 0 := by
        intro h0; apply hne; ext k; fin_cases k <;> simp [h0, h1', h2']
      set δ : ℝ := min (|Δ 0| / 2) (min 1 ((|Δ 0| / 2) / (ε / 2 + κ_max + 1)))
      have hδ : 0 < δ := by have := abs_pos.2 h0ne; positivity
      have hev : cutNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F)
          (fun μ => psiCut ε μ ^ 2) i j =ᶠ[𝓝 Δ] fun _ => (0 : ℝ) := by
        filter_upwards [Metric.ball_mem_nhds Δ hδ] with z hz
        rw [Metric.mem_ball, dist_eq_norm] at hz
        by_cases hzr : z 1 ^ 2 + z 2 ^ 2 = 0
        · simp [cutNormalKernel, hzr]
        · set r : ℝ := Real.sqrt (z 1 ^ 2 + z 2 ^ 2)
          have hr_pos : 0 < r := Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm hzr))
          have hr_lt : r < δ := by
            have hsq : r ^ 2 ≤ ‖z - Δ‖ ^ 2 := by
              rw [Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
              simp only [PiLp.sub_apply, h1', h2', sub_zero, Real.norm_eq_abs, sq_abs]
              nlinarith [sq_nonneg (z 0 - Δ 0)]
            exact lt_of_le_of_lt
              ((pow_le_pow_iff_left₀ hr_pos.le (norm_nonneg _) two_ne_zero).1 hsq) hz
          have hz0_ge : |Δ 0| / 2 ≤ |z 0| := by
            have h0 : |z 0 - Δ 0| ≤ ‖z - Δ‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z - Δ) 0
            have htri := abs_sub_abs_le_abs_sub (Δ 0) (z 0); rw [abs_sub_comm] at htri
            linarith [show δ ≤ |Δ 0| / 2 from min_le_left _ _]
          have hκ_le : |bendForm a₁ a₂ b (z 1 / r) (z 2 / r)| ≤ κ_max := by
            have hw : (z 1 / r) ^ 2 + (z 2 / r) ^ 2 = 1 := by
              rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (by positivity)]; exact div_self hzr
            set ζ : ℂ := ⟨z 1 / r, z 2 / r⟩
            have hζ : ‖ζ‖ = 1 := by rw [Complex.norm_eq_sqrt_sq_add_sq]; simp [ζ, hw]
            have hζ0 : ζ ≠ 0 := fun h => by rw [h, norm_zero] at hζ; norm_num at hζ
            have hc : Real.cos (Complex.arg ζ) = z 1 / r := by rw [Complex.cos_arg hζ0, hζ, div_one]
            have hs : Real.sin (Complex.arg ζ) = z 2 / r := by rw [Complex.sin_arg, hζ, div_one]
            rw [← hc, ← hs, abs_of_pos (lt_of_lt_of_le hκmin (hbend (Complex.arg ζ)).1)]
            exact (hbend (Complex.arg ζ)).2
          have hbig : ε / 2 ≤ |z 0 / r - bendForm a₁ a₂ b (z 1 / r) (z 2 / r) * r| := by
            have hr1 : r ≤ 1 := hr_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
            have hr2 : r ≤ (|Δ 0| / 2) / (ε / 2 + κ_max + 1) :=
              hr_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
            have hdiv : ε / 2 + κ_max + 1 ≤ |z 0| / r := by
              rw [le_div_iff₀ hr_pos]
              have := (le_div_iff₀ (by positivity : 0 < ε / 2 + κ_max + 1)).1 hr2
              linarith
            have hkr : |bendForm a₁ a₂ b (z 1 / r) (z 2 / r) * r| ≤ κ_max := by
              rw [abs_mul, abs_of_pos hr_pos]
              nlinarith [abs_nonneg (bendForm a₁ a₂ b (z 1 / r) (z 2 / r))]
            have htri := abs_sub_abs_le_abs_sub (z 0 / r) (bendForm a₁ a₂ b (z 1 / r) (z 2 / r) * r)
            rw [abs_div, abs_of_pos hr_pos] at htri; linarith
          unfold cutNormalKernel
          rw [ite_eq_right_iff.2 fun h0 => absurd h0 hzr]; dsimp only
          rw [psiCut_eq_zero hε hbig]; simp
      rw [hev.fderiv_eq, (hasFDerivAt_const (0 : ℝ) Δ).fderiv, norm_zero]
      exact mul_nonneg (lt_max_of_lt_left hC₁).le (by positivity)
    · -- Off the axis: product rule on `K_froz * psiCut(u - κ r)^2`
      let μfn : E3 → ℝ := fun z => z 0 / Real.sqrt (z 1 ^ 2 + z 2 ^ 2) -
        (a₁ * z 1 ^ 2 + 2 * b * z 1 * z 2 + a₂ * z 2 ^ 2) / Real.sqrt (z 1 ^ 2 + z 2 ^ 2)
      have hopen : IsOpen {z : E3 | z 1 ^ 2 + z 2 ^ 2 ≠ 0} :=
        isOpen_ne_fun (by fun_prop : Continuous fun z : E3 => z 1 ^ 2 + z 2 ^ 2) continuous_const
      have hev : cutNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F)
          (fun μ => psiCut ε μ ^ 2) i j =ᶠ[𝓝 Δ]
          fun z => frozenNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F) i j z *
            psiCut ε (μfn z) ^ 2 := by
        filter_upwards [hopen.mem_nhds haxis] with z hz
        unfold cutNormalKernel
        rw [ite_eq_right_iff.2 fun h0 => absurd h0 hz]
        dsimp only [μfn, bendForm]
        have hr0 : Real.sqrt (z 1 ^ 2 + z 2 ^ 2) ≠ 0 :=
          (Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm hz))).ne'
        congr 2; congr 1
        field_simp [hr0]
      rw [hev.fderiv_eq]
      obtain ⟨hdμ_diff, hdμ_le⟩ :=
        fderiv_muFn_le hκmin hκle hε hbend ha₁_le ha₂_le hb_le haxis
      have hdK : DifferentiableAt ℝ (frozenNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F)
          i j) Δ := SCAT2bWiring3D.differentiableAt_frozenNormalKernel hF hκmin hS0 hbend
        (continuous_chiScale F) i j hne
      have hdψsq : HasFDerivAt (fun z : E3 => psiCut ε (μfn z) ^ 2)
          ((2 * psiCut ε (μfn Δ) * deriv (psiCut ε) (μfn Δ)) • fderiv ℝ μfn Δ) Δ := by
        have hsq : HasDerivAt (fun t : ℝ => psiCut ε t ^ 2)
            (2 * psiCut ε (μfn Δ) * deriv (psiCut ε) (μfn Δ)) (μfn Δ) := by
          have h1 := ((contDiff_psiCut hε).differentiable (by simp) (μfn Δ)).hasDerivAt
          convert h1.mul h1 using 1
          · ext t; exact sq _
          · ring
        exact hsq.comp_hasFDerivAt Δ hdμ_diff.hasFDerivAt
      have hprod : HasFDerivAt (fun z : E3 => frozenNormalKernel F a₁ a₂ b (chiScaleRadius F)
          (chiScale F) i j z * psiCut ε (μfn z) ^ 2) _ Δ := hdK.hasFDerivAt.mul hdψsq
      rw [hprod.fderiv]
      have htri := norm_add_le
        (frozenNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F) i j Δ •
          ((2 * psiCut ε (μfn Δ) * deriv (psiCut ε) (μfn Δ)) • fderiv ℝ μfn Δ))
        (psiCut ε (μfn Δ) ^ 2 • fderiv ℝ (frozenNormalKernel F a₁ a₂ b (chiScaleRadius F)
          (chiScale F) i j) Δ)
      -- Term 1: `ψ² * ‖D K_froz‖ ≤ C₂ e^{-(F/8)‖Δ‖} / ‖Δ‖³`
      have hT1 : ‖psiCut ε (μfn Δ) ^ 2 • fderiv ℝ (frozenNormalKernel F a₁ a₂ b
          (chiScaleRadius F) (chiScale F) i j) Δ‖ ≤
          C₂ * Real.exp (-c₈ * ‖Δ‖) / ‖Δ‖ ^ 3 := by
        rw [norm_smul, Real.norm_of_nonneg (psiCut_sq_nonneg _ _)]
        have h1' := mul_le_of_le_one_left
          (norm_nonneg (fderiv ℝ (frozenNormalKernel F a₁ a₂ b (chiScaleRadius F)
            (chiScale F) i j) Δ)) (psiCut_sq_le_one ε (μfn Δ))
        have h2' := h₂ a₁ a₂ b hbend i j Δ hne
        have hexp : Real.exp (-(F / 4) * ‖Δ‖) ≤ Real.exp (-c₈ * ‖Δ‖) :=
          Real.exp_le_exp.2 (by dsimp only [c₈]; nlinarith only [hF, hΔn])
        exact h1'.trans (h2'.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp hC₂.le) (by positivity)))
      -- Term 2: `|K_froz| * 2 |ψ| |ψ'| * ‖D μfn‖` (nonzero only where `|μfn Δ| < ε / 2`!)
      have hT2 : ‖frozenNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F) i j Δ •
          ((2 * psiCut ε (μfn Δ) * deriv (psiCut ε) (μfn Δ)) • fderiv ℝ μfn Δ)‖ ≤
          (C₁ * (2 * Mψ) * (2 * P₂ + B_ab * (1 / c₈))) * Real.exp (-c₈ * ‖Δ‖) / ‖Δ‖ ^ 3 := by
        by_cases hμ : ε / 2 ≤ |μfn Δ|
        · rw [psiCut_eq_zero hε hμ, mul_zero, zero_mul, zero_smul, smul_zero, norm_zero]
          positivity
        · push Not at hμ
          simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2),
            abs_of_nonneg (psiCut_nonneg _ _)]
          have h2ψ : 2 * psiCut ε (μfn Δ) * |deriv (psiCut ε) (μfn Δ)| ≤ 2 * Mψ := by
            have h1' := mul_le_mul (psiCut_le_one ε (μfn Δ)) (hMψ (μfn Δ))
              (abs_nonneg _) zero_le_one
            linarith only [h1']
          have hdμ_norm : ‖fderiv ℝ μfn Δ‖ ≤
              2 * (1 + ε / 2 + κ_max * ‖Δ‖) ^ 2 / ‖Δ‖ + B_ab := hdμ_le hμ
          have hexp_abs : (2 * (1 + ε / 2 + κ_max * ‖Δ‖) ^ 2 + B_ab * ‖Δ‖) *
              Real.exp (-c₈ * ‖Δ‖) ≤ 2 * P₂ + B_ab * (1 / c₈) := by
            have he1 : Real.exp (-c₈ * ‖Δ‖) ≤ 1 :=
              Real.exp_le_one_iff.2 (by nlinarith only [hc₈, hΔn])
            have hinv : Real.exp (c₈ * ‖Δ‖) * Real.exp (-c₈ * ‖Δ‖) = 1 := by
              rw [← Real.exp_add]; simp
            have hn1 : ‖Δ‖ * Real.exp (-c₈ * ‖Δ‖) ≤ 1 / c₈ := by
              have hp := pow_le_exp_mul_local 1 hc₈ hΔn.le
              simp only [pow_one, Nat.cast_one] at hp
              calc ‖Δ‖ * Real.exp (-c₈ * ‖Δ‖)
                  ≤ (1 / c₈ * Real.exp (c₈ * ‖Δ‖)) * Real.exp (-c₈ * ‖Δ‖) :=
                    mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
                _ = 1 / c₈ := by rw [mul_assoc, hinv, mul_one]
            have hn2 : ‖Δ‖ ^ 2 * Real.exp (-c₈ * ‖Δ‖) ≤ (2 / c₈) ^ 2 := by
              have hp := pow_le_exp_mul_local 2 hc₈ hΔn.le
              calc ‖Δ‖ ^ 2 * Real.exp (-c₈ * ‖Δ‖)
                  ≤ ((2 / c₈) ^ 2 * Real.exp (c₈ * ‖Δ‖)) * Real.exp (-c₈ * ‖Δ‖) :=
                    mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
                _ = (2 / c₈) ^ 2 := by rw [mul_assoc, hinv, mul_one]
            have hexp_sq : (1 + ε / 2 + κ_max * ‖Δ‖) ^ 2 * Real.exp (-c₈ * ‖Δ‖) ≤ P₂ := by
              dsimp only [P₂]
              have h1' : (1 + ε / 2 + κ_max * ‖Δ‖) ^ 2 * Real.exp (-c₈ * ‖Δ‖) =
                  (1 + ε / 2) ^ 2 * Real.exp (-c₈ * ‖Δ‖) +
                  2 * (1 + ε / 2) * κ_max * (‖Δ‖ * Real.exp (-c₈ * ‖Δ‖)) +
                  κ_max ^ 2 * (‖Δ‖ ^ 2 * Real.exp (-c₈ * ‖Δ‖)) := by ring
              rw [h1']
              have ht1 : (1 + ε / 2) ^ 2 * Real.exp (-c₈ * ‖Δ‖) ≤ (1 + ε / 2) ^ 2 :=
                mul_le_of_le_one_right (by positivity) he1
              have ht2 : 2 * (1 + ε / 2) * κ_max * (‖Δ‖ * Real.exp (-c₈ * ‖Δ‖)) ≤
                  2 * (1 + ε / 2) * κ_max * (1 / c₈) :=
                mul_le_mul_of_nonneg_left hn1 (by positivity)
              have ht3 : κ_max ^ 2 * (‖Δ‖ ^ 2 * Real.exp (-c₈ * ‖Δ‖)) ≤ κ_max ^ 2 * (2 / c₈) ^ 2 :=
                mul_le_mul_of_nonneg_left hn2 (by positivity)
              linarith only [ht1, ht2, ht3]
            have hB' : B_ab * ‖Δ‖ * Real.exp (-c₈ * ‖Δ‖) ≤ B_ab * (1 / c₈) := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hn1 (by positivity)
            linarith only [hexp_sq, hB']
          have hKf := h₁ a₁ a₂ b hbend i j Δ hne
          have hexp_sp : Real.exp (-(F / 4) * ‖Δ‖) =
              Real.exp (-c₈ * ‖Δ‖) * Real.exp (-c₈ * ‖Δ‖) := by
            rw [← Real.exp_add]; congr 1; dsimp only [c₈]; ring
          have hdμ_rew : 2 * (1 + ε / 2 + κ_max * ‖Δ‖) ^ 2 / ‖Δ‖ + B_ab =
              (2 * (1 + ε / 2 + κ_max * ‖Δ‖) ^ 2 + B_ab * ‖Δ‖) / ‖Δ‖ := by
            field_simp [hΔn.ne']
          rw [hdμ_rew] at hdμ_norm
          have h12 := mul_le_mul hKf (mul_le_mul h2ψ hdμ_norm (norm_nonneg _) (by positivity))
            (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (psiCut_nonneg _ _)) (abs_nonneg _))
              (norm_nonneg _)) (by positivity)
          calc |frozenNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F) i j Δ| *
                (2 * psiCut ε (μfn Δ) * |deriv (psiCut ε) (μfn Δ)| * ‖fderiv ℝ μfn Δ‖)
              ≤ (C₁ * (Real.exp (-c₈ * ‖Δ‖) * Real.exp (-c₈ * ‖Δ‖)) / ‖Δ‖ ^ 2) *
                  (2 * Mψ * ((2 * (1 + ε / 2 + κ_max * ‖Δ‖) ^ 2 + B_ab * ‖Δ‖) / ‖Δ‖)) := by
                rw [← hexp_sp]; exact h12
            _ = C₁ * (2 * Mψ) * ((2 * (1 + ε / 2 + κ_max * ‖Δ‖) ^ 2 + B_ab * ‖Δ‖) *
                  Real.exp (-c₈ * ‖Δ‖)) * Real.exp (-c₈ * ‖Δ‖) / ‖Δ‖ ^ 3 := by ring
            _ ≤ C₁ * (2 * Mψ) * (2 * P₂ + B_ab * (1 / c₈)) * Real.exp (-c₈ * ‖Δ‖) / ‖Δ‖ ^ 3 := by
                gcongr
      calc _ ≤ C₂ * Real.exp (-c₈ * ‖Δ‖) / ‖Δ‖ ^ 3 +
              C₁ * (2 * Mψ) * (2 * P₂ + B_ab * (1 / c₈)) * Real.exp (-c₈ * ‖Δ‖) / ‖Δ‖ ^ 3 := by
            linarith only [htri, hT1, hT2]
        _ = C₃ * (Real.exp (-c₈ * ‖Δ‖) / ‖Δ‖ ^ 3) := by dsimp only [C₃]; ring
        _ ≤ A * (Real.exp (-c₈ * ‖Δ‖) / ‖Δ‖ ^ 3) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-! ## Section 7: Physical-Space Kernel Identity & `R`-Independent Commutator Bound -/

private lemma coeFn_finset_sum_L2 {ι : Type*} (s : Finset ι)
    (f : ι → Lp ℂ 2 (volume : Measure E3)) :
    ((∑ j ∈ s, f j : Lp ℂ 2 (volume : Measure E3)) : E3 → ℂ) =ᵐ[volume]
      fun ν => ∑ j ∈ s, (f j : E3 → ℂ) ν := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure E3)] with ν hν
    simpa only [Finset.sum_empty, Pi.zero_apply] using hν
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ j ∈ s, f j), ih] with ν hadd hih
    rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]

/-- The `L²` Fourier integral of a real-kernel convolution `x ↦ ∫ K(Δ) g(x + Δ) dΔ` equals
`(∫ K(Δ) e^{2π i ⟨Δ, ν⟩} dΔ) * 𝓕 g ν`. -/
private lemma fourier_shift_conv_eq {K : E3 → ℝ} {g : E3 → ℂ} (hK : Integrable K)
    (hg : Integrable g) (ν : E3) :
    𝓕 (fun x : E3 => ∫ Δ : E3, (K Δ : ℂ) * g (x + Δ)) ν =
      (∫ Δ : E3, (K Δ : ℂ) * (Real.fourierChar (inner ℝ Δ ν) : ℂ)) * 𝓕 g ν := by
  have hbase : Integrable (fun q : E3 × E3 => (K q.2 : ℂ) * g q.1) (volume.prod volume) :=
    (hg.mul_prod hK.ofReal).congr (.of_forall fun _ => mul_comm _ _)
  have hmp : MeasurePreserving (fun p : E3 × E3 => (p.1 + p.2, p.2))
      (volume.prod volume) (volume.prod volume) :=
    measurePreserving_add_prod (volume : Measure E3) (volume : Measure E3)
  have hshift : Integrable (fun p : E3 × E3 => (K p.2 : ℂ) * g (p.1 + p.2))
      (volume.prod volume) :=
    hmp.integrable_comp_of_integrable hbase
  have hch : Continuous (fun p : E3 × E3 => (Real.fourierChar (-inner ℝ p.1 ν) : ℂ)) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (Continuous.neg (continuous_inner.comp (continuous_fst.prodMk continuous_const))))
  have hprod : Integrable (fun p : E3 × E3 =>
      (Real.fourierChar (-inner ℝ p.1 ν) : ℂ) * ((K p.2 : ℂ) * g (p.1 + p.2)))
      (volume.prod volume) := by
    refine hshift.norm.mono' (hch.aestronglyMeasurable.mul hshift.aestronglyMeasurable)
      (.of_forall fun p => ?_)
    rw [norm_mul, Circle.norm_coe, one_mul]
  rw [Real.fourier_eq]
  have hpush : ∀ x : E3,
      Real.fourierChar (-inner ℝ x ν) • (∫ Δ : E3, (K Δ : ℂ) * g (x + Δ)) =
        ∫ Δ : E3, (Real.fourierChar (-inner ℝ x ν) : ℂ) * ((K Δ : ℂ) * g (x + Δ)) := fun x => by
    rw [Circle.smul_def, smul_eq_mul, ← integral_const_mul]
  simp_rw [hpush]
  rw [integral_integral_swap hprod]
  have hinner : ∀ Δ : E3,
      ∫ x : E3, (Real.fourierChar (-inner ℝ x ν) : ℂ) * ((K Δ : ℂ) * g (x + Δ)) =
        ((K Δ : ℂ) * (Real.fourierChar (inner ℝ Δ ν) : ℂ)) * 𝓕 g ν := by
    intro Δ
    have hrew : ∀ x : E3,
        (Real.fourierChar (-inner ℝ x ν) : ℂ) * ((K Δ : ℂ) * g (x + Δ)) =
          ((K Δ : ℂ) * (Real.fourierChar (inner ℝ Δ ν) : ℂ)) *
            ((Real.fourierChar (-inner ℝ (x + Δ) ν) : ℂ) * g (x + Δ)) := by
      intro x
      have hchar : (Real.fourierChar (inner ℝ Δ ν) : ℂ) *
          (Real.fourierChar (-inner ℝ (x + Δ) ν) : ℂ) =
          (Real.fourierChar (-inner ℝ x ν) : ℂ) := by
        rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
        congr 2
        rw [inner_add_left]
        ring
      calc (Real.fourierChar (-inner ℝ x ν) : ℂ) * ((K Δ : ℂ) * g (x + Δ))
          = (K Δ : ℂ) * ((Real.fourierChar (-inner ℝ x ν) : ℂ) * g (x + Δ)) := by ring
        _ = (K Δ : ℂ) * (((Real.fourierChar (inner ℝ Δ ν) : ℂ) *
              (Real.fourierChar (-inner ℝ (x + Δ) ν) : ℂ)) * g (x + Δ)) := by rw [hchar]
        _ = _ := by ring
    simp_rw [hrew]
    rw [integral_const_mul, integral_add_right_eq_self
      (fun y : E3 => (Real.fourierChar (-inner ℝ y ν) : ℂ) * g y) Δ, Real.fourier_eq]
    congr 1
  simp_rw [hinner]
  rw [integral_mul_const]

/-- **Physical-space kernel identity**: component `i` of `cutNormalOpL2 w` equals the sum over `j`
of the `FrozenKernel` physical integral operators `(hFK i j).op (comp j w)`. -/
theorem cutNormalOpL2_comp_eq_frozenOp {F κ_min κ_max a₁ a₂ b ε A : ℝ} (hF : 1 ≤ F)
    (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hε : 0 < ε)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    (hFK : ∀ i j : Fin 6,
      FrozenKernel (cutK2 F a₁ a₂ b ε i j) (cutK2' F a₁ a₂ b ε i j) A (F / 8))
    (i : Fin 6) (w : L2S) :
    comp i (cutNormalOpL2 hF hκmin hκle hε hbend w) =
      ∑ j : Fin 6, (hFK i j).op (comp j w) := by
  have hF0 : 0 < F := lt_of_lt_of_le one_pos hF
  have hS0 : 0 < chiScaleRadius F := chiScaleRadius_pos hF0
  let P : L2S →L[ℂ] Lp ℂ 2 (volume : Measure E3) :=
    (comp i).comp (cutNormalOpL2 hF hκmin hκle hε hbend)
  let Q : L2S →L[ℂ] Lp ℂ 2 (volume : Measure E3) :=
    ∑ j : Fin 6, (hFK i j).op.comp (comp j)
  suffices hPQ : P = Q by
    have := congrArg (fun T : L2S →L[ℂ] Lp ℂ 2 (volume : Measure E3) => T w) hPQ
    simpa only [P, Q, ContinuousLinearMap.comp_apply, FunLike.coe_sum,
      Finset.sum_apply] using this
  refine DivL2Extension3D.eq_of_eq_on_smooth fun g hgc hgd => ?_
  let u : L2S := DivL2Extension3D.toL2 (DivL2Extension3D.smoothC1c g hgc hgd)
  have hgj_cont : ∀ j : Fin 6, Continuous (fun x : E3 => (g x).ofLp j) := fun j =>
    (EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp hgd.continuous
  have hgj_supp : ∀ j : Fin 6, HasCompactSupport (fun x : E3 => (g x).ofLp j) := fun j =>
    hgc.comp_left (g := fun y : S6 => y.ofLp j) (by simp)
  have hgj_l1 : ∀ j : Fin 6, Integrable (fun x : E3 => (g x).ofLp j) := fun j =>
    (hgj_cont j).integrable_of_hasCompactSupport (hgj_supp j)
  have hgj_l2 : ∀ j : Fin 6, MemLp (fun x : E3 => (g x).ofLp j) 2 := fun j =>
    (hgj_cont j).memLp_of_hasCompactSupport (hgj_supp j)
  have hcomp_u : ∀ j : Fin 6, comp j u = (hgj_l2 j).toLp (fun x : E3 => (g x).ofLp j) := by
    intro j
    refine Lp.ext ?_
    filter_upwards [(EuclideanSpace.proj (𝕜 := ℂ) j).coeFn_compLpL u,
      (DivL2Extension3D.toL2_ae (DivL2Extension3D.smoothC1c g hgc hgd)),
      (hgj_l2 j).coeFn_toLp] with x h1 h2 h3
    change ((EuclideanSpace.proj (𝕜 := ℂ) j).compLpL 2 volume u : E3 → ℂ) x = _
    rw [h1, h3]
    change ((u : E3 → S6) x).ofLp j = (g x).ofLp j
    rw [h2]; rfl
  -- Compare via `Lp.fourierTransformₗᵢ E3 ℂ`
  apply (Lp.fourierTransformₗᵢ E3 ℂ).injective
  refine Lp.ext ?_
  have hLHS : ((Lp.fourierTransformₗᵢ E3 ℂ (P u) : Lp ℂ 2 volume) : E3 → ℂ) =ᵐ[volume]
      fun ν => ∑ j : Fin 6,
        scatCutMatSym F a₁ a₂ b (chiScaleRadius F) (chiScale F) (fun μ => psiCut ε μ ^ 2)
          (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) i j *
          𝓕 (fun x : E3 => (g x).ofLp j) ν := by
    have h1 := comp_fourierS6_ae (cutNormalOpL2 hF hκmin hκle hε hbend u) i
    have h2 := fourierS6_cutNormalOpL2 hF hκmin hκle hε hbend u
    have h3 : ∀ j : Fin 6,
        ((Lp.fourierTransformₗᵢ E3 ℂ (comp j u) : Lp ℂ 2 (volume : Measure E3)) : E3 → ℂ) =ᵐ[volume]
          𝓕 (fun x : E3 => (g x).ofLp j) := fun j => by
      rw [hcomp_u j]
      exact FourierPlancherelL1L2.fourier_toLp_ae_eq (hgj_l1 j) (hgj_l2 j)
    have h4 : ∀ j : Fin 6, (fun ν : E3 => (fourierS6 u : E3 → S6) ν j) =ᵐ[volume]
        𝓕 (fun x : E3 => (g x).ofLp j) := fun j =>
      (comp_fourierS6_ae u j).symm.trans (h3 j)
    have h4all : ∀ᵐ ν ∂volume, ∀ j : Fin 6,
        (fourierS6 u : E3 → S6) ν j = 𝓕 (fun x : E3 => (g x).ofLp j) ν :=
      ae_all_iff.2 h4
    filter_upwards [h1, h2, h4all] with ν hν1 hν2 hν4
    change ((Lp.fourierTransformₗᵢ E3 ℂ
      (comp i (cutNormalOpL2 hF hκmin hκle hε hbend u)) : Lp ℂ 2 volume) : E3 → ℂ) ν = _
    rw [hν1, hν2]
    simp only [cutSymCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, scatCutOpSym]
    exact Finset.sum_congr rfl fun j _ => by rw [hν4 j]
  have hRHS_term : ∀ j : Fin 6,
      ((Lp.fourierTransformₗᵢ E3 ℂ ((hFK i j).op (comp j u)) : Lp ℂ 2 volume) : E3 → ℂ) =ᵐ[volume]
        fun ν =>
          scatCutMatSym F a₁ a₂ b (chiScaleRadius F) (chiScale F) (fun μ => psiCut ε μ ^ 2)
            (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) i j *
            𝓕 (fun x : E3 => (g x).ofLp j) ν := by
    intro j
    let K : E3 → ℝ :=
      cutNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F) (fun μ => psiCut ε μ ^ 2) i j
    have hψb : ∀ t : ℝ, |psiCut ε t ^ 2| ≤ 1 := fun t => by
      rw [abs_of_nonneg (psiCut_sq_nonneg _ _)]; exact psiCut_sq_le_one _ _
    have hK_int : Integrable K :=
      integrable_cutNormalKernel hF0 hκmin hS0 hbend (continuous_chiScale F)
        ((contDiff_psiCut hε).continuous.pow 2) zero_le_one hψb i j
    have him0 : (hFK i j).schurIm.op (comp j u) = 0 := by
      refine Lp.ext ?_
      filter_upwards [(hFK i j).schurIm.op_ae (comp j u), Lp.coeFn_zero ℂ 2 volume] with x hx h0
      rw [hx, h0]
      simp [cutK2]
    have hop_eq : (hFK i j).op (comp j u) = (hFK i j).schurRe.op (comp j u) := by
      change (hFK i j).schurRe.op (comp j u) + Complex.I • (hFK i j).schurIm.op (comp j u) = _
      rw [him0, smul_zero, add_zero]
    have hcu : (comp j u : E3 → ℂ) =ᵐ[volume] fun x => (g x).ofLp j := by
      rw [hcomp_u j]; exact (hgj_l2 j).coeFn_toLp
    let conv : E3 → ℂ := fun x => ∫ Δ : E3, (K Δ : ℂ) * (g (x + Δ)).ofLp j
    have hconv_ae : (((hFK i j).op (comp j u) : Lp ℂ 2 volume) : E3 → ℂ) =ᵐ[volume] conv := by
      rw [hop_eq]
      filter_upwards [(hFK i j).schurRe.op_ae (comp j u)] with x hx
      rw [hx]
      have hre : ∀ y : E3, (((cutK2 F a₁ a₂ b ε i j x y).re : ℝ) : ℂ) = (K (y - x) : ℂ) :=
        fun y => by simp [cutK2, K]
      have h1 : ∫ y : E3, (((cutK2 F a₁ a₂ b ε i j x y).re : ℝ) : ℂ) *
          (comp j u : E3 → ℂ) y = ∫ y : E3, (K (y - x) : ℂ) * (g y).ofLp j := by
        refine integral_congr_ae ?_
        filter_upwards [hcu] with y hy
        rw [hre y, hy]
      rw [h1]
      have htr := integral_add_left_eq_self (μ := (volume : Measure E3))
        (fun y : E3 => (K (y - x) : ℂ) * (g y).ofLp j) x
      simpa [conv, add_sub_cancel_left] using htr.symm
    have hconv_l2 : MemLp conv 2 := (Lp.memLp _).ae_eq hconv_ae
    have hconv_l1 : Integrable conv := by
      have hbase : Integrable (fun q : E3 × E3 => (K q.2 : ℂ) * (g q.1).ofLp j)
          (volume.prod volume) :=
        ((hgj_l1 j).mul_prod hK_int.ofReal).congr (.of_forall fun _ => mul_comm _ _)
      have hmp : MeasurePreserving (fun p : E3 × E3 => (p.1 + p.2, p.2))
          (volume.prod volume) (volume.prod volume) :=
        measurePreserving_add_prod (volume : Measure E3) (volume : Measure E3)
      exact (hmp.integrable_comp_of_integrable hbase).integral_prod_left
    have htoLp : (hFK i j).op (comp j u) = hconv_l2.toLp conv :=
      Lp.ext (hconv_ae.trans hconv_l2.coeFn_toLp.symm)
    rw [htoLp]
    refine (FourierPlancherelL1L2.fourier_toLp_ae_eq hconv_l1 hconv_l2).trans
      (.of_forall fun ν => ?_)
    rw [fourier_shift_conv_eq hK_int (hgj_l1 j) ν]
    congr 1
    exact fourier_cutNormalKernel hF0 hκmin hS0 hbend (continuous_chiScale F)
      ((contDiff_psiCut hε).continuous.pow 2)
      (fun t => by simp [psiCut_even]) zero_le_one hψb i j ν
  have hRHS : ((Lp.fourierTransformₗᵢ E3 ℂ (Q u) : Lp ℂ 2 volume) : E3 → ℂ) =ᵐ[volume]
      fun ν => ∑ j : Fin 6,
        scatCutMatSym F a₁ a₂ b (chiScaleRadius F) (chiScale F) (fun μ => psiCut ε μ ^ 2)
          (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) i j *
          𝓕 (fun x : E3 => (g x).ofLp j) ν := by
    have hmap : Lp.fourierTransformₗᵢ E3 ℂ (Q u) =
        ∑ j : Fin 6, Lp.fourierTransformₗᵢ E3 ℂ ((hFK i j).op (comp j u)) := by
      simp only [Q, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.comp_apply, map_sum]
    rw [hmap]
    have hsum_ae := coeFn_finset_sum_L2 (Finset.univ : Finset (Fin 6))
      (fun j => Lp.fourierTransformₗᵢ E3 ℂ ((hFK i j).op (comp j u)))
    have hall := ae_all_iff.2 hRHS_term
    filter_upwards [hsum_ae, hall] with ν hνs hνt
    rw [hνs]
    exact Finset.sum_congr rfl fun j _ => hνt j
  exact hLHS.trans hRHS.symm

private lemma wSq_finset_sum_six_le (g : Fin 6 → Lp ℂ 2 (volume : Measure E3))
    (hg : ∀ j : Fin 6, HalfSobolevDomainWiring3D.WInt (halfWeight 1) (g j)) :
    wSq (halfWeight 1) (∑ j : Fin 6, g j) ≤ 6 * ∑ j : Fin 6, wSq (halfWeight 1) (g j) := by
  have hsum_ae := coeFn_finset_sum_L2 (Finset.univ : Finset (Fin 6)) g
  have hint_rhs : Integrable (fun ν : E3 =>
      6 * ∑ j : Fin 6, halfWeight 1 ν ^ 2 * ‖(g j : E3 → ℂ) ν‖ ^ 2) :=
    (integrable_finsetSum _ fun j _ => hg j).const_mul 6
  have hpt : ∀ᵐ ν ∂volume,
      halfWeight 1 ν ^ 2 * ‖((∑ j : Fin 6, g j : Lp ℂ 2 volume) : E3 → ℂ) ν‖ ^ 2 ≤
        6 * ∑ j : Fin 6, halfWeight 1 ν ^ 2 * ‖(g j : E3 → ℂ) ν‖ ^ 2 := by
    filter_upwards [hsum_ae] with ν hν
    rw [hν]
    have htri : ‖∑ j : Fin 6, (g j : E3 → ℂ) ν‖ ≤ ∑ j : Fin 6, ‖(g j : E3 → ℂ) ν‖ :=
      norm_sum_le _ _
    have hcs : (∑ j : Fin 6, ‖(g j : E3 → ℂ) ν‖) ^ 2 ≤
        6 * ∑ j : Fin 6, ‖(g j : E3 → ℂ) ν‖ ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun j : Fin 6 => ‖(g j : E3 → ℂ) ν‖)
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
    calc halfWeight 1 ν ^ 2 * ‖∑ j : Fin 6, (g j : E3 → ℂ) ν‖ ^ 2
        ≤ halfWeight 1 ν ^ 2 * (6 * ∑ j : Fin 6, ‖(g j : E3 → ℂ) ν‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = 6 * ∑ j : Fin 6, halfWeight 1 ν ^ 2 * ‖(g j : E3 → ℂ) ν‖ ^ 2 := by
          rw [mul_left_comm, Finset.mul_sum]
  have hint_lhs : Integrable (fun ν : E3 =>
      halfWeight 1 ν ^ 2 * ‖((∑ j : Fin 6, g j : Lp ℂ 2 volume) : E3 → ℂ) ν‖ ^ 2) := by
    have hw_c : Continuous (halfWeight 1) := by unfold halfWeight; fun_prop
    refine hint_rhs.mono'
      ((hw_c.aestronglyMeasurable.pow 2).mul ((Lp.aestronglyMeasurable _).norm.pow 2)) ?_
    filter_upwards [hpt] with ν hν
    rw [Real.norm_of_nonneg (by positivity)]
    exact hν
  calc wSq (halfWeight 1) (∑ j : Fin 6, g j)
      ≤ ∫ ν : E3, 6 * ∑ j : Fin 6, halfWeight 1 ν ^ 2 * ‖(g j : E3 → ℂ) ν‖ ^ 2 :=
        integral_mono_ae hint_lhs hint_rhs hpt
    _ = 6 * ∑ j : Fin 6, wSq (halfWeight 1) (g j) := by
        rw [integral_const_mul, integral_finsetSum _ fun j _ => hg j]; rfl

private lemma sum_norm_comp_sq (w : L2S) : ∑ j : Fin 6, ‖comp j w‖ ^ 2 = ‖w‖ ^ 2 := by
  have hnorm : ∀ j : Fin 6, ‖comp j w‖ ^ 2 =
      ∫ x : E3, ‖((w : E3 → S6) x).ofLp j‖ ^ 2 := fun j => by
    rw [HalfSobolevDomainWiring3D.norm_sq_L2]
    refine integral_congr_ae ?_
    filter_upwards [(EuclideanSpace.proj (𝕜 := ℂ) j).coeFn_compLpL w] with x hx
    change ‖((EuclideanSpace.proj (𝕜 := ℂ) j).compLpL 2 volume w : E3 → ℂ) x‖ ^ 2 = _
    rw [hx]; rfl
  simp_rw [hnorm]
  rw [← integral_finsetSum _ fun j _ =>
    ((Lp.memLp (comp j w)).integrable_norm_pow two_ne_zero).congr (by
      filter_upwards [(EuclideanSpace.proj (𝕜 := ℂ) j).coeFn_compLpL w] with x hx
      change ‖((EuclideanSpace.proj (𝕜 := ℂ) j).compLpL 2 volume w : E3 → ℂ) x‖ ^ 2 = _
      rw [hx]; rfl)]
  rw [FrozenHodgeGrad3D.norm_sq_eq_integral]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only []
  rw [EuclideanSpace.norm_sq_eq]

private lemma comp_cutL_eq_mulOp {φ : E3 → ℝ} (hφ1 : ContDiff ℝ 1 φ) {G : ℝ}
    (hM : ∀ x, |φ x| ≤ 1) (hCut : ScatCommutatorBound3D.CutOff φ 1 G) (i : Fin 6) (v : L2S) :
    comp i (DivL2Extension3D.cutL φ hφ1 hM v) =
      HalfSobolevDomainWiring3D.mulOp hCut.measurable hCut.bound (comp i v) := by
  have hCLM : (comp i).comp (DivL2Extension3D.cutL φ hφ1 hM) =
      ((HalfSobolevDomainWiring3D.mulOp hCut.measurable hCut.bound).mkContinuous 1
        (fun u => by
          simpa only [one_mul] using
            WeakDerivToFourierH1_3D.norm_mulOp_le hCut.measurable hCut.bound u)).comp
        (comp i) := by
    refine DivL2Extension3D.eq_of_eq_on_smooth fun g hgc hgd => ?_
    let u := DivL2Extension3D.toL2 (DivL2Extension3D.smoothC1c g hgc hgd)
    simp only [ContinuousLinearMap.comp_apply, LinearMap.mkContinuous_apply]
    rw [DivL2Extension3D.cutL_toL2]
    refine Lp.ext ?_
    filter_upwards [(EuclideanSpace.proj (𝕜 := ℂ) i).coeFn_compLpL
        (DivL2Extension3D.toL2 (DivL2Extension3D.cutLin φ hφ1
          (DivL2Extension3D.smoothC1c g hgc hgd))),
      DivL2Extension3D.toL2_ae (DivL2Extension3D.cutLin φ hφ1
        (DivL2Extension3D.smoothC1c g hgc hgd)),
      HalfSobolevDomainWiring3D.mulOp_ae hCut.measurable hCut.bound (comp i u),
      (EuclideanSpace.proj (𝕜 := ℂ) i).coeFn_compLpL u,
      DivL2Extension3D.toL2_ae (DivL2Extension3D.smoothC1c g hgc hgd)] with x h1 h2 h3 h4 h5
    change ((EuclideanSpace.proj (𝕜 := ℂ) i).compLpL 2 volume _ : E3 → ℂ) x = _
    rw [h1, h3]
    change ((_ : E3 → S6) x).ofLp i =
      (φ x : ℂ) * ((EuclideanSpace.proj (𝕜 := ℂ) i).compLpL 2 volume u : E3 → ℂ) x
    rw [h2, h4]
    change (φ x : ℂ) * (g x).ofLp i = (φ x : ℂ) * ((u : E3 → S6) x).ofLp i
    rw [h5]; rfl
  have h := congrArg (fun T => T v) hCLM
  simpa only [ContinuousLinearMap.comp_apply, LinearMap.mkContinuous_apply] using h

/-- **`R`-independent `boxH1` commutator bound for `cutNormalOpL2`**: for any `F ≥ 1`, any
admissible bend, and any `C¹` cutoff `φ` with `|φ| ≤ 1` and `‖dφ‖ ≤ G`,
`boxH1 (cutL φ (cutNormalOpL2 w) - cutNormalOpL2 (cutL φ w)) ≤ C_comm(F) * G * ‖w‖`. -/
theorem cutNormalOpL2_commutator_boxH1_le {F κ_min κ_max ε : ℝ} (hF : 1 ≤ F)
    (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hε : 0 < ε) :
    ∃ C_comm > 0, ∀ (a₁ a₂ b : ℝ)
      (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
      {φ : E3 → ℝ} (hφ1 : ContDiff ℝ 1 φ) {G : ℝ} (hM : ∀ x, |φ x| ≤ 1),
      (∀ x, ‖fderiv ℝ φ x‖ ≤ G) → ∀ (w : L2S),
      boxH1 (DivL2Extension3D.cutL φ hφ1 hM (cutNormalOpL2 hF hκmin hκle hε hbend w) -
          cutNormalOpL2 hF hκmin hκle hε hbend (DivL2Extension3D.cutL φ hφ1 hM w)) ≤
        C_comm * G * ‖w‖ := by
  have hF0 : 0 < F := lt_of_lt_of_le one_pos hF
  obtain ⟨A, hA, hFK⟩ := frozenKernel_cutNormal hF0 hκmin hκle hε
  let c : ℝ := F / 8
  have hc : 0 < c := by positivity
  let B0 : ℝ := 4 * (4 * Real.pi / c ^ 2) * A
  let B1 : ℝ := 4 * (4 * Real.pi / c) * A
  let C_comm : ℝ := 6 * Real.sqrt (B0 ^ 2 + 3 * B1 ^ 2 / 4)
  have hC_pos : 0 < C_comm := by
    have hB0 : 0 < B0 := by positivity
    have : 0 < B0 ^ 2 + 3 * B1 ^ 2 / 4 := by positivity
    positivity
  refine ⟨C_comm, hC_pos, fun a₁ a₂ b hbend φ hφ1 G hM hG w => ?_⟩
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  have hCut : ScatCommutatorBound3D.CutOff φ 1 G :=
    ⟨hφ1.differentiable one_ne_zero, hM, hG⟩
  let commV : L2S :=
    DivL2Extension3D.cutL φ hφ1 hM (cutNormalOpL2 hF hκmin hκle hε hbend w) -
      cutNormalOpL2 hF hκmin hκle hε hbend (DivL2Extension3D.cutL φ hφ1 hM w)
  have hcomp_comm : ∀ i : Fin 6,
      comp i commV = ∑ j : Fin 6, (hFK a₁ a₂ b hbend i j).comm hCut (comp j w) := by
    intro i
    rw [map_sub, comp_cutL_eq_mulOp hφ1 hM hCut i,
      cutNormalOpL2_comp_eq_frozenOp hF hκmin hκle hε hbend (hFK a₁ a₂ b hbend) i w,
      cutNormalOpL2_comp_eq_frozenOp hF hκmin hκle hε hbend (hFK a₁ a₂ b hbend) i
        (DivL2Extension3D.cutL φ hφ1 hM w)]
    simp_rw [map_sum, comp_cutL_eq_mulOp hφ1 hM hCut, ← Finset.sum_sub_distrib]
    rfl
  have hterm : ∀ i j : Fin 6,
      HalfSobolevDomainWiring3D.WInt (halfWeight 1)
          (Lp.fourierTransformₗᵢ E3 ℂ ((hFK a₁ a₂ b hbend i j).comm hCut (comp j w))) ∧
        wSq (halfWeight 1)
          (Lp.fourierTransformₗᵢ E3 ℂ ((hFK a₁ a₂ b hbend i j).comm hCut (comp j w))) ≤
        (B0 ^ 2 + 3 * B1 ^ 2 / 4) * G ^ 2 * ‖comp j w‖ ^ 2 := by
    intro i j
    have h1 := (hFK a₁ a₂ b hbend i j).h1_commutator_le hCut (comp j w)
    refine ⟨h1.1, h1.2.trans_eq ?_⟩
    dsimp only [B0, B1, c]; ring
  have hrow : ∀ i : Fin 6,
      wSq (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ (comp i commV)) ≤
        6 * (B0 ^ 2 + 3 * B1 ^ 2 / 4) * G ^ 2 * ∑ j : Fin 6, ‖comp j w‖ ^ 2 := by
    intro i
    rw [hcomp_comm i, map_sum]
    have h1 := wSq_finset_sum_six_le
      (fun j => Lp.fourierTransformₗᵢ E3 ℂ ((hFK a₁ a₂ b hbend i j).comm hCut (comp j w)))
      (fun j => (hterm i j).1)
    calc _ ≤ 6 * ∑ j : Fin 6, wSq (halfWeight 1)
            (Lp.fourierTransformₗᵢ E3 ℂ ((hFK a₁ a₂ b hbend i j).comm hCut (comp j w))) := h1
      _ ≤ 6 * ∑ j : Fin 6, ((B0 ^ 2 + 3 * B1 ^ 2 / 4) * G ^ 2 * ‖comp j w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => (hterm i j).2) (by norm_num)
      _ = _ := by rw [← Finset.mul_sum]; ring
  have htot : ∑ i : Fin 6, wSq (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ (comp i commV)) ≤
      (C_comm * G * ‖w‖) ^ 2 := by
    calc ∑ i : Fin 6, wSq (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ (comp i commV))
        ≤ ∑ _i : Fin 6, 6 * (B0 ^ 2 + 3 * B1 ^ 2 / 4) * G ^ 2 * ∑ j : Fin 6, ‖comp j w‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => hrow i
      _ = 36 * (B0 ^ 2 + 3 * B1 ^ 2 / 4) * G ^ 2 * ‖w‖ ^ 2 := by
          rw [sum_norm_comp_sq w, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast; ring
      _ = (C_comm * G * ‖w‖) ^ 2 := by
          have hCsq : C_comm ^ 2 = 36 * (B0 ^ 2 + 3 * B1 ^ 2 / 4) := by
            dsimp only [C_comm]
            rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
          linear_combination - G ^ 2 * ‖w‖ ^ 2 * hCsq
  calc boxH1 commV
      = Real.sqrt (∑ i : Fin 6, wSq (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ (comp i commV))) :=
        rfl
    _ ≤ Real.sqrt ((C_comm * G * ‖w‖) ^ 2) := Real.sqrt_le_sqrt htot
    _ = C_comm * G * ‖w‖ := Real.sqrt_sq (by positivity)

/-- Componentwise `H¹` integrability on `L2S`. -/
def WIntS6 (v : L2S) : Prop :=
  ∀ i : Fin 6, HalfSobolevDomainWiring3D.WInt (halfWeight 1)
    (Lp.fourierTransformₗᵢ E3 ℂ (comp i v))

lemma WIntS6.neg {v : L2S} (hv : WIntS6 v) : WIntS6 (-v) := by
  intro i
  rw [map_neg, map_neg]
  refine (hv i).congr ?_
  filter_upwards [Lp.coeFn_neg (Lp.fourierTransformₗᵢ E3 ℂ (comp i v))] with ν hν
  rw [hν, Pi.neg_apply, norm_neg]

lemma boxH1_neg (v : L2S) : boxH1 (-v) = boxH1 v := by
  unfold boxH1
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_neg, map_neg]
  unfold wSq
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_neg (Lp.fourierTransformₗᵢ E3 ℂ (comp i v))] with ν hν
  rw [hν, Pi.neg_apply, norm_neg]

lemma WIntS6.add {a b : L2S} (ha : WIntS6 a) (hb : WIntS6 b) : WIntS6 (a + b) := by
  intro i
  rw [map_add, map_add]
  have hsum : Integrable (fun ν : E3 =>
      2 * (halfWeight 1 ν ^ 2 * ‖(Lp.fourierTransformₗᵢ E3 ℂ (comp i a) : E3 → ℂ) ν‖ ^ 2) +
      2 * (halfWeight 1 ν ^ 2 * ‖(Lp.fourierTransformₗᵢ E3 ℂ (comp i b) : E3 → ℂ) ν‖ ^ 2)) :=
    ((ha i).const_mul 2).add ((hb i).const_mul 2)
  refine hsum.mono'
    (((by unfold halfWeight; fun_prop : Continuous (halfWeight 1)).aestronglyMeasurable.pow 2).mul
      ((Lp.aestronglyMeasurable _).norm.pow 2)) ?_
  filter_upwards [Lp.coeFn_add (Lp.fourierTransformₗᵢ E3 ℂ (comp i a))
    (Lp.fourierTransformₗᵢ E3 ℂ (comp i b))] with ν hν
  rw [Real.norm_of_nonneg (by positivity), hν, Pi.add_apply]
  have h1 := pow_le_pow_left₀ (norm_nonneg _)
    (norm_add_le ((Lp.fourierTransformₗᵢ E3 ℂ (comp i a) : E3 → ℂ) ν)
      ((Lp.fourierTransformₗᵢ E3 ℂ (comp i b) : E3 → ℂ) ν)) 2
  have h2 : ‖(Lp.fourierTransformₗᵢ E3 ℂ (comp i a) : E3 → ℂ) ν +
      (Lp.fourierTransformₗᵢ E3 ℂ (comp i b) : E3 → ℂ) ν‖ ^ 2 ≤
      2 * ‖(Lp.fourierTransformₗᵢ E3 ℂ (comp i a) : E3 → ℂ) ν‖ ^ 2 +
      2 * ‖(Lp.fourierTransformₗᵢ E3 ℂ (comp i b) : E3 → ℂ) ν‖ ^ 2 := by
    nlinarith [sq_nonneg (‖(Lp.fourierTransformₗᵢ E3 ℂ (comp i a) : E3 → ℂ) ν‖ -
      ‖(Lp.fourierTransformₗᵢ E3 ℂ (comp i b) : E3 → ℂ) ν‖)]
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (halfWeight 1 ν))
  linarith

lemma WIntS6.sub {a b : L2S} (ha : WIntS6 a) (hb : WIntS6 b) : WIntS6 (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

private lemma sq_le_sq_add_of_young {S A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ {t : ℝ}, 0 < t → S ≤ (1 + t) * A ^ 2 + (1 + t⁻¹) * B ^ 2) :
    S ≤ (A + B) ^ 2 := by
  by_cases hpa : A = 0
  · by_contra hlt
    push Not at hlt
    let δ : ℝ := S - B ^ 2
    have hδ : 0 < δ := by rw [hpa, zero_add] at hlt; linarith
    let t : ℝ := max 1 (2 * B ^ 2 / δ)
    have ht : 0 < t := lt_of_lt_of_le one_pos (le_max_left _ _)
    have h1 := h ht
    rw [hpa, zero_pow two_ne_zero, mul_zero, zero_add] at h1
    have ht2 : 2 * B ^ 2 / δ ≤ t := le_max_right _ _
    have hinv : t⁻¹ * B ^ 2 ≤ δ / 2 := by
      rw [inv_mul_le_iff₀ ht]
      have := (div_le_iff₀ hδ).1 ht2
      linarith
    linarith
  · by_cases hpb : B = 0
    · by_contra hlt
      push Not at hlt
      let δ : ℝ := S - A ^ 2
      have hδ : 0 < δ := by rw [hpb, add_zero] at hlt; linarith
      let t : ℝ := min 1 (δ / (2 * A ^ 2 + 1))
      have ht : 0 < t := lt_min one_pos (div_pos hδ (by positivity))
      have h1 := h ht
      rw [hpb, zero_pow two_ne_zero, mul_zero, add_zero] at h1
      have ht2 : t ≤ δ / (2 * A ^ 2 + 1) := min_le_right _ _
      have hmul : t * A ^ 2 ≤ δ / 2 := by
        have := (le_div_iff₀ (by positivity : 0 < 2 * A ^ 2 + 1)).1 ht2
        nlinarith [sq_nonneg A]
      linarith
    · have hpa' : 0 < A := lt_of_le_of_ne hA (Ne.symm hpa)
      have hpb' : 0 < B := lt_of_le_of_ne hB (Ne.symm hpb)
      have h1 := h (div_pos hpb' hpa')
      have heq : (1 + B / A) * A ^ 2 + (1 + (B / A)⁻¹) * B ^ 2 = (A + B) ^ 2 := by
        field_simp [hpa'.ne', hpb'.ne']; ring
      linarith

/-- **Triangle inequality for `boxH1`** on `H¹`-integrable fields. -/
theorem boxH1_add_le {a b : L2S} (ha : WIntS6 a) (hb : WIntS6 b) :
    boxH1 (a + b) ≤ boxH1 a + boxH1 b := by
  have hna : 0 ≤ boxH1 a := Real.sqrt_nonneg _
  have hnb : 0 ≤ boxH1 b := Real.sqrt_nonneg _
  have hsq_add : ∀ {t : ℝ}, 0 < t →
      ∑ i : Fin 6, wSq (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ (comp i (a + b))) ≤
        (1 + t) * boxH1 a ^ 2 + (1 + t⁻¹) * boxH1 b ^ 2 := by
    intro t ht
    have hbox_a : ∑ i : Fin 6, wSq (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ (comp i a)) =
        boxH1 a ^ 2 := by
      unfold boxH1
      exact (Real.sq_sqrt (Finset.sum_nonneg fun i _ =>
        integral_nonneg fun _ => by positivity)).symm
    have hbox_b : ∑ i : Fin 6, wSq (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ (comp i b)) =
        boxH1 b ^ 2 := by
      unfold boxH1
      exact (Real.sq_sqrt (Finset.sum_nonneg fun i _ =>
        integral_nonneg fun _ => by positivity)).symm
    have hi : ∀ i : Fin 6,
        wSq (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ (comp i (a + b))) ≤
          (1 + t) * wSq (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ (comp i a)) +
          (1 + t⁻¹) * wSq (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ (comp i b)) := by
      intro i
      have hW := ha.add hb i
      rw [map_add, map_add] at hW ⊢
      have hrhs : Integrable (fun ν : E3 =>
          (1 + t) *
            (halfWeight 1 ν ^ 2 * ‖(Lp.fourierTransformₗᵢ E3 ℂ (comp i a) : E3 → ℂ) ν‖ ^ 2) +
          (1 + t⁻¹) *
            (halfWeight 1 ν ^ 2 * ‖(Lp.fourierTransformₗᵢ E3 ℂ (comp i b) : E3 → ℂ) ν‖ ^ 2)) :=
        ((ha i).const_mul _).add ((hb i).const_mul _)
      have hpt : ∀ᵐ ν ∂volume,
          halfWeight 1 ν ^ 2 * ‖((Lp.fourierTransformₗᵢ E3 ℂ (comp i a) +
              Lp.fourierTransformₗᵢ E3 ℂ (comp i b) : Lp ℂ 2 volume) : E3 → ℂ) ν‖ ^ 2 ≤
            (1 + t) *
              (halfWeight 1 ν ^ 2 * ‖(Lp.fourierTransformₗᵢ E3 ℂ (comp i a) : E3 → ℂ) ν‖ ^ 2) +
            (1 + t⁻¹) *
              (halfWeight 1 ν ^ 2 * ‖(Lp.fourierTransformₗᵢ E3 ℂ (comp i b) : E3 → ℂ) ν‖ ^ 2) := by
        filter_upwards [Lp.coeFn_add (Lp.fourierTransformₗᵢ E3 ℂ (comp i a))
          (Lp.fourierTransformₗᵢ E3 ℂ (comp i b))] with ν hν
        rw [hν, Pi.add_apply]
        let α := ‖(Lp.fourierTransformₗᵢ E3 ℂ (comp i a) : E3 → ℂ) ν‖
        let β := ‖(Lp.fourierTransformₗᵢ E3 ℂ (comp i b) : E3 → ℂ) ν‖
        have hsq := pow_le_pow_left₀ (norm_nonneg _)
          (norm_add_le ((Lp.fourierTransformₗᵢ E3 ℂ (comp i a) : E3 → ℂ) ν)
            ((Lp.fourierTransformₗᵢ E3 ℂ (comp i b) : E3 → ℂ) ν)) 2
        have hsq2 : (α + β) ^ 2 ≤ (1 + t) * α ^ 2 + (1 + t⁻¹) * β ^ 2 := by
          have h0 : 0 ≤ t⁻¹ * (t * α - β) ^ 2 := by positivity
          have heq : t⁻¹ * (t * α - β) ^ 2 = t * α ^ 2 - 2 * α * β + t⁻¹ * β ^ 2 := by
            field_simp; ring
          linarith
        have hmul := mul_le_mul_of_nonneg_left (hsq.trans hsq2) (sq_nonneg (halfWeight 1 ν))
        linarith
      calc wSq (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ (comp i a) +
              Lp.fourierTransformₗᵢ E3 ℂ (comp i b))
          ≤ ∫ ν : E3, (1 + t) * (halfWeight 1 ν ^ 2 *
                ‖(Lp.fourierTransformₗᵢ E3 ℂ (comp i a) : E3 → ℂ) ν‖ ^ 2) +
              (1 + t⁻¹) * (halfWeight 1 ν ^ 2 *
                ‖(Lp.fourierTransformₗᵢ E3 ℂ (comp i b) : E3 → ℂ) ν‖ ^ 2) :=
            integral_mono_ae hW hrhs hpt
        _ = _ := by
            rw [integral_add ((ha i).const_mul _) ((hb i).const_mul _),
              integral_const_mul, integral_const_mul]; rfl
    calc ∑ i : Fin 6, wSq (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ (comp i (a + b)))
        ≤ ∑ i : Fin 6, ((1 + t) * wSq (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ (comp i a)) +
            (1 + t⁻¹) * wSq (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ (comp i b))) :=
          Finset.sum_le_sum fun i _ => hi i
      _ = (1 + t) * ∑ i : Fin 6, wSq (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ (comp i a)) +
          (1 + t⁻¹) * ∑ i : Fin 6, wSq (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ (comp i b)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (1 + t) * boxH1 a ^ 2 + (1 + t⁻¹) * boxH1 b ^ 2 := by rw [hbox_a, hbox_b]
  have hsq_le : ∑ i : Fin 6, wSq (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ (comp i (a + b))) ≤
      (boxH1 a + boxH1 b) ^ 2 :=
    sq_le_sq_add_of_young hna hnb hsq_add
  calc boxH1 (a + b)
      = Real.sqrt (∑ i : Fin 6,
          wSq (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ (comp i (a + b)))) := rfl
    _ ≤ Real.sqrt ((boxH1 a + boxH1 b) ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = boxH1 a + boxH1 b := Real.sqrt_sq (add_nonneg hna hnb)

theorem boxH1_sub_le {a b : L2S} (ha : WIntS6 a) (hb : WIntS6 b) :
    boxH1 (a - b) ≤ boxH1 a + boxH1 b := by
  rw [sub_eq_add_neg, ← boxH1_neg b]
  exact boxH1_add_le ha hb.neg

end MathlibExt.Analysis.Scattering.ScatCutOpL23D
