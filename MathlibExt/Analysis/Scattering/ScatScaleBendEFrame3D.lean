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
   `scaleCutSymCLM F q (α₀ + s_α) s_t ε ν - cutSymCLM F α₀ ε ν =`
   `∫ ζ : E4, (e^{2π i ⟨s, ζ⟩} - 1) • G ζ ν`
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

open Real Set MeasureTheory Filter Topology SchwartzMap LineDeriv
open scoped ComplexInnerProductSpace FourierTransform ComplexConjugate ContDiff

namespace MathlibExt.Analysis.Scattering.ScatScaleBendEFrame3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)
open MathlibExt.Analysis.Scattering.ScatCutKernelFourier3D (psiCut psiCut_eq_one psiCut_eq_zero
  psiCut_nonneg psiCut_le_one contDiff_psiCut chiScaleRadius chiScale cutNormalKernel
  scatCutMatSym abs_cutNormalKernel_le)
open MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D (S6 L2S fourierS6 zetaSq sq_le_zetaSq
  norm_sq_eq_integral)
open MathlibExt.Analysis.Scattering.PolarBoxFamily3D (comp boxH1)
open MathlibExt.Analysis.Scattering.DivL2Extension3D (cutL)
open MathlibExt.Analysis.Scattering.ScatCutOpL23D (cutSymCLM cutNormalOpL2 WIntS6
  comp_fourierS6_ae)
open MathlibExt.Analysis.Scattering.ScatScaleBendDeriv3D (E4 gamma0 gamma1 sigma
  scaleDiag scaleCutKernel scaleCutSymCLM scaleCutSymCLM_zero_t scale_ratios_bounds
  fourier_scaleCutKernel norm_iteratedFDeriv_scaleCutSymCLM_le)
export MathlibExt.Analysis.Scattering.ScatScaleBendDeriv3D (E4)
open MathlibExt.Analysis.Scattering.ScatBendEFrame3D (mulOpC mulOpC_ae norm_mulOpC_le
  weak_deriv_mul_le)
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D (wSq WInt halfWeight norm_sq_L2)
open MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D (wSq_le_of_weak ej)
open MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D (SchurKernel)
open MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D (decayProf decayProf_nonneg
  integrable_decayProf_iff)

local notation "L2" => Lp ℂ 2 (volume : Measure E3)
local notation "𝓕₂" => Lp.fourierTransformₗᵢ E3 ℂ

private local instance instCompleteSpaceS6CLM : CompleteSpace (S6 →L[ℂ] S6) :=
  ContinuousLinearMap.instCompleteSpace

private lemma norm_exp_ofReal_mul_I_sub_one_le (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ≤ |x| := by
  rw [mul_comm]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq (Real.norm_eq_abs x))

private lemma fourierS6_toLp (ψ : 𝓢(E3, S6)) :
    (fourierS6 (ψ.toLp 2 volume) : E3 → S6) =ᵐ[volume] fun ν => 𝓕 (ψ : E3 → S6) ν := by
  have h1 : fourierS6 (ψ.toLp 2 volume) = (𝓕 ψ).toLp 2 volume := SchwartzMap.toLp_fourier_eq ψ
  rw [h1]
  filter_upwards [(𝓕 ψ).coeFn_toLp (p := 2) (μ := volume)] with ν hν
  rw [hν, ← congrFun (SchwartzMap.fourier_coe ψ) ν]

private lemma continuous_exp_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ℝ) (y : E) :
    Continuous (fun x : E => Complex.exp ((c * inner ℝ x y : ℝ) * Complex.I)) := by
  fun_prop

private lemma continuous_exp_inner_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : ℝ) (x : E) :
    Continuous (fun y : E => Complex.exp ((c * inner ℝ x y : ℝ) * Complex.I)) := by
  fun_prop

private lemma continuous_exp_inner_prod {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : ℝ) (z : E) :
    Continuous (fun p : E × E => Complex.exp ((c * inner ℝ (z + p.2) p.1 : ℝ) * Complex.I)) := by
  fun_prop

private lemma div_mul_sqrt_le {C a b : ℝ} (hC : 0 ≤ C) (ha : 0 < a) :
    C / (a * √(1 + b ^ 2)) ≤ C / a :=
  div_le_div_of_nonneg_left hC ha (le_mul_of_one_le_right ha.le
    (Real.one_le_sqrt.2 (by linarith [sq_nonneg b])))

private lemma abs_apply_le_norm_E4 (s : E4) (m : Fin 4) : |s m| ≤ ‖s‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le s m

private lemma aestronglyMeasurable_clm_apply {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {L : α → (S6 →L[ℂ] S6)} {f : α → S6}
    (hL : AEStronglyMeasurable L μ) (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun x => L x (f x)) μ :=
  (ContinuousLinearMap.id ℂ (S6 →L[ℂ] S6)).aestronglyMeasurable_comp₂ hL hf

private lemma integrable_exp_smul {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {μ : Measure E} {f : E → F} (hf : Integrable f μ) (c : ℝ) (z : E) :
    Integrable (fun x : E => Complex.exp ((c * inner ℝ z x : ℝ) * Complex.I) • f x) μ :=
  hf.norm.mono' ((continuous_exp_inner_right c z).aestronglyMeasurable.smul
    hf.aestronglyMeasurable) (Filter.Eventually.of_forall fun x => by
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])

private lemma integrable_exp_smul_left {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {μ : Measure E} {f : E → F} (hf : Integrable f μ) (c : ℝ) (z : E) :
    Integrable (fun x : E => Complex.exp ((c * inner ℝ x z : ℝ) * Complex.I) • f x) μ :=
  hf.norm.mono' ((continuous_exp_inner c z).aestronglyMeasurable.smul
    hf.aestronglyMeasurable) (Filter.Eventually.of_forall fun x => by
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])

private lemma comp_ae (i : Fin 6) (v : L2S) :
    (comp i v : E3 → ℂ) =ᵐ[volume] fun x => (v : E3 → S6) x i :=
  (EuclideanSpace.proj (𝕜 := ℂ) i).coeFn_compLpL v

private def compCLM (i : Fin 6) : L2S →L[ℂ] L2 := comp i

private def embedComp (i : Fin 6) : L2 →L[ℂ] L2S :=
  (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ)
    (EuclideanSpace.single i (1 : ℂ))).compLpL 2 volume

private lemma coeFn_finset_sum_L2 {ι : Type*} (s : Finset ι) (f : ι → L2) :
    ((∑ j ∈ s, f j : L2) : E3 → ℂ) =ᵐ[volume] fun ν => ∑ j ∈ s, (f j : E3 → ℂ) ν := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure E3)] with ν hν
    simpa only [Finset.sum_empty, Pi.zero_apply] using hν
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ j ∈ s, f j), ih] with ν hadd hih
    rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]

private lemma comp_embedComp_sum (T : Fin 6 → Fin 6 → (L2 →L[ℂ] L2)) (i : Fin 6) (w : L2S) :
    comp i ((∑ a : Fin 6, ∑ b : Fin 6, (embedComp a).comp ((T a b).comp (compCLM b))) w) =
      ∑ b : Fin 6, T i b (comp b w) := by
  simp only [sum_apply, ContinuousLinearMap.comp_apply, map_sum, compCLM]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun b _ => Lp.ext ?_
    filter_upwards [comp_ae i (embedComp i (T i b (comp b w))),
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ)
        (EuclideanSpace.single i (1 : ℂ))).coeFn_compLpL (T i b (comp b w))] with Z h1 h2
    unfold embedComp at h1 ⊢
    rw [h1, h2]
    simp
  · intro a _ hai
    refine Finset.sum_eq_zero fun b _ => Lp.ext ?_
    filter_upwards [comp_ae i (embedComp a (T a b (comp b w))),
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ)
        (EuclideanSpace.single a (1 : ℂ))).coeFn_compLpL (T a b (comp b w)),
      Lp.coeFn_zero ℂ 2 (volume : Measure E3)] with Z h1 h2 h0
    unfold embedComp at h1 ⊢
    rw [h1, h2, h0]
    simp [Ne.symm hai]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma fourier_comp_symm (i : Fin 6) (u : L2S) :
    𝓕₂ (comp i (fourierS6.symm u)) = comp i u := by
  refine Lp.ext ?_
  filter_upwards [comp_fourierS6_ae (fourierS6.symm u) i, comp_ae i u] with ν h1 h2
  rw [h1, h2, LinearIsometryEquiv.apply_symm_apply]

private lemma comp_symm_eq (i : Fin 6) (u : L2S) :
    comp i (fourierS6.symm u) = (𝓕₂).symm (comp i u) := by
  apply (𝓕₂).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact fourier_comp_symm i u

private lemma cutL_ae (φ : E3 → ℝ) (hφ : ContDiff ℝ 1 φ) {M : ℝ} (hM : ∀ x, |φ x| ≤ M)
    (w : L2S) :
    (cutL φ hφ hM w : E3 → S6) =ᵐ[volume] fun x => (φ x : ℂ) • (w : E3 → S6) x := by
  have hφm : Measurable (fun x : E3 => (φ x : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hφ.continuous.measurable
  have hM' : ∀ x : E3, ‖(φ x : ℂ)‖ ≤ M := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hM x
  have hm : ∀ i : Fin 6, (comp i).comp (cutL φ hφ hM) =
      (mulOpC hφm hM').comp (comp i) := by
    intro i
    refine DivL2Extension3D.eq_of_eq_on_smooth fun g hgc hgd => ?_
    set u := DivL2Extension3D.smoothC1c g hgc hgd
    simp only [ContinuousLinearMap.comp_apply, DivL2Extension3D.cutL_toL2]
    refine Lp.ext ?_
    filter_upwards [comp_ae i (DivL2Extension3D.toL2 (DivL2Extension3D.cutLin φ hφ u)),
      DivL2Extension3D.toL2_ae (DivL2Extension3D.cutLin φ hφ u),
      mulOpC_ae hφm hM' (comp i (DivL2Extension3D.toL2 u)),
      comp_ae i (DivL2Extension3D.toL2 u), DivL2Extension3D.toL2_ae u] with x h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5]
    simp [DivL2Extension3D.cutLin, DivL2Extension3D.vec, u, DivL2Extension3D.smoothC1c]
  have hcomp_all : ∀ i : Fin 6, ∀ᵐ x : E3,
      ((cutL φ hφ hM w : E3 → S6) x) i = (φ x : ℂ) * ((w : E3 → S6) x) i := fun i => by
    have heq := ContinuousLinearMap.ext_iff.1 (hm i) w
    filter_upwards [comp_ae i (cutL φ hφ hM w),
      mulOpC_ae hφm hM' (comp i w), comp_ae i w] with x h1 h2 h3
    rw [← h1]
    have h4 : (comp i (cutL φ hφ hM w) : E3 → ℂ) x =
        (mulOpC hφm hM' (comp i w) : E3 → ℂ) x :=
      congrArg (fun f : L2 => (f : E3 → ℂ) x) heq
    rw [h4, h2, h3]
  filter_upwards [ae_all_iff.2 hcomp_all] with x hx
  ext i; exact hx i

private lemma fourier_symm_toLp_ae_eq {g : E3 → ℂ} (hg1 : Integrable g) (hg2 : MemLp g 2) :
    (((𝓕₂).symm (hg2.toLp g) : L2) : E3 → ℂ) =ᵐ[volume]
      fun Z => ∫ ν : E3, Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) * g ν := by
  have hg_neg1 : Integrable (fun ν => g (-ν)) := hg1.comp_neg
  have hg_neg2 : MemLp (fun ν => g (-ν)) 2 :=
    hg2.comp_measurePreserving (Measure.measurePreserving_neg volume)
  have hF := FourierPlancherelL1L2.fourier_toLp_ae_eq hg_neg1 hg_neg2
  have hinv : (𝓕₂).symm (hg2.toLp g) = 𝓕₂ (hg_neg2.toLp (fun ν => g (-ν))) := by
    apply (𝓕₂).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    refine Lp.ext ?_
    have hsw : ∀ ψ : 𝓢(E3, ℂ),
        ∫ x, ψ x • (𝓕₂ (𝓕₂ (hg_neg2.toLp (fun ν => g (-ν)))) : E3 → ℂ) x =
          ∫ x, ψ x • (hg2.toLp g : E3 → ℂ) x := by
      intro ψ
      have hF2 : ∀ u : L2, 𝓕₂ u = 𝓕 u := fun _ => rfl
      simp_rw [hF2]
      rw [← Lp.toTemperedDistribution_apply, ← Lp.toTemperedDistribution_apply]
      rw [← Lp.fourier_toTemperedDistribution_eq, ← Lp.fourier_toTemperedDistribution_eq,
        TemperedDistribution.fourier_apply, TemperedDistribution.fourier_apply,
        Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
      have hff : ∀ x, (𝓕 (𝓕 ψ)) x = ψ (-x) := fun x => by
        have hψf : Integrable (𝓕 (ψ : E3 → ℂ)) := by
          rw [← SchwartzMap.fourier_coe ψ]; exact (𝓕 ψ).integrable
        have hstep : (𝓕 (𝓕 ψ)) x = 𝓕⁻ (𝓕 (ψ : E3 → ℂ)) (-x) := by
          rw [congrFun (SchwartzMap.fourier_coe (𝓕 ψ)) x, SchwartzMap.fourier_coe ψ,
            Real.fourier_eq', Real.fourierInv_eq']
          refine integral_congr_ae (Filter.Eventually.of_forall fun ν => ?_)
          dsimp only
          rw [show (2 * π * inner ℝ ν (-x) : ℝ) = -2 * π * inner ℝ ν x by
            rw [inner_neg_right]; ring]
        rw [hstep]
        exact ψ.integrable.fourierInv_fourier_eq hψf ψ.continuous.continuousAt
      have h1 : ∫ x, (𝓕 (𝓕 ψ)) x • (hg_neg2.toLp (fun ν => g (-ν)) : E3 → ℂ) x =
          ∫ x, ψ (-x) • g (-x) := by
        refine integral_congr_ae ?_
        filter_upwards [hg_neg2.coeFn_toLp] with x hx
        rw [hx, hff]
      rw [h1, integral_neg_eq_self (fun x => ψ x • g x)]
      refine integral_congr_ae ?_
      filter_upwards [hg2.coeFn_toLp] with x hx
      rw [hx]
    have hloc : LocallyIntegrable
        (fun x => (𝓕₂ (𝓕₂ (hg_neg2.toLp (fun ν => g (-ν)))) : E3 → ℂ) x -
          (hg2.toLp g : E3 → ℂ) x) volume :=
      ((Lp.memLp _).locallyIntegrable (by norm_num)).sub
        ((Lp.memLp _).locallyIntegrable (by norm_num))
    have hz := ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun ϕ hϕ hϕs => by
      have hgc : HasCompactSupport (fun x => (ϕ x : ℂ)) := hϕs.comp_left Complex.ofReal_zero
      have hgd : ContDiff ℝ ∞ (fun x => (ϕ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hϕ
      set ψ : 𝓢(E3, ℂ) := hgc.toSchwartzMap hgd
      have h1 := hsw ψ
      have hi1 : Integrable
          (fun x => ϕ x • (𝓕₂ (𝓕₂ (hg_neg2.toLp (fun ν => g (-ν)))) : E3 → ℂ) x) :=
        ((Lp.memLp _).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
          hϕ.continuous hϕs
      have hi2 : Integrable (fun x => ϕ x • (hg2.toLp g : E3 → ℂ) x) :=
        ((Lp.memLp _).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
          hϕ.continuous hϕs
      simp_rw [smul_sub]
      rw [integral_sub hi1 hi2]
      exact sub_eq_zero.2 (by simpa [ψ, Complex.real_smul] using h1)
    filter_upwards [hz] with x hx
    exact (sub_eq_zero.1 hx).symm
  rw [hinv]
  change ((𝓕 (hg_neg2.toLp fun ν => g (-ν)) : L2) : E3 → ℂ) =ᵐ[volume] _
  filter_upwards [hF] with Z hZ
  rw [hZ, Real.fourier_eq']
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ν => ?_)
  simp only [neg_neg, smul_eq_mul, inner_neg_left, real_inner_comm ν Z]
  congr 2; push_cast; ring

private lemma fourierS6_symm_eq_integral_ae (u : L2S) (hu1 : Integrable (u : E3 → S6)) :
    (fourierS6.symm u : E3 → S6) =ᵐ[volume]
      fun Z => ∫ ν : E3, Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) •
        (u : E3 → S6) ν := by
  have hcomp_all : ∀ i : Fin 6, ∀ᵐ Z : E3,
      ((fourierS6.symm u : E3 → S6) Z) i =
        (∫ ν : E3, Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) •
          (u : E3 → S6) ν) i := by
    intro i
    have hgi1 : Integrable (fun ν : E3 => (u : E3 → S6) ν i) :=
      (EuclideanSpace.proj (𝕜 := ℂ) i).integrable_comp hu1
    have hgi2 : MemLp (fun ν : E3 => (u : E3 → S6) ν i) 2 :=
      (Lp.memLp (comp i u)).ae_eq (comp_ae i u)
    have hce : comp i u = hgi2.toLp (fun ν : E3 => (u : E3 → S6) ν i) :=
      Lp.ext ((comp_ae i u).trans hgi2.coeFn_toLp.symm)
    have hsym := fourier_symm_toLp_ae_eq hgi1 hgi2
    rw [← hce, ← comp_symm_eq i u] at hsym
    filter_upwards [comp_ae i (fourierS6.symm u), hsym] with Z h1 h2
    rw [← h1, h2]
    have hproj := (EuclideanSpace.proj (𝕜 := ℂ) i).integral_comp_comm
      (integrable_exp_smul hu1 (2 * π) Z)
    simpa [smul_eq_mul] using hproj
  filter_upwards [ae_all_iff.2 hcomp_all] with Z hZ
  ext i; exact hZ i

private lemma cutNormalOpL2_schwartz_ae {F κ_min κ_max a₁ a₂ b ε : ℝ} (hF : 1 ≤ F)
    (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hε : 0 < ε)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    (ψ : 𝓢(E3, S6)) (i : Fin 6) :
    (fun Z => ((cutNormalOpL2 hF hκmin hκle hε hbend (ψ.toLp 2 volume) : E3 → S6) Z) i) =ᵐ[volume]
      fun Z => ∫ ν : E3, Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) *
        (cutSymCLM F a₁ a₂ b ε ν (𝓕 (ψ : E3 → S6) ν)) i := by
  set u := fourierS6 (cutNormalOpL2 hF hκmin hκle hε hbend (ψ.toLp 2 volume))
  have hu_ae : (u : E3 → S6) =ᵐ[volume]
      fun ν => cutSymCLM F a₁ a₂ b ε ν (𝓕 (ψ : E3 → S6) ν) := by
    filter_upwards [ScatCutOpL23D.fourierS6_cutNormalOpL2 hF hκmin hκle hε hbend (ψ.toLp 2 volume),
      fourierS6_toLp ψ] with ν h1 h2
    rw [h1, h2]
  obtain ⟨C, hC, hbd⟩ := ScatCutSymbolCoercive3D.cutNormalOpSym_upper_bound hF hκmin hκle hε
  have hψ_f_int : Integrable (𝓕 (ψ : E3 → S6)) := by
    rw [← SchwartzMap.fourier_coe ψ]; exact (𝓕 ψ).integrable
  have hcont_sym := ScatCutOpL23D.continuous_cutSymCLM hF hκmin hε hbend
  have hu1 : Integrable (u : E3 → S6) := by
    refine ((hψ_f_int.norm.const_mul (C / F)).mono'
      (aestronglyMeasurable_clm_apply hcont_sym.aestronglyMeasurable
        hψ_f_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ν => ?_)).congr hu_ae.symm
    have hnorm_op : ‖cutSymCLM F a₁ a₂ b ε ν‖ ≤ C / F := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      have h1 := hbd a₁ a₂ b (2 * π * ν 0) (2 * π * ν 1) (2 * π * ν 2) hbend (fun k => v k)
      have hden : F ≤ √(zetaSq F ν) :=
        calc F = √(F ^ 2) := (Real.sqrt_sq (by linarith)).symm
          _ ≤ √(zetaSq F ν) := Real.sqrt_le_sqrt (sq_le_zetaSq F ν)
      have hdiv : C / √(zetaSq F ν) ≤ C / F :=
        div_le_div_of_nonneg_left hC.le (by positivity) hden
      have hns : ∀ w : S6, ‖w‖ ^ 2 = ScatteringTensorSymbol3D.normSq6 (fun k => w k) := fun w => by
        rw [EuclideanSpace.norm_sq_eq]; unfold ScatteringTensorSymbol3D.normSq6
        simp [Fin.sum_univ_six]
      have hsq : ‖cutSymCLM F a₁ a₂ b ε ν v‖ ^ 2 ≤ (C / F * ‖v‖) ^ 2 := by
        rw [hns, mul_pow, hns]
        calc ScatteringTensorSymbol3D.normSq6 (fun k => (cutSymCLM F a₁ a₂ b ε ν v) k)
            ≤ (C / √(zetaSq F ν)) ^ 2 * ScatteringTensorSymbol3D.normSq6 (fun k => v k) := by
              simpa [cutSymCLM, zetaSq] using h1
          _ ≤ (C / F) ^ 2 * ScatteringTensorSymbol3D.normSq6 (fun k => v k) :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (div_nonneg hC.le (Real.sqrt_nonneg _)) hdiv 2)
                (by unfold ScatteringTensorSymbol3D.normSq6; positivity)
      nlinarith [norm_nonneg (cutSymCLM F a₁ a₂ b ε ν v),
        show (0 : ℝ) ≤ C / F * ‖v‖ by positivity]
    exact (cutSymCLM F a₁ a₂ b ε ν).le_opNorm _ |>.trans
      (mul_le_mul_of_nonneg_right hnorm_op (norm_nonneg _))
  have hinv := fourierS6_symm_eq_integral_ae u hu1
  have hback : fourierS6.symm u = cutNormalOpL2 hF hκmin hκle hε hbend (ψ.toLp 2 volume) :=
    LinearIsometryEquiv.symm_apply_apply _ _
  rw [hback] at hinv
  filter_upwards [hinv] with Z hZ
  rw [hZ]
  have hproj := (EuclideanSpace.proj (𝕜 := ℂ) i).integral_comp_comm
    (integrable_exp_smul hu1 (2 * π) Z)
  change (EuclideanSpace.proj (𝕜 := ℂ) i) (∫ ν : E3, _) = _
  rw [← hproj]
  refine integral_congr_ae ?_
  filter_upwards [hu_ae] with ν hν
  simp [hν, smul_eq_mul]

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
  · dsimp only [Fin.zero_eta, Fin.isValue] at hm
    rw [psiCut_eq_zero (μ := s 0) (by positivity) (by linarith)]; ring
  · dsimp only [Fin.mk_one, Fin.isValue] at hm
    rw [psiCut_eq_zero (μ := s 1) (by positivity) (by linarith)]; ring
  · dsimp only [Fin.reduceFinMk, Fin.isValue] at hm
    rw [psiCut_eq_zero (μ := s 2) (by positivity) (by linarith)]; ring
  · dsimp only [Fin.reduceFinMk, Fin.isValue] at hm
    rw [psiCut_eq_zero (μ := s 3) (by positivity) (by linarith)]; ring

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
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_smul]
  have h1d : ∀ s : E4,
      ∫ t : ℝ, (Complex.exp ((-2 * π * inner ℝ (s + t • ej4 m) ζ : ℝ) * Complex.I) •
          fderiv ℝ g (s + t • ej4 m) (ej4 m) -
        (((2 * π * ζ m : ℝ) : ℂ) * Complex.I) •
          (Complex.exp ((-2 * π * inner ℝ (s + t • ej4 m) ζ : ℝ) * Complex.I) •
            g (s + t • ej4 m))) = 0 := by
    intro s
    set φ : ℝ → E := fun t =>
      Complex.exp ((-2 * π * inner ℝ (s + t • ej4 m) ζ : ℝ) * Complex.I) • g (s + t • ej4 m)
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
        (Complex.exp ((-2 * π * inner ℝ (s + t • ej4 m) ζ : ℝ) * Complex.I) •
          fderiv ℝ g (s + t • ej4 m) (ej4 m) -
        (((2 * π * ζ m : ℝ) : ℂ) * Complex.I) •
          (Complex.exp ((-2 * π * inner ℝ (s + t • ej4 m) ζ : ℝ) * Complex.I) •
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
            Complex.exp ((-2 * π * inner ℝ (s + r • ej4 m) ζ : ℝ) * Complex.I))
          ((-(((2 * π * ζ m : ℝ) : ℂ) * Complex.I)) *
            Complex.exp ((-2 * π * inner ℝ (s + t • ej4 m) ζ : ℝ) * Complex.I)) t := by
        simp_rw [hinn]
        have hlin : HasDerivAt (fun r : ℝ => -2 * π * (inner ℝ s ζ + r * ζ m))
            (-(2 * π * ζ m)) t :=
          ((((hasDerivAt_id t).mul_const (ζ m)).const_add (inner ℝ s ζ)).const_mul
            (-2 * π)).congr_deriv (by ring)
        simpa [mul_comm] using (hlin.ofReal_comp.mul_const Complex.I).cexp
      refine (hexp.smul hgt).congr_deriv ?_
      rw [neg_mul (↑(2 * π * ζ m) * Complex.I), neg_smul, mul_smul]; abel
    have hφ_supp : HasCompactSupport φ := by
      obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : E4)
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := -(R + ‖s‖)) (b := R + ‖s‖)) fun t ht => ?_
      have hgne : g (s + t • ej4 m) ≠ 0 := fun h0 => ht (by simp [φ, h0])
      have hmem : ‖s + t • ej4 m‖ ≤ R := by
        simpa [Metric.mem_closedBall] using hR (subset_tsupport g hgne)
      have ht_le : |t| ≤ R + ‖s‖ := by
        have h1 : ‖t • ej4 m‖ ≤ ‖s + t • ej4 m‖ + ‖s‖ := by
          have := norm_add_le (s + t • ej4 m) (-s)
          simpa [norm_neg] using this
        rw [norm_smul, Real.norm_eq_abs, norm_ej4, mul_one] at h1
        linarith
      exact abs_le.1 ht_le
    have hline_cont : Continuous (fun t : ℝ => s + t • ej4 m) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hexp_line : Continuous (fun t : ℝ =>
        Complex.exp ((-2 * π * inner ℝ (s + t • ej4 m) ζ : ℝ) * Complex.I)) :=
      (continuous_exp_inner (-2 * π) ζ).comp hline_cont
    have hφ_cont : Continuous fun t =>
        Complex.exp ((-2 * π * inner ℝ (s + t • ej4 m) ζ : ℝ) * Complex.I) •
          fderiv ℝ g (s + t • ej4 m) (ej4 m) -
        (((2 * π * ζ m : ℝ) : ℂ) * Complex.I) •
          (Complex.exp ((-2 * π * inner ℝ (s + t • ej4 m) ζ : ℝ) * Complex.I) •
            g (s + t • ej4 m)) :=
      (hexp_line.smul (hdg_cont.comp hline_cont)).sub
        (continuous_const.smul (hexp_line.smul (hg.continuous.comp hline_cont)))
    have hφ'_supp : HasCompactSupport (fun t : ℝ =>
        Complex.exp ((-2 * π * inner ℝ (s + t • ej4 m) ζ : ℝ) * Complex.I) •
          fderiv ℝ g (s + t • ej4 m) (ej4 m) -
        (((2 * π * ζ m : ℝ) : ℂ) * Complex.I) •
          (Complex.exp ((-2 * π * inner ℝ (s + t • ej4 m) ζ : ℝ) * Complex.I) •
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
        · exact (show ‖s + t • ej4 m‖ ≤ R1 by
            simpa [Metric.mem_closedBall] using hR1 (subset_tsupport g h1)).trans (le_max_left _ _)
        · exact (show ‖s + t • ej4 m‖ ≤ R2 by
            simpa [Metric.mem_closedBall] using
              hR2 (subset_tsupport (fun u : E4 => fderiv ℝ g u (ej4 m)) h2)).trans
              (le_max_right _ _)
      have ht_le : |t| ≤ R + ‖s‖ := by
        have h1 : ‖t • ej4 m‖ ≤ ‖s + t • ej4 m‖ + ‖s‖ := by
          have := norm_add_le (s + t • ej4 m) (-s)
          simpa [norm_neg] using this
        rw [norm_smul, Real.norm_eq_abs, norm_ej4, mul_one] at h1
        linarith
      exact abs_le.1 ht_le
    have hφ_bot : Tendsto φ atBot (𝓝 0) := by
      obtain ⟨R, hR⟩ := hφ_supp.isBounded.subset_closedBall (0 : ℝ)
      exact tendsto_const_nhds.congr' ((eventually_lt_atBot (-R)).mono fun t ht => by
        symm; by_contra hne
        have : |t| ≤ R := by
          simpa [Metric.mem_closedBall, Real.dist_eq] using hR (subset_tsupport φ hne)
        linarith [(abs_le.1 this).1])
    have hφ_top : Tendsto φ atTop (𝓝 0) := by
      obtain ⟨R, hR⟩ := hφ_supp.isBounded.subset_closedBall (0 : ℝ)
      exact tendsto_const_nhds.congr' ((eventually_gt_atTop R).mono fun t ht => by
        symm; by_contra hne
        have : |t| ≤ R := by
          simpa [Metric.mem_closedBall, Real.dist_eq] using hR (subset_tsupport φ hne)
        linarith [(abs_le.1 this).2])
    simpa using integral_of_hasDerivAt_of_tendsto hφ_deriv
      (hφ_cont.integrable_of_hasCompactSupport hφ'_supp) hφ_bot hφ_top
  let eE : E4 ≃ᵐ ℝ × (Fin 3 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) m)
  have hmp : MeasurePreserving eE volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)).trans
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) m)
  have hmp_s : MeasurePreserving eE.symm volume volume := hmp.symm eE
  let F : E4 → E := fun s =>
    Complex.exp ((-2 * π * inner ℝ s ζ : ℝ) * Complex.I) • fderiv ℝ g s (ej4 m) -
    (((2 * π * ζ m : ℝ) : ℂ) * Complex.I) •
      (Complex.exp ((-2 * π * inner ℝ s ζ : ℝ) * Complex.I) • g s)
  have h1 : Integrable (fun s =>
      Complex.exp ((-2 * π * inner ℝ s ζ : ℝ) * Complex.I) • fderiv ℝ g s (ej4 m)) :=
    integrable_exp_smul_left hdg_int (-2 * π) ζ
  have h2 : Integrable (fun s =>
      (((2 * π * ζ m : ℝ) : ℂ) * Complex.I) •
        (Complex.exp ((-2 * π * inner ℝ s ζ : ℝ) * Complex.I) • g s)) :=
    (integrable_exp_smul_left hg_int (-2 * π) ζ).smul _
  have hF_int : Integrable F := h1.sub h2
  have hdiff0 : ∫ s : E4, F s = 0 := by
    have hF_prod : Integrable (fun p : ℝ × (Fin 3 → ℝ) => F (eE.symm p))
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact hmp_s.integrable_comp_of_integrable hF_int
    rw [← hmp_s.integral_comp eE.symm.measurableEmbedding, Measure.volume_eq_prod,
      integral_prod_symm _ hF_prod]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
    let s0 : E4 := eE.symm (0, y)
    have hEq : ∀ t : ℝ, eE.symm (t, y) = s0 + t • ej4 m := fun t => by
      ext j
      by_cases hjm : j = m
      · subst hjm; simp [s0, eE, ej4]
      · rcases Fin.exists_succAbove_eq hjm with ⟨k, rfl⟩
        simp [s0, eE, ej4, hjm]
    simp_rw [hEq]; exact h1d s0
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
        (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm ⁻¹'
          (Set.pi Set.univ fun _ : Fin 4 => Icc (-(4 * r₀)) (4 * r₀)) := fun s hs m _ =>
      abs_le.1 ((PiLp.norm_apply_le s m).trans (by simpa [Metric.mem_closedBall] using hs))
    have hle := measure_mono (μ := (volume : Measure E4)) hsub
    have hbox : volume ((MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm ⁻¹'
          (Set.pi Set.univ fun _ : Fin 4 => Icc (-(4 * r₀)) (4 * r₀))) =
        ENNReal.ofReal ((8 * r₀) ^ 4) := by
      rw [(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)).measure_preimage
        (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet,
        MeasureTheory.volume_pi_pi]
      simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [show (4 * r₀ - -(4 * r₀)) = 8 * r₀ by ring,
        ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 8 * r₀)]
    rw [← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (8 * r₀) ^ 4)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle.trans_eq hbox)
  have h0_bound : ∀ (h : E4 → E), Continuous h →
      Function.support h ⊆ Metric.closedBall (0 : E4) (4 * r₀) → (∀ s, ‖h s‖ ≤ B) →
      ‖𝓕 h ζ‖ ≤ (8 * r₀) ^ 4 * B := by
    intro h hcont hs hle
    rw [Real.fourier_eq']
    calc ‖∫ s : E4, Complex.exp ((-2 * π * inner ℝ s ζ : ℝ) * Complex.I) • h s‖
        ≤ ∫ s : E4, ‖Complex.exp ((-2 * π * inner ℝ s ζ : ℝ) * Complex.I) • h s‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ s in Metric.closedBall (0 : E4) (4 * r₀), ‖h s‖ := by
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
          · refine setIntegral_congr_fun measurableSet_closedBall fun s _ => ?_
            rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
          · intro s hs'
            have h0 : h s = 0 := by by_contra hne; exact hs' (hs hne)
            simp [h0]
      _ ≤ ∫ _ in Metric.closedBall (0 : E4) (4 * r₀), B :=
          setIntegral_mono_on
            (hcont.norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
            (integrableOn_const (by simp [measure_closedBall_lt_top.ne]))
            measurableSet_closedBall fun s _ => hle s
      _ = (volume (Metric.closedBall (0 : E4) (4 * r₀))).toReal * B := by
          rw [setIntegral_const, smul_eq_mul, Measure.real]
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
    have hcd2 : ContDiff ℝ 4 d2 :=
      (hcd1.fderiv_right (m := 4) (by norm_num)).clm_apply contDiff_const
    have hcd3 : ContDiff ℝ 3 d3 :=
      (hcd2.fderiv_right (m := 3) (by norm_num)).clm_apply contDiff_const
    have hcd4 : ContDiff ℝ 2 d4 :=
      (hcd3.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
    have hcd5 : ContDiff ℝ 1 d5 :=
      (hcd4.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hcs_step : ∀ {h : E4 → E}, Function.support h ⊆ Metric.closedBall (0 : E4) (4 * r₀) →
        Function.support (fun s => fderiv ℝ h s (ej4 m)) ⊆ Metric.closedBall (0 : E4) (4 * r₀) := by
      intro h hs s hne
      by_contra hnot
      have hev : h =ᶠ[𝓝 s] 0 := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot] with t ht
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
    have hstep : ∀ (k : ℕ), k < 6 → ∀ t : E4,
        fderiv ℝ (fun u => iteratedFDeriv ℝ k g u (fun _ => ej4 m)) t (ej4 m) =
          iteratedFDeriv ℝ (k + 1) g t (fun _ => ej4 m) := fun k hk t => by
      let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E4) E (fun _ => ej4 m)
      have hfd := (ev.hasFDerivAt.comp t
        (hg.differentiable_iteratedFDeriv (by exact_mod_cast hk) t).hasFDerivAt).fderiv
      have heval : fderiv ℝ (fun u => iteratedFDeriv ℝ k g u (fun _ => ej4 m)) t (ej4 m) =
          (fderiv ℝ (iteratedFDeriv ℝ k g) t (ej4 m)) (fun _ => ej4 m) := by
        change fderiv ℝ (ev ∘ iteratedFDeriv ℝ k g) t (ej4 m) = _
        rw [hfd]; rfl
      rw [heval, iteratedFDeriv_succ_apply_left (n := k)]
      rfl
    have hd1 : d1 = fun t => iteratedFDeriv ℝ 1 g t (fun _ => ej4 m) := funext fun t => by
      simp [d1, iteratedFDeriv_one_apply]
    have hd2 : d2 = fun t => iteratedFDeriv ℝ 2 g t (fun _ => ej4 m) := funext fun t => by
      simpa [d2, hd1] using hstep 1 (by omega) t
    have hd3 : d3 = fun t => iteratedFDeriv ℝ 3 g t (fun _ => ej4 m) := funext fun t => by
      simpa [d3, hd2] using hstep 2 (by omega) t
    have hd4 : d4 = fun t => iteratedFDeriv ℝ 4 g t (fun _ => ej4 m) := funext fun t => by
      simpa [d4, hd3] using hstep 3 (by omega) t
    have hd5 : d5 = fun t => iteratedFDeriv ℝ 5 g t (fun _ => ej4 m) := funext fun t => by
      simpa [d5, hd4] using hstep 4 (by omega) t
    have hd6_eq : d6 s = iteratedFDeriv ℝ 6 g s (fun _ => ej4 m) := by
      simpa [d6, hd5] using hstep 5 (by omega) s
    rw [hd6_eq]
    calc ‖iteratedFDeriv ℝ 6 g s (fun _ => ej4 m)‖
        ≤ ‖iteratedFDeriv ℝ 6 g s‖ * ∏ _ : Fin 6, ‖ej4 m‖ := ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ B * 1 := by simp only [norm_ej4, Finset.prod_const_one, mul_one]; exact hbd 6 le_rfl s
      _ = B := mul_one B
  rw [le_div_iff₀ (by positivity)]
  have hmax : ∃ m : Fin 4, ‖ζ‖ ≤ 2 * |ζ m| := by
    by_contra h; push Not at h
    have hnorm : ‖ζ‖ ^ 2 = |ζ 0| ^ 2 + |ζ 1| ^ 2 + |ζ 2| ^ 2 + |ζ 3| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs]
    have h0 := pow_lt_pow_left₀ (h 0) (by positivity) two_ne_zero
    have h1 := pow_lt_pow_left₀ (h 1) (by positivity) two_ne_zero
    have h2 := pow_lt_pow_left₀ (h 2) (by positivity) two_ne_zero
    have h3 := pow_lt_pow_left₀ (h 3) (by positivity) two_ne_zero
    nlinarith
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
      -- Convexity of `u ↦ u^6` gives `(1 + t)^6 ≤ 32 (1 + t^6)`.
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
    _ ≤ 32 * ((8 * r₀) ^ 4 * B + (8 * r₀) ^ 4 * B) :=
        mul_le_mul_of_nonneg_left (add_le_add hb0 (hb6 m)) (by norm_num)
    _ = 64 * (8 * r₀) ^ 4 * B := by ring

/-- `‖ζ‖ / (1 + ‖ζ‖) ^ 6` is integrable on `E4 = ℝ⁴` (`4 + 1 - 6 = -1`, polar `r⁴/(1+r)⁶ ~ r⁻²`). -/
lemma integrable_norm_div_one_add_pow6 :
    Integrable (fun ζ : E4 => ‖ζ‖ / (1 + ‖ζ‖) ^ 6) := by
  have h5 : Integrable (fun ζ : E4 => (1 + ‖ζ‖) ^ (-(5 : ℝ))) :=
    integrable_one_add_norm (E := E4) (r := 5) (by rw [finrank_euclideanSpace_fin]; norm_num)
  refine h5.mono'
    (continuous_norm.div ((continuous_const.add continuous_norm).pow 6)
      fun ζ => ne_of_gt (by positivity : (0 : ℝ) < (1 + ‖ζ‖) ^ 6)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ζ => ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity),
    show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : ‖ζ‖ ≤ 1 + ‖ζ‖ := by linarith
  calc ‖ζ‖ * (1 + ‖ζ‖) ^ 5 ≤ (1 + ‖ζ‖) * (1 + ‖ζ‖) ^ 5 := by gcongr
    _ = 1 * (1 + ‖ζ‖) ^ 6 := by ring

lemma integrable_inv_one_add_pow6 :
    Integrable (fun ζ : E4 => 1 / (1 + ‖ζ‖) ^ 6) := by
  refine (integrable_one_add_norm (E := E4) (r := 6)
    (by rw [finrank_euclideanSpace_fin]; norm_num)).congr (Filter.Eventually.of_forall fun ζ => ?_)
  dsimp only
  rw [Real.rpow_neg (by positivity), show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, inv_eq_one_div]

private lemma continuous_scaleCutSymCLM_nu {F κ_min κ_max q a₁ a₂ b t ε : ℝ}
    (hF : 1 ≤ F) (hκmin : 0 < κ_min) (hε : 0 < ε)
    (hbend : ∀ θ : ℝ, κ_min / 2 ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ 2 * κ_max) :
    Continuous (fun ν : E3 => scaleCutSymCLM F q a₁ a₂ b t ε ν) := by
  unfold scaleCutSymCLM
  have hlin : Continuous (fun ν : E3 =>
      (WithLp.toLp 2 ![ν 0 / gamma0 q t, ν 1 / gamma1 q t, ν 2 / gamma1 q t] : E3)) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun m => by
      fin_cases m
      · exact (EuclideanSpace.proj (0 : Fin 3)).continuous.div_const _
      · exact (EuclideanSpace.proj (1 : Fin 3)).continuous.div_const _
      · exact (EuclideanSpace.proj (2 : Fin 3)).continuous.div_const _)
  exact (ScatCutOpL23D.continuous_cutSymCLM hF (half_pos hκmin) hε hbend).comp hlin

private lemma scaleBend_G_joint_continuous {F κ_min κ_max ε q r₀ B : ℝ}
    (hF : 1 ≤ F) (hκmin : 0 < κ_min) (hε : 0 < ε) (hr₀ : 0 < r₀) (hB : 0 ≤ B)
    (p₀ : E4) (g : E3 → E4 → (S6 →L[ℂ] S6))
    (hg_def : ∀ ν s, g ν s =
      chi4 r₀ s • scaleCutSymCLM F q
        ((p₀ + s) 0) ((p₀ + s) 1) ((p₀ + s) 2) ((p₀ + s) 3) ε ν)
    (htube_box : ∀ s : E4, (∀ m : Fin 4, |s m| < 2 * r₀ + min (κ_min / 80) (1 / 48)) →
      (∀ θ : ℝ, κ_min / 2 < bendForm ((p₀ + s) 0) ((p₀ + s) 1) ((p₀ + s) 2)
          (Real.cos θ) (Real.sin θ) ∧
        bendForm ((p₀ + s) 0) ((p₀ + s) 1) ((p₀ + s) 2)
          (Real.cos θ) (Real.sin θ) < 2 * κ_max) ∧
      |(p₀ + s) 3| < 1 / 4)
    (hg_cont : ∀ ν : E3, Continuous (g ν))
    (hg_supp : ∀ ν : E3, Function.support (g ν) ⊆ Metric.closedBall (0 : E4) (4 * r₀))
    (hg_bd0 : ∀ (ν : E3) (s : E4), ‖g ν s‖ ≤ B / √(1 + ‖ν‖ ^ 2)) :
    Continuous (Function.uncurry fun ζ ν => 𝓕 (g ν) ζ) := by
  have heq : Function.uncurry (fun ζ ν => 𝓕 (g ν) ζ) = fun p : E4 × E3 =>
      ∫ s : E4, Complex.exp ((-2 * π * inner ℝ s p.1 : ℝ) * Complex.I) • g p.2 s := by
    funext ⟨ζ, ν⟩; exact Real.fourier_eq' (g ν) ζ
  rw [heq]
  refine MeasureTheory.continuous_of_dominated
    (bound := fun s : E4 => (Metric.closedBall (0 : E4) (4 * r₀)).indicator (fun _ => B) s)
    (fun p => ((continuous_exp_inner (-2 * π) p.1).smul (hg_cont p.2)).aestronglyMeasurable)
    (fun p => Filter.Eventually.of_forall fun s => by
      by_cases hs : s ∈ Metric.closedBall (0 : E4) (4 * r₀)
      · rw [Set.indicator_of_mem hs, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
        have hden : 1 ≤ √(1 + ‖p.2‖ ^ 2) :=
          Real.one_le_sqrt.2 (by linarith [sq_nonneg ‖p.2‖])
        exact (hg_bd0 p.2 s).trans (div_le_self hB hden)
      · rw [Set.indicator_of_notMem hs]
        have h0 : g p.2 s = 0 := by by_contra hne; exact hs (hg_supp p.2 hne)
        change ‖Complex.exp ((-2 * π * inner ℝ s p.1 : ℝ) * Complex.I) • g p.2 s‖ ≤ 0
        rw [h0, norm_smul, norm_zero, mul_zero])
    (integrable_indicator_iff measurableSet_closedBall |>.2
      (integrableOn_const (by simp [measure_closedBall_lt_top.ne])))
    (Filter.Eventually.of_forall fun s => by
      have hexp : Continuous (fun p : E4 × E3 =>
          Complex.exp ((-2 * π * inner ℝ s p.1 : ℝ) * Complex.I)) :=
        (continuous_exp_inner_right (-2 * π) s).comp continuous_fst
      refine hexp.smul ?_
      have hgs : (fun p : E4 × E3 => g p.2 s) = fun p =>
          chi4 r₀ s • scaleCutSymCLM F q
            ((p₀ + s) 0) ((p₀ + s) 1) ((p₀ + s) 2) ((p₀ + s) 3) ε p.2 :=
        funext fun p => hg_def p.2 s
      rw [hgs]
      by_cases hs : ∀ m : Fin 4, |s m| < 2 * r₀ + min (κ_min / 80) (1 / 48)
      · have ht := htube_box s hs
        have hcont_sym : Continuous (fun ν : E3 =>
            scaleCutSymCLM F q ((p₀ + s) 0) ((p₀ + s) 1) ((p₀ + s) 2) ((p₀ + s) 3) ε ν) :=
          continuous_scaleCutSymCLM_nu hF hκmin hε (fun θ => ⟨(ht.1 θ).1.le, (ht.1 θ).2.le⟩)
        exact (continuous_const (y := chi4 r₀ s)).smul (hcont_sym.comp continuous_snd)
      · push Not at hs
        obtain ⟨m, hm⟩ := hs
        have hchi0 : chi4 r₀ s = 0 := chi4_eq_zero_of_coord hr₀ (by
          have : 0 < min (κ_min / 80) (1 / 48) := lt_min (by positivity) (by norm_num); linarith)
        have hz : (fun p : E4 × E3 =>
            chi4 r₀ s • scaleCutSymCLM F q
              ((p₀ + s) 0) ((p₀ + s) 1) ((p₀ + s) 2) ((p₀ + s) 3) ε p.2) =
            fun _ => 0 := funext fun p => by
          rw [hchi0]
          exact zero_smul ℝ (scaleCutSymCLM F q
            ((p₀ + s) 0) ((p₀ + s) 1) ((p₀ + s) 2) ((p₀ + s) 3) ε p.2)
        rw [hz]; exact continuous_const)

private lemma scaleBend_chi4_deriv_bound {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ Mχ : ℝ, 0 < Mχ ∧ ∀ k ≤ 6, ∀ s : E4, ‖iteratedFDeriv ℝ k (chi4 r₀) s‖ ≤ Mχ := by
  have hcd := contDiff_chi4 hr₀
  have hbd_each : ∀ k : Fin 7, ∃ B : ℝ, ∀ s : E4, ‖iteratedFDeriv ℝ k.1 (chi4 r₀) s‖ ≤ B :=
    fun k => by
      obtain ⟨B, hB⟩ := isCompact_closedBall (0 : E4) (4 * r₀) |>.exists_bound_of_continuousOn
        ((hcd.continuous_iteratedFDeriv (by simp)).norm.continuousOn)
      refine ⟨max B 0, fun s => ?_⟩
      by_cases hs : ‖s‖ ≤ 4 * r₀
      · have h1 := hB s (by simpa using hs)
        rw [Real.norm_of_nonneg (norm_nonneg (iteratedFDeriv ℝ k.1 (chi4 r₀) s))] at h1
        exact h1.trans (le_max_left _ _)
      · push Not at hs
        have hev : chi4 r₀ =ᶠ[𝓝 s] 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hs] with t ht
          exact chi4_eq_zero_of_norm hr₀ ht.le
        rw [(hev.iteratedFDeriv ℝ k.1).eq_of_nhds]
        cases hk0 : k.1 with
        | zero => simp
        | succ n =>
            change ‖iteratedFDeriv ℝ (n + 1) (fun _ : E4 => (0 : ℝ)) s‖ ≤ _
            rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]; simp
  choose B hB using hbd_each
  refine ⟨(∑ k : Fin 7, max (B k) 0) + 1, by positivity, fun k hk s => ?_⟩
  have hk7 : k < 7 := by omega
  have h1 := hB (⟨k, hk7⟩ : Fin 7) s
  have h2 : max (B (⟨k, hk7⟩ : Fin 7)) 0 ≤ ∑ r : Fin 7, max (B r) 0 :=
    Finset.single_le_sum (fun r _ => le_max_right _ _) (Finset.mem_univ (⟨k, hk7⟩ : Fin 7))
  linarith [le_max_left (B (⟨k, hk7⟩ : Fin 7)) 0]

private lemma scaleBend_g_contDiff_bound {F κ_min κ_max ε q r₀ Mχ C₆ : ℝ}
    (hκmin : 0 < κ_min) (hr₀ : 0 < r₀) (hMχ : 0 < Mχ) (hC₆ : 0 < C₆)
    (hMχ_bd : ∀ k ≤ 6, ∀ s : E4, ‖iteratedFDeriv ℝ k (chi4 r₀) s‖ ≤ Mχ)
    (p₀ : E4)
    (htube_box : ∀ s : E4, (∀ m : Fin 4, |s m| < 2 * r₀ + min (κ_min / 80) (1 / 48)) →
      (∀ θ : ℝ, κ_min / 2 < bendForm ((p₀ + s) 0) ((p₀ + s) 1) ((p₀ + s) 2)
          (Real.cos θ) (Real.sin θ) ∧
        bendForm ((p₀ + s) 0) ((p₀ + s) 1) ((p₀ + s) 2)
          (Real.cos θ) (Real.sin θ) < 2 * κ_max) ∧
      |(p₀ + s) 3| < 1 / 4)
    (hD6 : ∀ (p : E4),
      (∀ θ : ℝ, κ_min / 2 < bendForm (p 0) (p 1) (p 2) (Real.cos θ) (Real.sin θ) ∧
        bendForm (p 0) (p 1) (p 2) (Real.cos θ) (Real.sin θ) < 2 * κ_max) →
      |p 3| < 1 / 4 → ∀ ν : E3,
        ContDiffAt ℝ 6 (fun x : E4 => scaleCutSymCLM F q (x 0) (x 1) (x 2) (x 3) ε ν) p ∧
        ∀ k ≤ 6,
          ‖iteratedFDeriv ℝ k
            (fun x : E4 => scaleCutSymCLM F q (x 0) (x 1) (x 2) (x 3) ε ν) p‖ ≤
          C₆ / √(1 + ‖ν‖ ^ 2))
    (ν : E3) :
    ContDiff ℝ 6 (fun s : E4 =>
      chi4 r₀ s • scaleCutSymCLM F q ((p₀ + s) 0) ((p₀ + s) 1) ((p₀ + s) 2) ((p₀ + s) 3) ε ν) ∧
    ∀ k ≤ 6, ∀ s : E4,
      ‖iteratedFDeriv ℝ k (fun s : E4 =>
        chi4 r₀ s • scaleCutSymCLM F q ((p₀ + s) 0) ((p₀ + s) 1) ((p₀ + s) 2) ((p₀ + s) 3) ε ν) s‖ ≤
        (64 * Mχ * C₆) / √(1 + ‖ν‖ ^ 2) := by
  let g : E4 → (S6 →L[ℂ] S6) := fun s =>
    chi4 r₀ s • scaleCutSymCLM F q ((p₀ + s) 0) ((p₀ + s) 1) ((p₀ + s) 2) ((p₀ + s) 3) ε ν
  let U : Set E4 := {x : E4 | ∀ m : Fin 4, |x m| < 2 * r₀ + min (κ_min / 80) (1 / 48)}
  have hU_open : IsOpen U := by
    have hU_eq : U = ⋂ m : Fin 4, {x : E4 | |x m| < 2 * r₀ + min (κ_min / 80) (1 / 48)} := by
      ext x; simp [U]
    rw [hU_eq]
    exact isOpen_iInter_of_finite fun m =>
      isOpen_lt (continuous_abs.comp (EuclideanSpace.proj m).continuous) continuous_const
  have hcd_tr_on : ContDiffOn ℝ 6
      (fun x : E4 =>
        scaleCutSymCLM F q ((p₀ + x) 0) ((p₀ + x) 1) ((p₀ + x) 2) ((p₀ + x) 3) ε ν) U :=
    fun x hx =>
      ((hD6 (p₀ + x) (htube_box x hx).1 (htube_box x hx).2 ν).1.comp x
        (contDiffAt_const.add contDiffAt_id)).contDiffWithinAt
  have hpt : ∀ s : E4, ContDiffAt ℝ 6 g s ∧
      ∀ k ≤ 6, ‖iteratedFDeriv ℝ k g s‖ ≤ (64 * Mχ * C₆) / √(1 + ‖ν‖ ^ 2) := by
    intro s
    by_cases hs : s ∈ U
    · have ht := htube_box s hs
      obtain ⟨hcd_sym, hbd_sym⟩ := hD6 (p₀ + s) ht.1 ht.2 ν
      have hcd_tr : ContDiffAt ℝ 6
          (fun x : E4 =>
            scaleCutSymCLM F q ((p₀ + x) 0) ((p₀ + x) 1) ((p₀ + x) 2) ((p₀ + x) 3) ε ν) s :=
        hcd_sym.comp s (contDiffAt_const.add contDiffAt_id)
      have hcd_g : ContDiffAt ℝ 6 g s :=
        ((contDiff_chi4 hr₀).contDiffAt.of_le (by simp)).smul hcd_tr
      refine ⟨hcd_g, fun k hk => ?_⟩
      have hsm := norm_iteratedFDerivWithin_smul_le
        ((contDiff_chi4 hr₀).contDiffOn.of_le (by simp))
        hcd_tr_on hU_open.uniqueDiffOn hs (by exact_mod_cast hk)
      rw [iteratedFDerivWithin_of_isOpen k hU_open hs] at hsm
      refine hsm.trans ?_
      calc ∑ r ∈ Finset.range (k + 1),
            (k.choose r : ℝ) * ‖iteratedFDerivWithin ℝ r (chi4 r₀) U s‖ *
              ‖iteratedFDerivWithin ℝ (k - r)
                (fun x : E4 =>
                  scaleCutSymCLM F q ((p₀ + x) 0) ((p₀ + x) 1) ((p₀ + x) 2) ((p₀ + x) 3) ε ν)
                U s‖
          ≤ ∑ r ∈ Finset.range (k + 1),
              (k.choose r : ℝ) * Mχ * (C₆ / √(1 + ‖ν‖ ^ 2)) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hrk : r ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
            rw [iteratedFDerivWithin_of_isOpen r hU_open hs,
              iteratedFDerivWithin_of_isOpen (k - r) hU_open hs]
            have h1 := hMχ_bd r (hrk.trans hk) s
            have h2 : ‖iteratedFDeriv ℝ (k - r)
                (fun x : E4 =>
                  scaleCutSymCLM F q
                    ((p₀ + x) 0) ((p₀ + x) 1) ((p₀ + x) 2) ((p₀ + x) 3) ε ν) s‖ ≤
                C₆ / √(1 + ‖ν‖ ^ 2) := by
              have heq := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (n := k - r)
                (f := fun x : E4 => scaleCutSymCLM F q (x 0) (x 1) (x 2) (x 3) ε ν) p₀ s
              rw [heq]; exact hbd_sym (k - r) ((Nat.sub_le k r).trans hk)
            gcongr
        _ = (2 : ℝ) ^ k * Mχ * (C₆ / √(1 + ‖ν‖ ^ 2)) := by
            rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
            push_cast; ring
        _ ≤ (64 * Mχ * C₆) / √(1 + ‖ν‖ ^ 2) := by
            have h2k : (2 : ℝ) ^ k ≤ 64 := (pow_le_pow_right₀ (by norm_num) hk).trans (by norm_num)
            have : (2 : ℝ) ^ k * Mχ * (C₆ / √(1 + ‖ν‖ ^ 2)) =
                ((2 : ℝ) ^ k * Mχ * C₆) / √(1 + ‖ν‖ ^ 2) := by ring
            rw [this]; gcongr
    · simp only [U, Set.mem_ofPred_eq, not_forall, not_lt] at hs
      obtain ⟨m, hm⟩ := hs
      have hopen : IsOpen {x : E4 | 2 * r₀ < |x m|} :=
        isOpen_lt continuous_const (continuous_abs.comp (EuclideanSpace.proj m).continuous)
      have hev : g =ᶠ[𝓝 s] 0 := by
        filter_upwards [hopen.mem_nhds (show 2 * r₀ < |s m| by
          have : 0 < min (κ_min / 80) (1 / 48) := lt_min (by positivity) (by norm_num)
          linarith)] with x hx
        change g x = 0
        dsimp only [g]
        rw [chi4_eq_zero_of_coord hr₀ hx.le]
        exact zero_smul ℝ (scaleCutSymCLM F q
          ((p₀ + x) 0) ((p₀ + x) 1) ((p₀ + x) 2) ((p₀ + x) 3) ε ν)
      refine ⟨contDiffAt_const.congr_of_eventuallyEq hev, fun k _ => ?_⟩
      rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
      cases k with
      | zero => simp only [iteratedFDeriv_zero, Pi.zero_apply, norm_zero]; positivity
      | succ n =>
          change ‖iteratedFDeriv ℝ (n + 1) (fun _ : E4 => (0 : S6 →L[ℂ] S6)) s‖ ≤ _
          rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]
          simp only [Pi.zero_apply, norm_zero]; positivity
  exact ⟨contDiff_iff_contDiffAt.2 fun s => (hpt s).1, fun k hk s => (hpt s).2 k hk⟩

private lemma scaleBend_tube_box {κ_min κ_max : ℝ} (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max)
    (α₀ : E3)
    (hα₀ : ∀ θ, κ_min ≤ bendForm (α₀ 0) (α₀ 1) (α₀ 2) (Real.cos θ) (Real.sin θ) ∧
      bendForm (α₀ 0) (α₀ 1) (α₀ 2) (Real.cos θ) (Real.sin θ) ≤ κ_max) :
    let r₀ : ℝ := min (κ_min / 20) (1 / 12)
    let p₀ : E4 := WithLp.toLp 2 ![α₀ 0, α₀ 1, α₀ 2, 0]
    ∀ s : E4, (∀ m : Fin 4, |s m| < 2 * r₀ + min (κ_min / 80) (1 / 48)) →
      (∀ θ : ℝ, κ_min / 2 < bendForm ((p₀ + s) 0) ((p₀ + s) 1) ((p₀ + s) 2)
          (Real.cos θ) (Real.sin θ) ∧
        bendForm ((p₀ + s) 0) ((p₀ + s) 1) ((p₀ + s) 2)
          (Real.cos θ) (Real.sin θ) < 2 * κ_max) ∧
      |(p₀ + s) 3| < 1 / 4 := by
  intro r₀ p₀ s hs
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
    rw [abs_mul, abs_pow, abs_mul, abs_mul, abs_mul, abs_two] at h12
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

private lemma scaleBend_fourier_eval_eq {F q ε r₀ C_G : ℝ} (hr₀ : 0 < r₀)
    (α₀ : E3) (p₀ : E4) (hp₀ : p₀ = WithLp.toLp 2 ![α₀ 0, α₀ 1, α₀ 2, 0])
    (g : E3 → E4 → (S6 →L[ℂ] S6))
    (hg_def : ∀ ν s, g ν s =
      chi4 r₀ s • scaleCutSymCLM F q
        ((p₀ + s) 0) ((p₀ + s) 1) ((p₀ + s) 2) ((p₀ + s) 3) ε ν)
    (hg_supp : ∀ ν, Function.support (g ν) ⊆ Metric.closedBall (0 : E4) (4 * r₀))
    (hg_cont : ∀ ν, Continuous (g ν))
    (hG_cont_ζ : ∀ ν, Continuous (fun ζ => 𝓕 (g ν) ζ))
    (hG_bd : ∀ ζ ν, ‖𝓕 (g ν) ζ‖ ≤ C_G / ((1 + ‖ζ‖) ^ 6 * √(1 + ‖ν‖ ^ 2)))
    (s : E4) (ν : E3) (hs : ‖s‖ ≤ r₀) :
    scaleCutSymCLM F q (α₀ 0 + s 0) (α₀ 1 + s 1) (α₀ 2 + s 2) (s 3) ε ν -
      cutSymCLM F (α₀ 0) (α₀ 1) (α₀ 2) ε ν =
    ∫ ζ : E4, (Complex.exp ((2 * π * inner ℝ s ζ : ℝ) * Complex.I) - 1) • 𝓕 (g ν) ζ := by
  have hsm : ∀ m : Fin 4, |s m| ≤ r₀ := fun m => (abs_apply_le_norm_E4 s m).trans hs
  have h0m : ∀ m : Fin 4, |(0 : E4) m| ≤ r₀ := fun m => by simp [hr₀.le]
  have hg_int : Integrable (g ν) :=
    (hg_cont ν).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) (hg_supp ν))
  have hG_int : Integrable (fun ζ : E4 => 𝓕 (g ν) ζ) := by
    refine (integrable_inv_one_add_pow6.const_mul (C_G / √(1 + ‖ν‖ ^ 2))).mono'
      (hG_cont_ζ ν).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ζ =>
        (hG_bd ζ ν).trans_eq (by rw [div_mul_div_comm, mul_one, mul_comm (√(1 + ‖ν‖ ^ 2))]))
  have hinv_s : g ν s =
      ∫ ζ : E4, Complex.exp ((2 * π * inner ℝ s ζ : ℝ) * Complex.I) • 𝓕 (g ν) ζ := by
    have hi := hg_int.fourierInv_fourier_eq hG_int ((hg_cont ν).continuousAt (x := s))
    rw [Real.fourierInv_eq'] at hi
    rw [← hi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
    dsimp only; rw [real_inner_comm]
  have hinv_0 : g ν 0 = ∫ ζ : E4, 𝓕 (g ν) ζ := by
    have hi := hg_int.fourierInv_fourier_eq hG_int ((hg_cont ν).continuousAt (x := 0))
    rw [Real.fourierInv_eq'] at hi
    simpa using hi.symm
  have hgs : g ν s = scaleCutSymCLM F q (α₀ 0 + s 0) (α₀ 1 + s 1) (α₀ 2 + s 2) (s 3) ε ν := by
    simp [hg_def, chi4_eq_one hr₀ hsm, hp₀]
  have hg0 : g ν 0 = cutSymCLM F (α₀ 0) (α₀ 1) (α₀ 2) ε ν := by
    simp [hg_def, chi4_eq_one hr₀ h0m, hp₀, scaleCutSymCLM_zero_t]
  rw [← hgs, ← hg0, hinv_s, hinv_0,
    ← integral_sub (integrable_exp_smul hG_int (2 * π) s) hG_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
  ext v; simp [sub_smul]

private lemma norm_fourier_compact_C6_le_S6CLM {r₀ B : ℝ} (hr₀ : 0 < r₀) (hB : 0 ≤ B)
    {g : E4 → (S6 →L[ℂ] S6)} (hg : ContDiff ℝ 6 g)
    (hsupp : Function.support g ⊆ Metric.closedBall (0 : E4) (4 * r₀))
    (hbd : ∀ k ≤ 6, ∀ s : E4, ‖iteratedFDeriv ℝ k g s‖ ≤ B) (ζ : E4) :
    ‖𝓕 g ζ‖ ≤ 64 * (8 * r₀) ^ 4 * B / (1 + ‖ζ‖) ^ 6 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  set u : S6 := (𝓕 g ζ) v
  by_cases hu : u = 0
  · rw [hu, norm_zero]; positivity
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
  let L : (S6 →L[ℂ] S6) →L[ℂ] ℂ := (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ S6 v)
  have hL_norm : ‖L‖ ≤ ‖u‖ * ‖v‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have happ : ‖ContinuousLinearMap.apply ℂ S6 v‖ ≤ ‖v‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun f =>
        (f.le_opNorm v).trans_eq (mul_comm _ _)
    exact mul_le_mul (by rw [innerSL_apply_norm]) happ (norm_nonneg _) (norm_nonneg _)
  have hLR_norm : ‖L.restrictScalars ℝ‖ ≤ ‖u‖ * ‖v‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f =>
      (L.le_opNorm f).trans (mul_le_mul_of_nonneg_right hL_norm (norm_nonneg f))
  have hcd : ContDiff ℝ 6 (L ∘ g) := (L.restrictScalars ℝ).contDiff.comp hg
  have hsp : Function.support (L ∘ g) ⊆ Metric.closedBall (0 : E4) (4 * r₀) := fun s hs =>
    hsupp fun h0 => hs (by simp [Function.comp_apply, h0])
  have hdb : ∀ k ≤ 6, ∀ s : E4, ‖iteratedFDeriv ℝ k (L ∘ g) s‖ ≤ ‖u‖ * ‖v‖ * B := fun k hk s => by
    have hk' : (k : WithTop ℕ∞) ≤ 6 := by exact_mod_cast hk
    have h1 : ‖iteratedFDeriv ℝ k ((L.restrictScalars ℝ) ∘ g) s‖ ≤
        ‖L.restrictScalars ℝ‖ * ‖iteratedFDeriv ℝ k g s‖ :=
      (L.restrictScalars ℝ).norm_iteratedFDeriv_comp_left (hg.contDiffAt (x := s)) hk'
    exact h1.trans (mul_le_mul hLR_norm (hbd k hk s) (norm_nonneg _) (by positivity))
  have hfc := norm_fourier_compact_C6_le (E := ℂ) hr₀ (by positivity : 0 ≤ ‖u‖ * ‖v‖ * B)
    hcd hsp hdb ζ
  have hg_int : Integrable g :=
    hg.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hsupp)
  have hF_eq : 𝓕 (L ∘ g) ζ = L (𝓕 g ζ) := by
    rw [Real.fourier_eq', Real.fourier_eq',
      ← L.integral_comp_comm (integrable_exp_smul_left hg_int (-2 * π) ζ)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    simp [Function.comp_apply, map_smul]
  have hLu : ‖L (𝓕 g ζ)‖ = ‖u‖ ^ 2 := by
    change ‖⟪u, u⟫‖ = ‖u‖ ^ 2
    rw [inner_self_eq_norm_sq_to_K, norm_pow]
    simp
  rw [hF_eq, hLu] at hfc
  have hmul : ‖u‖ * ‖u‖ ≤ ‖u‖ * (64 * (8 * r₀) ^ 4 * B / (1 + ‖ζ‖) ^ 6 * ‖v‖) := by
    calc ‖u‖ * ‖u‖ = ‖u‖ ^ 2 := (sq ‖u‖).symm
      _ ≤ 64 * (8 * r₀) ^ 4 * (‖u‖ * ‖v‖ * B) / (1 + ‖ζ‖) ^ 6 := hfc
      _ = ‖u‖ * (64 * (8 * r₀) ^ 4 * B / (1 + ‖ζ‖) ^ 6 * ‖v‖) := by ring
  exact le_of_mul_le_mul_left hmul hu_pos

private lemma scaleBend_g_data_of_bounds
    {F κ_min κ_max ε q r₀ Mχ C₆ : ℝ}
    (hκmin : 0 < κ_min) (hr₀_pos : 0 < r₀) (hMχ : 0 < Mχ) (hC₆ : 0 < C₆)
    (hMχ_bd : ∀ k ≤ 6, ∀ s : E4, ‖iteratedFDeriv ℝ k (chi4 r₀) s‖ ≤ Mχ)
    (p₀ : E4) (g : E3 → E4 → (S6 →L[ℂ] S6))
    (hg_def : ∀ ν s, g ν s =
      chi4 r₀ s • scaleCutSymCLM F q
        ((p₀ + s) 0) ((p₀ + s) 1) ((p₀ + s) 2) ((p₀ + s) 3) ε ν)
    (C_G : ℝ) (hCG_eq : C_G = 64 * (8 * r₀) ^ 4 * (64 * Mχ * C₆))
    (htube_box : ∀ s : E4, (∀ m : Fin 4, |s m| < 2 * r₀ + min (κ_min / 80) (1 / 48)) →
      (∀ θ : ℝ, κ_min / 2 < bendForm ((p₀ + s) 0) ((p₀ + s) 1) ((p₀ + s) 2)
          (Real.cos θ) (Real.sin θ) ∧
        bendForm ((p₀ + s) 0) ((p₀ + s) 1) ((p₀ + s) 2)
          (Real.cos θ) (Real.sin θ) < 2 * κ_max) ∧
      |(p₀ + s) 3| < 1 / 4)
    (hD6q : ∀ (p : E4),
      (∀ θ, κ_min / 2 < bendForm (p 0) (p 1) (p 2) (Real.cos θ) (Real.sin θ) ∧
        bendForm (p 0) (p 1) (p 2) (Real.cos θ) (Real.sin θ) < 2 * κ_max) →
      |p 3| < 1 / 4 →
      ∀ (ν : E3),
        ContDiffAt ℝ 6
          (fun x : E4 => scaleCutSymCLM F q (x 0) (x 1) (x 2) (x 3) ε ν) p ∧
        ∀ k ≤ 6,
          ‖iteratedFDeriv ℝ k
            (fun x : E4 => scaleCutSymCLM F q (x 0) (x 1) (x 2) (x 3) ε ν) p‖ ≤
          C₆ / √(1 + ‖ν‖ ^ 2)) :
    (∀ ν, Function.support (g ν) ⊆ Metric.closedBall (0 : E4) (4 * r₀)) ∧
    (∀ ν, Continuous (g ν)) ∧
    (∀ ν s, ‖g ν s‖ ≤ (64 * Mχ * C₆) / √(1 + ‖ν‖ ^ 2)) ∧
    (∀ ζ ν, ‖𝓕 (g ν) ζ‖ ≤ C_G / ((1 + ‖ζ‖) ^ 6 * √(1 + ‖ν‖ ^ 2))) := by
  have hge : ∀ ν, g ν = fun s : E4 =>
      chi4 r₀ s • scaleCutSymCLM F q
        ((p₀ + s) 0) ((p₀ + s) 1) ((p₀ + s) 2) ((p₀ + s) 3) ε ν :=
    fun ν => funext (hg_def ν)
  have hg_supp : ∀ ν, Function.support (g ν) ⊆ Metric.closedBall (0 : E4) (4 * r₀) := by
    intro ν s hs
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    exact hs (by
      rw [hg_def ν s, chi4_eq_zero_of_norm hr₀_pos hgt.le]
      exact zero_smul ℝ (scaleCutSymCLM F q
        ((p₀ + s) 0) ((p₀ + s) 1) ((p₀ + s) 2) ((p₀ + s) 3) ε ν))
  have hg_cd_bd : ∀ ν, ContDiff ℝ 6 (g ν) ∧
      ∀ k ≤ 6, ∀ s : E4, ‖iteratedFDeriv ℝ k (g ν) s‖ ≤ (64 * Mχ * C₆) / √(1 + ‖ν‖ ^ 2) := by
    intro ν
    have hcd := scaleBend_g_contDiff_bound hκmin hr₀_pos hMχ hC₆ hMχ_bd p₀ htube_box hD6q ν
    rwa [← hge ν] at hcd
  have hB0 : 0 ≤ 64 * Mχ * C₆ := by positivity
  refine ⟨hg_supp, fun ν => (hg_cd_bd ν).1.continuous, fun ν s => ?_, fun ζ ν => ?_⟩
  · have h0 := (hg_cd_bd ν).2 0 (Nat.zero_le 6) s
    rwa [norm_iteratedFDeriv_zero] at h0
  · have h := norm_fourier_compact_C6_le_S6CLM hr₀_pos
      (div_nonneg hB0 (Real.sqrt_nonneg _)) (hg_cd_bd ν).1 (hg_supp ν) (hg_cd_bd ν).2 ζ
    exact h.trans_eq (by
      rw [hCG_eq, ← mul_div_assoc, div_div, mul_comm (√(1 + ‖ν‖ ^ 2))])

private lemma continuous_left_of_uncurry {G : E4 → E3 → (S6 →L[ℂ] S6)}
    (h : Continuous (Function.uncurry G)) (ν : E3) : Continuous (fun ζ => G ζ ν) :=
  h.comp (continuous_id.prodMk continuous_const)

private lemma continuous_right_of_uncurry {G : E4 → E3 → (S6 →L[ℂ] S6)}
    (h : Continuous (Function.uncurry G)) (ζ : E4) : Continuous (fun ν => G ζ ν) :=
  h.comp (continuous_const.prodMk continuous_id)

private lemma scaleBend_symbol_fourier_expansion_of_data
    {F κ_min κ_max ε q r₀ Mχ C₆ : ℝ}
    (hF : 1 ≤ F) (hκmin : 0 < κ_min) (hε : 0 < ε) (hr₀_pos : 0 < r₀)
    (hMχ : 0 < Mχ) (hC₆ : 0 < C₆)
    (hMχ_bd : ∀ k ≤ 6, ∀ s : E4, ‖iteratedFDeriv ℝ k (chi4 r₀) s‖ ≤ Mχ)
    (hD6q : ∀ (p : E4),
      (∀ θ, κ_min / 2 < bendForm (p 0) (p 1) (p 2) (Real.cos θ) (Real.sin θ) ∧
        bendForm (p 0) (p 1) (p 2) (Real.cos θ) (Real.sin θ) < 2 * κ_max) →
      |p 3| < 1 / 4 →
      ∀ (ν : E3),
        ContDiffAt ℝ 6
          (fun x : E4 => scaleCutSymCLM F q (x 0) (x 1) (x 2) (x 3) ε ν) p ∧
        ∀ k ≤ 6,
          ‖iteratedFDeriv ℝ k
            (fun x : E4 => scaleCutSymCLM F q (x 0) (x 1) (x 2) (x 3) ε ν) p‖ ≤
          C₆ / √(1 + ‖ν‖ ^ 2))
    (α₀ : E3) (p₀ : E4) (hp₀ : p₀ = WithLp.toLp 2 ![α₀ 0, α₀ 1, α₀ 2, 0])
    (g : E3 → E4 → (S6 →L[ℂ] S6))
    (hg_def : ∀ ν s, g ν s =
      chi4 r₀ s • scaleCutSymCLM F q
        ((p₀ + s) 0) ((p₀ + s) 1) ((p₀ + s) 2) ((p₀ + s) 3) ε ν)
    (C_G : ℝ) (hCG_eq : C_G = 64 * (8 * r₀) ^ 4 * (64 * Mχ * C₆))
    (htube_box : ∀ s : E4, (∀ m : Fin 4, |s m| < 2 * r₀ + min (κ_min / 80) (1 / 48)) →
      (∀ θ : ℝ, κ_min / 2 < bendForm ((p₀ + s) 0) ((p₀ + s) 1) ((p₀ + s) 2)
          (Real.cos θ) (Real.sin θ) ∧
        bendForm ((p₀ + s) 0) ((p₀ + s) 1) ((p₀ + s) 2)
          (Real.cos θ) (Real.sin θ) < 2 * κ_max) ∧
      |(p₀ + s) 3| < 1 / 4) :
    ∃ G : E4 → E3 → (S6 →L[ℂ] S6),
      Continuous (Function.uncurry G) ∧
      (∀ ν, Continuous (fun ζ => G ζ ν)) ∧
      (∀ ζ, Continuous (fun ν => G ζ ν)) ∧
      (∀ ζ ν, ‖G ζ ν‖ ≤ C_G / ((1 + ‖ζ‖) ^ 6 * √(1 + ‖ν‖ ^ 2))) ∧
      (∀ (s : E4) (ν : E3), ‖s‖ ≤ r₀ →
        scaleCutSymCLM F q (α₀ 0 + s 0) (α₀ 1 + s 1) (α₀ 2 + s 2) (s 3) ε ν -
          cutSymCLM F (α₀ 0) (α₀ 1) (α₀ 2) ε ν =
        ∫ ζ : E4, (Complex.exp ((2 * π * inner ℝ s ζ : ℝ) * Complex.I) - 1) • G ζ ν) := by
  obtain ⟨hg_supp, hg_cont, hg_bd0, hG_bd⟩ :=
    scaleBend_g_data_of_bounds hκmin hr₀_pos hMχ hC₆ hMχ_bd p₀ g hg_def C_G hCG_eq htube_box hD6q
  have hG_joint : Continuous (Function.uncurry (fun ζ ν => 𝓕 (g ν) ζ)) :=
    scaleBend_G_joint_continuous hF hκmin hε hr₀_pos (by positivity : 0 ≤ 64 * Mχ * C₆)
      p₀ g hg_def htube_box hg_cont hg_supp hg_bd0
  have hG_cont_ζ : ∀ ν, Continuous (fun ζ => 𝓕 (g ν) ζ) :=
    continuous_left_of_uncurry hG_joint
  exact ⟨fun ζ ν => 𝓕 (g ν) ζ, hG_joint, hG_cont_ζ,
    continuous_right_of_uncurry hG_joint, hG_bd,
    fun s ν hs => scaleBend_fourier_eval_eq hr₀_pos α₀ p₀ hp₀ g hg_def hg_supp
      hg_cont hG_cont_ζ hG_bd s ν hs⟩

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
          Continuous (Function.uncurry G) ∧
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
  obtain ⟨Mχ, hMχ, hMχ_bd⟩ := scaleBend_chi4_deriv_bound hr₀
  refine ⟨64 * (8 * r₀) ^ 4 * (64 * Mχ * C₆), by positivity, fun {q} hq0 hq1 α₀ hα₀ => ?_⟩
  exact scaleBend_symbol_fourier_expansion_of_data hF hκmin hε hr₀ hMχ hC₆ hMχ_bd
    (hD6 hq0 hq1) α₀ (WithLp.toLp 2 ![α₀ 0, α₀ 1, α₀ 2, 0]) rfl
    (fun ν s => chi4 r₀ s • scaleCutSymCLM F q
      (((WithLp.toLp 2 ![α₀ 0, α₀ 1, α₀ 2, 0] : E4) + s) 0)
      (((WithLp.toLp 2 ![α₀ 0, α₀ 1, α₀ 2, 0] : E4) + s) 1)
      (((WithLp.toLp 2 ![α₀ 0, α₀ 1, α₀ 2, 0] : E4) + s) 2)
      (((WithLp.toLp 2 ![α₀ 0, α₀ 1, α₀ 2, 0] : E4) + s) 3) ε ν)
    (fun _ _ => rfl) (64 * (8 * r₀) ^ 4 * (64 * Mχ * C₆)) rfl
    (scaleBend_tube_box hκmin hκle α₀ hα₀)

end ScaleBendFourierExpand

/-! ## Section 2: `L²` Multiplier, Physical Variable-Scale Operator & Main `E_frame` Bound -/

section ScaleEFrameBound

/-- Pointwise multiplier in `L2S` for a `6 × 6` Fourier symbol `G ζ : E3 → (S6 →L[ℂ] S6)`. -/
def mulSym4L2 {G : E4 → E3 → (S6 →L[ℂ] S6)} {C_G : ℝ} (hCG0 : 0 ≤ C_G)
    (hGν : ∀ ζ, Continuous (fun ν => G ζ ν))
    (hGbd : ∀ ζ ν, ‖G ζ ν‖ ≤ C_G / ((1 + ‖ζ‖) ^ 6 * √(1 + ‖ν‖ ^ 2)))
    (ζ : E4) (w : L2S) : L2S :=
  (MemLp.of_le_mul (c := C_G / (1 + ‖ζ‖) ^ 6) (Lp.memLp (fourierS6 w))
    ((ContinuousLinearMap.id ℂ (S6 →L[ℂ] S6)).aestronglyMeasurable_comp₂
      (hGν ζ).aestronglyMeasurable (Lp.aestronglyMeasurable (fourierS6 w)))
    (Filter.Eventually.of_forall fun ν => by
      calc ‖G ζ ν ((fourierS6 w : E3 → S6) ν)‖
          ≤ ‖G ζ ν‖ * ‖(fourierS6 w : E3 → S6) ν‖ := (G ζ ν).le_opNorm _
        _ ≤ (C_G / ((1 + ‖ζ‖) ^ 6 * √(1 + ‖ν‖ ^ 2))) * ‖(fourierS6 w : E3 → S6) ν‖ := by
            gcongr; exact hGbd ζ ν
        _ ≤ (C_G / (1 + ‖ζ‖) ^ 6) * ‖(fourierS6 w : E3 → S6) ν‖ :=
            mul_le_mul_of_nonneg_right (div_mul_sqrt_le hCG0 (by positivity))
              (norm_nonneg _))).toLp _

private lemma mulSym4L2_ae {G : E4 → E3 → (S6 →L[ℂ] S6)} {C_G : ℝ} (hCG0 : 0 ≤ C_G)
    (hGν : ∀ ζ, Continuous (fun ν => G ζ ν))
    (hGbd : ∀ ζ ν, ‖G ζ ν‖ ≤ C_G / ((1 + ‖ζ‖) ^ 6 * √(1 + ‖ν‖ ^ 2)))
    (ζ : E4) (w : L2S) :
    (mulSym4L2 hCG0 hGν hGbd ζ w : E3 → S6) =ᵐ[volume]
      fun ν => G ζ ν ((fourierS6 w : E3 → S6) ν) := by
  unfold mulSym4L2
  exact MemLp.coeFn_toLp _

lemma wSq_mulSym4L2_le {G : E4 → E3 → (S6 →L[ℂ] S6)} {C_G : ℝ} (hCG : 0 < C_G)
    (hGν : ∀ ζ, Continuous (fun ν => G ζ ν))
    (hGbd : ∀ ζ ν, ‖G ζ ν‖ ≤ C_G / ((1 + ‖ζ‖) ^ 6 * √(1 + ‖ν‖ ^ 2)))
    (ζ : E4) (w : L2S) (i : Fin 6) :
    let h := fourierS6.symm (mulSym4L2 hCG.le hGν hGbd ζ w)
    WInt (halfWeight 1) (𝓕₂ (comp i h)) ∧
    wSq (halfWeight 1) (𝓕₂ (comp i h)) ≤ (2 * π * C_G / (1 + ‖ζ‖) ^ 6 * ‖w‖) ^ 2 := by
  intro h
  have hfh : 𝓕₂ (comp i h) = comp i (mulSym4L2 hCG.le hGν hGbd ζ w) := by
    simp [h, fourier_comp_symm]
  rw [hfh]
  have hae : ∀ᵐ ν, ‖(comp i (mulSym4L2 hCG.le hGν hGbd ζ w) : E3 → ℂ) ν‖ ≤
      (C_G / ((1 + ‖ζ‖) ^ 6 * √(1 + ‖ν‖ ^ 2))) * ‖(fourierS6 w : E3 → S6) ν‖ := by
    filter_upwards [comp_ae i (mulSym4L2 hCG.le hGν hGbd ζ w),
      mulSym4L2_ae hCG.le hGν hGbd ζ w] with ν h1 h2
    rw [h1, h2]
    calc ‖(G ζ ν ((fourierS6 w : E3 → S6) ν)) i‖
        ≤ ‖G ζ ν ((fourierS6 w : E3 → S6) ν)‖ := PiLp.norm_apply_le _ i
      _ ≤ ‖G ζ ν‖ * ‖(fourierS6 w : E3 → S6) ν‖ := (G ζ ν).le_opNorm _
      _ ≤ (C_G / ((1 + ‖ζ‖) ^ 6 * √(1 + ‖ν‖ ^ 2))) * ‖(fourierS6 w : E3 → S6) ν‖ := by
          gcongr; exact hGbd ζ ν
  have hhw : ∀ ν : E3, halfWeight 1 ν ^ 2 ≤ (2 * π) ^ 2 * (1 + ‖ν‖ ^ 2) := fun ν => by
    unfold halfWeight
    have h1 : 1 + π ^ 2 * ‖ν‖ ^ 2 ≤ (2 * π) ^ 2 * (1 + ‖ν‖ ^ 2) := by
      have : (1 : ℝ) ≤ (2 * π) ^ 2 := by nlinarith [Real.pi_gt_three]
      nlinarith [sq_nonneg ‖ν‖, sq_nonneg Real.pi]
    rw [Real.sq_sqrt (by positivity)]; exact h1
  have hpw : ∀ᵐ ν,
      halfWeight 1 ν ^ 2 * ‖(comp i (mulSym4L2 hCG.le hGν hGbd ζ w) : E3 → ℂ) ν‖ ^ 2 ≤
        (2 * π * C_G / (1 + ‖ζ‖) ^ 6) ^ 2 * ‖(fourierS6 w : E3 → S6) ν‖ ^ 2 := by
    filter_upwards [hae] with ν hν
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hν 2
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
    calc halfWeight 1 ν ^ 2 * ‖(comp i (mulSym4L2 hCG.le hGν hGbd ζ w) : E3 → ℂ) ν‖ ^ 2
        ≤ ((2 * π) ^ 2 * (1 + ‖ν‖ ^ 2)) *
            (C_G ^ 2 / (((1 + ‖ζ‖) ^ 6) ^ 2 * (1 + ‖ν‖ ^ 2)) * ‖(fourierS6 w : E3 → S6) ν‖ ^ 2) :=
          mul_le_mul (hhw ν) hsq (sq_nonneg _) (by positivity)
      _ = (2 * π * C_G / (1 + ‖ζ‖) ^ 6) ^ 2 * ‖(fourierS6 w : E3 → S6) ν‖ ^ 2 := by
          field_simp [(by positivity : (1 + ‖ν‖ ^ 2) ≠ 0), (by positivity : (1 + ‖ζ‖) ^ 6 ≠ 0)]
  have hnorm_sq_int : Integrable (fun ν : E3 => ‖(fourierS6 w : E3 → S6) ν‖ ^ 2) :=
    (Lp.memLp (fourierS6 w)).norm.integrable_sq
  have hWInt : WInt (halfWeight 1) (comp i (mulSym4L2 hCG.le hGν hGbd ζ w)) := by
    refine (hnorm_sq_int.const_mul ((2 * π * C_G / (1 + ‖ζ‖) ^ 6) ^ 2)).mono' ?_ ?_
    · exact (((by unfold halfWeight; fun_prop :
        Continuous (halfWeight 1)).aestronglyMeasurable.pow 2).mul
        ((Lp.aestronglyMeasurable (comp i (mulSym4L2 hCG.le hGν hGbd ζ w))).norm.pow 2))
    · filter_upwards [hpw] with ν hν
      rwa [Real.norm_of_nonneg (by positivity)]
  refine ⟨hWInt, ?_⟩
  unfold wSq
  calc ∫ ν, halfWeight 1 ν ^ 2 * ‖(comp i (mulSym4L2 hCG.le hGν hGbd ζ w) : E3 → ℂ) ν‖ ^ 2
      ≤ ∫ ν, (2 * π * C_G / (1 + ‖ζ‖) ^ 6) ^ 2 * ‖(fourierS6 w : E3 → S6) ν‖ ^ 2 :=
        integral_mono_ae hWInt (hnorm_sq_int.const_mul _) hpw
    _ = (2 * π * C_G / (1 + ‖ζ‖) ^ 6) ^ 2 * ∫ ν, ‖(fourierS6 w : E3 → S6) ν‖ ^ 2 :=
        integral_const_mul _ _
    _ = (2 * π * C_G / (1 + ‖ζ‖) ^ 6) ^ 2 * ‖fourierS6 w‖ ^ 2 := by
        rw [norm_sq_eq_integral]
    _ = (2 * π * C_G / (1 + ‖ζ‖) ^ 6 * ‖w‖) ^ 2 := by
        rw [LinearIsometryEquiv.norm_map]; ring

lemma norm_comp_mulSym4L2_le {G : E4 → E3 → (S6 →L[ℂ] S6)} {C_G : ℝ} (hCG : 0 < C_G)
    (hGν : ∀ ζ, Continuous (fun ν => G ζ ν))
    (hGbd : ∀ ζ ν, ‖G ζ ν‖ ≤ C_G / ((1 + ‖ζ‖) ^ 6 * √(1 + ‖ν‖ ^ 2)))
    (ζ : E4) (w : L2S) (i : Fin 6) :
    ‖comp i (fourierS6.symm (mulSym4L2 hCG.le hGν hGbd ζ w))‖ ≤ C_G / (1 + ‖ζ‖) ^ 6 * ‖w‖ := by
  have h1 : ‖comp i (fourierS6.symm (mulSym4L2 hCG.le hGν hGbd ζ w))‖ =
      ‖comp i (mulSym4L2 hCG.le hGν hGbd ζ w)‖ := by
    rw [← LinearIsometryEquiv.norm_map 𝓕₂, fourier_comp_symm]
  rw [h1]
  have hsq : ‖comp i (mulSym4L2 hCG.le hGν hGbd ζ w)‖ ^ 2 ≤ (C_G / (1 + ‖ζ‖) ^ 6 * ‖w‖) ^ 2 := by
    rw [norm_sq_L2]
    have hpw : ∀ᵐ ν, ‖(comp i (mulSym4L2 hCG.le hGν hGbd ζ w) : E3 → ℂ) ν‖ ^ 2 ≤
        (C_G / (1 + ‖ζ‖) ^ 6) ^ 2 * ‖(fourierS6 w : E3 → S6) ν‖ ^ 2 := by
      filter_upwards [comp_ae i (mulSym4L2 hCG.le hGν hGbd ζ w),
        mulSym4L2_ae hCG.le hGν hGbd ζ w] with ν h1 h2
      rw [h1, h2]
      have hn : ‖(G ζ ν ((fourierS6 w : E3 → S6) ν)) i‖ ≤
          (C_G / (1 + ‖ζ‖) ^ 6) * ‖(fourierS6 w : E3 → S6) ν‖ :=
        calc _ ≤ ‖G ζ ν ((fourierS6 w : E3 → S6) ν)‖ := PiLp.norm_apply_le _ i
          _ ≤ ‖G ζ ν‖ * ‖(fourierS6 w : E3 → S6) ν‖ := (G ζ ν).le_opNorm _
          _ ≤ (C_G / ((1 + ‖ζ‖) ^ 6 * √(1 + ‖ν‖ ^ 2))) * ‖(fourierS6 w : E3 → S6) ν‖ := by
              gcongr; exact hGbd ζ ν
          _ ≤ (C_G / (1 + ‖ζ‖) ^ 6) * ‖(fourierS6 w : E3 → S6) ν‖ :=
              mul_le_mul_of_nonneg_right (div_mul_sqrt_le hCG.le (by positivity))
                (norm_nonneg _)
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hn 2
    calc ∫ ν, ‖(comp i (mulSym4L2 hCG.le hGν hGbd ζ w) : E3 → ℂ) ν‖ ^ 2
        ≤ ∫ ν, (C_G / (1 + ‖ζ‖) ^ 6) ^ 2 * ‖(fourierS6 w : E3 → S6) ν‖ ^ 2 :=
          integral_mono_ae
            (Lp.memLp (comp i (mulSym4L2 hCG.le hGν hGbd ζ w))).norm.integrable_sq
            ((Lp.memLp (fourierS6 w)).norm.integrable_sq.const_mul _) hpw
      _ = (C_G / (1 + ‖ζ‖) ^ 6) ^ 2 * ‖fourierS6 w‖ ^ 2 := by
          rw [integral_const_mul, norm_sq_eq_integral]
      _ = (C_G / (1 + ‖ζ‖) ^ 6 * ‖w‖) ^ 2 := by rw [LinearIsometryEquiv.norm_map]; ring
  nlinarith [norm_nonneg (comp i (mulSym4L2 hCG.le hGν hGbd ζ w)),
    show (0 : ℝ) ≤ C_G / (1 + ‖ζ‖) ^ 6 * ‖w‖ by positivity]

/-- Physical-space variable-scale-and-bend kernel `K_var(Z, W, i, j)`. -/
def varScaleKernel (F q ε : ℝ) (α₀ : E3) (φ : E3 → ℝ) (β : E3 → E3) (t : E3 → ℝ)
    (i j : Fin 6) (Z W : E3) : ℝ :=
  φ Z * scaleCutKernel F q (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2) (t Z) ε i j (W - Z)

private lemma measurable_varScaleKernel {F ε q : ℝ} (hF0 : 0 < F) (hε : 0 < ε)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (α₀ : E3)
    {φ : E3 → ℝ} (hφ : ContDiff ℝ 1 φ)
    {β : E3 → E3} (hβ : ContDiff ℝ 1 β) {t : E3 → ℝ} (ht : ContDiff ℝ 1 t)
    (i j : Fin 6) :
    Measurable (fun p : E3 × E3 => varScaleKernel F q ε α₀ φ β t i j p.1 p.2) := by
  have hchi_cont : Continuous (chiScale F) := ScatCutKernelFourier3D.continuous_chiScale F
  have hmφ : Measurable (fun p : E3 × E3 => φ p.1) := hφ.continuous.measurable.comp measurable_fst
  have hmβ : Measurable (fun p : E3 × E3 => β p.1) := hβ.continuous.measurable.comp measurable_fst
  have hmt : Measurable (fun p : E3 × E3 => t p.1) := ht.continuous.measurable.comp measurable_fst
  have hmg1 : Measurable (gamma1 q) := by
    unfold gamma1; exact (measurable_const.add
      (ScatScaleBendDeriv3D.contDiff_phiQ_and_bound hq0 hq1).1.continuous.measurable).inv
  have hmg0 : Measurable (gamma0 q) := by
    unfold gamma0 sigma; exact hmg1.mul (hmg1.mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id)))
  have hmd0 : Measurable (fun p : E3 × E3 =>
      gamma0 q (t p.1) * (p.2 - p.1) 0) :=
    (hmg0.comp hmt).mul ((EuclideanSpace.proj (0 : Fin 3)).continuous.measurable.comp
      (measurable_snd.sub measurable_fst))
  have hmd1 : Measurable (fun p : E3 × E3 =>
      gamma1 q (t p.1) * (p.2 - p.1) 1) :=
    (hmg1.comp hmt).mul ((EuclideanSpace.proj (1 : Fin 3)).continuous.measurable.comp
      (measurable_snd.sub measurable_fst))
  have hmd2 : Measurable (fun p : E3 × E3 =>
      gamma1 q (t p.1) * (p.2 - p.1) 2) :=
    (hmg1.comp hmt).mul ((EuclideanSpace.proj (2 : Fin 3)).continuous.measurable.comp
      (measurable_snd.sub measurable_fst))
  have hmr2 : Measurable (fun p : E3 × E3 =>
      (gamma1 q (t p.1) * (p.2 - p.1) 1) ^ 2 + (gamma1 q (t p.1) * (p.2 - p.1) 2) ^ 2) :=
    (hmd1.pow_const 2).add (hmd2.pow_const 2)
  have hm_psi : Measurable (psiCut ε) := (contDiff_psiCut hε).continuous.measurable
  have hm_chi : Measurable
      (ScatteringTensorFrozenKernel3D.chiMoment F (chiScaleRadius F) (chiScale F)) := by
    have hrad : -chiScaleRadius F ≤ chiScaleRadius F := by
      have : 0 < chiScaleRadius F := by unfold chiScaleRadius; positivity
      linarith
    have heq : ScatteringTensorFrozenKernel3D.chiMoment F (chiScaleRadius F) (chiScale F) =
        fun κ => ∫ lam in Ioc (-chiScaleRadius F) (chiScaleRadius F),
          chiScale F lam ^ 2 * rexp (F * lam ^ 2 / (2 * κ)) := funext fun κ => by
      unfold ScatteringTensorFrozenKernel3D.chiMoment
      exact intervalIntegral.integral_of_le hrad
    rw [heq]
    exact (StronglyMeasurable.integral_prod_right
      (((hchi_cont.measurable.comp measurable_snd).pow_const 2).mul
        (Real.continuous_exp.measurable.comp
          ((measurable_const.mul (measurable_snd.pow_const 2)).div
            (measurable_const.mul measurable_fst)))).stronglyMeasurable).measurable
  have hm_ktv : ∀ idx : Fin 6, Measurable (fun v : ℝ × ℝ × ℝ =>
      ScatteringTensorFrozenKernel3D.kernelTensorVec v.1 v.2.1 v.2.2 idx) := by
    intro idx; fin_cases idx <;> (unfold ScatteringTensorFrozenKernel3D.kernelTensorVec; fun_prop)
  have hm_a0 : Measurable (fun p : E3 × E3 => α₀ 0 + β p.1 0) :=
    measurable_const.add ((EuclideanSpace.proj (0 : Fin 3)).continuous.measurable.comp hmβ)
  have hm_a1 : Measurable (fun p : E3 × E3 => α₀ 1 + β p.1 1) :=
    measurable_const.add ((EuclideanSpace.proj (1 : Fin 3)).continuous.measurable.comp hmβ)
  have hm_a2 : Measurable (fun p : E3 × E3 => α₀ 2 + β p.1 2) :=
    measurable_const.add ((EuclideanSpace.proj (2 : Fin 3)).continuous.measurable.comp hmβ)
  have hm_r : Measurable (fun p : E3 × E3 =>
      √((gamma1 q (t p.1) * (p.2 - p.1) 1) ^ 2 + (gamma1 q (t p.1) * (p.2 - p.1) 2) ^ 2)) :=
    Real.continuous_sqrt.measurable.comp hmr2
  have hm_u1 : Measurable (fun p : E3 × E3 =>
      (gamma1 q (t p.1) * (p.2 - p.1) 1) /
        √((gamma1 q (t p.1) * (p.2 - p.1) 1) ^ 2 + (gamma1 q (t p.1) * (p.2 - p.1) 2) ^ 2)) :=
    hmd1.div hm_r
  have hm_u2 : Measurable (fun p : E3 × E3 =>
      (gamma1 q (t p.1) * (p.2 - p.1) 2) /
        √((gamma1 q (t p.1) * (p.2 - p.1) 1) ^ 2 + (gamma1 q (t p.1) * (p.2 - p.1) 2) ^ 2)) :=
    hmd2.div hm_r
  have hm_κ : Measurable (fun p : E3 × E3 =>
      bendForm (α₀ 0 + β p.1 0) (α₀ 1 + β p.1 1) (α₀ 2 + β p.1 2)
        ((gamma1 q (t p.1) * (p.2 - p.1) 1) /
          √((gamma1 q (t p.1) * (p.2 - p.1) 1) ^ 2 +
            (gamma1 q (t p.1) * (p.2 - p.1) 2) ^ 2))
        ((gamma1 q (t p.1) * (p.2 - p.1) 2) /
          √((gamma1 q (t p.1) * (p.2 - p.1) 1) ^ 2 +
            (gamma1 q (t p.1) * (p.2 - p.1) 2) ^ 2))) := by
    unfold bendForm
    exact ((hm_a0.mul (hm_u1.pow_const 2)).add
      (((measurable_const.mul hm_a2).mul hm_u1).mul hm_u2)).add (hm_a1.mul (hm_u2.pow_const 2))
  have hm_d0r : Measurable (fun p : E3 × E3 =>
      (gamma0 q (t p.1) * (p.2 - p.1) 0) /
        √((gamma1 q (t p.1) * (p.2 - p.1) 1) ^ 2 + (gamma1 q (t p.1) * (p.2 - p.1) 2) ^ 2)) :=
    hmd0.div hm_r
  have hm_sub := hm_d0r.sub (hm_κ.mul hm_r)
  have hm_add := hm_d0r.add (hm_κ.mul hm_r)
  have hm_body : Measurable (fun p : E3 × E3 =>
      let rsq := (gamma1 q (t p.1) * (p.2 - p.1) 1) ^ 2 +
        (gamma1 q (t p.1) * (p.2 - p.1) 2) ^ 2
      let r := √rsq
      let u₁ := (gamma1 q (t p.1) * (p.2 - p.1) 1) / r
      let u₂ := (gamma1 q (t p.1) * (p.2 - p.1) 2) / r
      let κ := bendForm (α₀ 0 + β p.1 0) (α₀ 1 + β p.1 1) (α₀ 2 + β p.1 2) u₁ u₂
      let u := (gamma0 q (t p.1) * (p.2 - p.1) 0) / r
      (ScatteringTensorFrozenKernel3D.chiMoment F (chiScaleRadius F) (chiScale F) κ /
          (κ * rsq)) *
        rexp (-F * (u ^ 2 / (2 * κ) + κ * rsq / 2)) *
        ScatteringTensorFrozenKernel3D.kernelTensorVec (u - κ * r) u₁ u₂ i *
        ScatteringTensorFrozenKernel3D.kernelTensorVec (u + κ * r) u₁ u₂ j *
        psiCut ε (u - κ * r) ^ 2) :=
    ((((((hm_chi.comp hm_κ).div (hm_κ.mul hmr2)).mul
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul
          (((hm_d0r.pow_const 2).div (measurable_const.mul hm_κ)).add
            ((hm_κ.mul hmr2).div_const 2))))).mul
      ((hm_ktv i).comp (hm_sub.prodMk (hm_u1.prodMk hm_u2)))).mul
      ((hm_ktv j).comp (hm_add.prodMk (hm_u1.prodMk hm_u2)))).mul
      ((hm_psi.comp hm_sub).pow_const 2))
  have hm_ker : Measurable (fun p : E3 × E3 =>
      cutNormalKernel F (α₀ 0 + β p.1 0) (α₀ 1 + β p.1 1) (α₀ 2 + β p.1 2)
        (chiScaleRadius F) (chiScale F) (fun μ => psiCut ε μ ^ 2) i j
        (scaleDiag (gamma0 q (t p.1)) (gamma1 q (t p.1)) (p.2 - p.1))) := by
    have heq : (fun p : E3 × E3 =>
        cutNormalKernel F (α₀ 0 + β p.1 0) (α₀ 1 + β p.1 1) (α₀ 2 + β p.1 2)
          (chiScaleRadius F) (chiScale F) (fun μ => psiCut ε μ ^ 2) i j
          (scaleDiag (gamma0 q (t p.1)) (gamma1 q (t p.1)) (p.2 - p.1))) =
        fun p =>
          if (gamma1 q (t p.1) * (p.2 - p.1) 1) ^ 2 + (gamma1 q (t p.1) * (p.2 - p.1) 2) ^ 2 = 0
          then 0
          else
            let rsq := (gamma1 q (t p.1) * (p.2 - p.1) 1) ^ 2 +
              (gamma1 q (t p.1) * (p.2 - p.1) 2) ^ 2
            let r := √rsq
            let u₁ := (gamma1 q (t p.1) * (p.2 - p.1) 1) / r
            let u₂ := (gamma1 q (t p.1) * (p.2 - p.1) 2) / r
            let κ := bendForm (α₀ 0 + β p.1 0) (α₀ 1 + β p.1 1) (α₀ 2 + β p.1 2) u₁ u₂
            let u := (gamma0 q (t p.1) * (p.2 - p.1) 0) / r
            (ScatteringTensorFrozenKernel3D.chiMoment F (chiScaleRadius F) (chiScale F) κ /
                (κ * rsq)) *
              rexp (-F * (u ^ 2 / (2 * κ) + κ * rsq / 2)) *
              ScatteringTensorFrozenKernel3D.kernelTensorVec (u - κ * r) u₁ u₂ i *
              ScatteringTensorFrozenKernel3D.kernelTensorVec (u + κ * r) u₁ u₂ j *
              psiCut ε (u - κ * r) ^ 2 := by
      funext p
      unfold cutNormalKernel ScatteringTensorFrozenKernel3D.frozenNormalKernel scaleDiag
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      split_ifs <;> rfl
    rw [heq]
    exact Measurable.ite (measurableSet_eq_fun hmr2 measurable_const) measurable_const hm_body
  exact hmφ.mul (((hmg0.comp hmt).mul ((hmg1.comp hmt).pow_const 2)).mul hm_ker)

private lemma bendForm_add_small_bounds {κ_min κ_max : ℝ} (hκle : κ_min ≤ κ_max)
    {α₀ b0 : E3} {t0 : ℝ}
    (hα₀ : ∀ θ, κ_min ≤ bendForm (α₀ 0) (α₀ 1) (α₀ 2) (Real.cos θ) (Real.sin θ) ∧
      bendForm (α₀ 0) (α₀ 1) (α₀ 2) (Real.cos θ) (Real.sin θ) ≤ κ_max)
    (hs : ‖(WithLp.toLp 2 ![b0 0, b0 1, b0 2, t0] : E4)‖ ≤ min (κ_min / 20) (1 / 12)) :
    |t0| ≤ 1 / 4 ∧
    ∀ θ, κ_min / 2 ≤ bendForm (α₀ 0 + b0 0) (α₀ 1 + b0 1) (α₀ 2 + b0 2) (Real.cos θ) (Real.sin θ) ∧
      bendForm (α₀ 0 + b0 0) (α₀ 1 + b0 1) (α₀ 2 + b0 2) (Real.cos θ) (Real.sin θ) ≤
        2 * κ_max := by
  set s4 : E4 := WithLp.toLp 2 ![b0 0, b0 1, b0 2, t0]
  have hsm : ∀ m : Fin 4, |s4 m| ≤ min (κ_min / 20) (1 / 12) := fun m =>
    (abs_apply_le_norm_E4 s4 m).trans hs
  have ht0 : |t0| ≤ 1 / 4 := by
    have h3 : s4 3 = t0 := by simp [s4]
    have hle := hsm 3; rw [h3] at hle
    linarith [min_le_right (κ_min / 20) (1 / 12)]
  refine ⟨ht0, fun θ => ?_⟩
  have hadd : bendForm (α₀ 0 + b0 0) (α₀ 1 + b0 1) (α₀ 2 + b0 2) (Real.cos θ) (Real.sin θ) =
      bendForm (α₀ 0) (α₀ 1) (α₀ 2) (Real.cos θ) (Real.sin θ) +
      bendForm (b0 0) (b0 1) (b0 2) (Real.cos θ) (Real.sin θ) := by unfold bendForm; ring
  rw [hadd]
  have hβm : |b0 0| ≤ κ_min / 20 ∧ |b0 1| ≤ κ_min / 20 ∧ |b0 2| ≤ κ_min / 20 := by
    have hr1 := min_le_left (κ_min / 20) (1 / 12)
    exact ⟨by simpa [s4] using (hsm 0).trans hr1, by simpa [s4] using (hsm 1).trans hr1,
      by simpa [s4] using (hsm 2).trans hr1⟩
  have hbd : |bendForm (b0 0) (b0 1) (b0 2) (Real.cos θ) (Real.sin θ)| ≤ 4 * (κ_min / 20) := by
    unfold bendForm
    have hcs := Real.abs_cos_le_one θ; have hsn := Real.abs_sin_le_one θ
    refine (abs_add_le _ _).trans ?_
    have h12 := abs_add_le (b0 0 * Real.cos θ ^ 2) (2 * b0 2 * Real.cos θ * Real.sin θ)
    rw [abs_mul, abs_pow, abs_mul, abs_mul, abs_mul, abs_two] at h12
    rw [abs_mul, abs_pow]
    have : |Real.cos θ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (Real.cos θ)]
    have : |Real.sin θ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (Real.sin θ)]
    have : |Real.cos θ| * |Real.sin θ| ≤ 1 := by
      nlinarith [abs_nonneg (Real.cos θ), abs_nonneg (Real.sin θ)]
    nlinarith [hβm.1, hβm.2.1, hβm.2.2,
      abs_nonneg (b0 0), abs_nonneg (b0 1), abs_nonneg (b0 2)]
  constructor <;> linarith [(hα₀ θ).1, (hα₀ θ).2, (abs_le.1 hbd).1, (abs_le.1 hbd).2, hκle]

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
  have hchi_cont : Continuous (chiScale F) := ScatCutKernelFourier3D.continuous_chiScale F
  obtain ⟨C₀, hC₀, hfr_bd⟩ := ScatteringTensorFrozenKernel3D.abs_frozenNormalKernel_le
    (S := chiScaleRadius F) hF0 (half_pos hκmin) (by linarith : κ_min / 2 ≤ 2 * κ_max)
    (by unfold chiScaleRadius; positivity) hchi_cont
  set c₀ : ℝ := F / 4
  have hc₀ : 0 < c₀ := by positivity
  set c_S : ℝ := c₀ / 3
  set C_S : ℝ := 24 * 9 * C₀
  have hcS : 0 < c_S := by positivity
  have hCS : 0 < C_S := by positivity
  refine ⟨C_S, c_S, hCS, hcS, ?_⟩
  refine ⟨measurable_varScaleKernel hF0 hε hq0 hq1 α₀ hφ hβ ht i j,
    ((integrable_decayProf_iff hcS).2 (by norm_num)).const_mul C_S, fun Z W => ?_⟩
  by_cases hφZ : φ Z = 0
  · simp only [varScaleKernel, hφZ, zero_mul, abs_zero]
    exact mul_nonneg hCS.le (decayProf_nonneg c_S 2 _)
  · obtain ⟨htZ, hbendZ⟩ := bendForm_add_small_bounds hκle hα₀ (hsmall Z hφZ)
    have hsc := scale_ratios_bounds hq0 hq1 htZ
    by_cases hZW : Z = W
    · subst hZW
      have hz : scaleDiag (gamma0 q (t Z)) (gamma1 q (t Z)) (Z - Z) = 0 := by
        ext k; fin_cases k <;> simp [scaleDiag]
      simp only [varScaleKernel, scaleCutKernel, hz,
        ScatCutKernelFourier3D.cutNormalKernel_zero, mul_zero, abs_zero]
      exact mul_nonneg hCS.le (decayProf_nonneg c_S 2 _)
    · set Δ := W - Z
      have hΔne : Δ ≠ 0 := sub_ne_zero.2 (Ne.symm hZW)
      have hΔpos : 0 < ‖Δ‖ := norm_pos_iff.2 hΔne
      set Δ' := scaleDiag (gamma0 q (t Z)) (gamma1 q (t Z)) Δ
      have hΔ'_ge : ‖Δ‖ / 3 ≤ ‖Δ'‖ := by
        have hsq : (‖Δ‖ / 3) ^ 2 ≤ ‖Δ'‖ ^ 2 := by
          rw [div_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
            Fin.sum_univ_three, Fin.sum_univ_three]
          simp [Δ', scaleDiag, Real.norm_eq_abs, mul_pow, sq_abs]
          have h0 : (1 / 9 : ℝ) ≤ gamma0 q (t Z) ^ 2 := by nlinarith [hsc.2.2.2.2.2.2.2.1]
          have h1 : (1 / 9 : ℝ) ≤ gamma1 q (t Z) ^ 2 := by nlinarith [hsc.2.2.2.1]
          nlinarith [sq_nonneg (Δ 0), sq_nonneg (Δ 1), sq_nonneg (Δ 2)]
        nlinarith [norm_nonneg Δ, norm_nonneg Δ']
      have hΔ'_pos : 0 < ‖Δ'‖ := lt_of_lt_of_le (div_pos hΔpos (by norm_num)) hΔ'_ge
      have hker : |cutNormalKernel F (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2)
          (chiScaleRadius F) (chiScale F) (fun μ => psiCut ε μ ^ 2) i j Δ'| ≤
          C₀ * rexp (-c₀ * ‖Δ'‖) / ‖Δ'‖ ^ 2 := by
        have h1 := abs_cutNormalKernel_le (F := F) (a₁ := α₀ 0 + β Z 0) (a₂ := α₀ 1 + β Z 1)
          (b := α₀ 2 + β Z 2) (S := chiScaleRadius F) (χ := chiScale F)
          (w := fun μ => psiCut ε μ ^ 2) zero_le_one (fun μ => by
            rw [abs_of_nonneg (sq_nonneg _)]
            have ha := psiCut_nonneg ε μ; have hb := psiCut_le_one ε μ; nlinarith) i j Δ'
        have h2 := hfr_bd (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2) hbendZ i j Δ'
          (norm_pos_iff.1 hΔ'_pos)
        rw [one_mul] at h1
        exact h1.trans (by simpa [c₀] using h2)
      have hg01 : gamma0 q (t Z) * gamma1 q (t Z) ^ 2 ≤ 24 := by
        nlinarith [hsc.2.2.2.2.1, hsc.2.2.2.2.2.2.2.2, hsc.2.2.2.1, hsc.2.2.2.2.2.2.2.1]
      have hγ0_pos : 0 < gamma0 q (t Z) := by linarith [hsc.2.2.2.2.2.2.2.1]
      have hγ1_pos : 0 < gamma1 q (t Z) := by linarith [hsc.2.2.2.1]
      have hnorm_sym : ‖Z - W‖ = ‖Δ‖ := norm_sub_rev Z W
      unfold varScaleKernel scaleCutKernel decayProf
      rw [hnorm_sym, abs_mul, abs_mul, abs_of_pos (mul_pos hγ0_pos (pow_pos hγ1_pos 2)),
        Real.rpow_neg (norm_nonneg _), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, ← div_eq_mul_inv]
      have hexp : rexp (-c₀ * ‖Δ'‖) ≤ rexp (-c_S * ‖Δ‖) :=
        Real.exp_le_exp.2 (by dsimp only [c_S]; nlinarith [hc₀, hΔ'_ge])
      have hinv : 1 / ‖Δ'‖ ^ 2 ≤ 9 / ‖Δ‖ ^ 2 := by
        rw [div_le_div_iff₀ (pow_pos hΔ'_pos 2) (pow_pos hΔpos 2)]
        have : (‖Δ‖ / 3) ^ 2 ≤ ‖Δ'‖ ^ 2 := pow_le_pow_left₀ (by positivity) hΔ'_ge 2
        linarith
      calc |φ Z| * (gamma0 q (t Z) * gamma1 q (t Z) ^ 2 * |cutNormalKernel _ _ _ _ _ _ _ i j Δ'|)
          ≤ 1 * (24 * (C₀ * rexp (-c₀ * ‖Δ'‖) / ‖Δ'‖ ^ 2)) := by
            gcongr; exact hφ0 Z
        _ ≤ 24 * (C₀ * rexp (-c_S * ‖Δ‖) * (9 / ‖Δ‖ ^ 2)) := by
            rw [one_mul, div_eq_mul_inv]
            have : C₀ * rexp (-c₀ * ‖Δ'‖) * (‖Δ'‖ ^ 2)⁻¹ ≤
                C₀ * rexp (-c_S * ‖Δ‖) * (9 / ‖Δ‖ ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp hC₀.le) (by simpa [one_div] using hinv)
                (by positivity) (by positivity)
            linarith
        _ = C_S * (rexp (-c_S * ‖Δ‖) / ‖Δ‖ ^ 2) := by dsimp only [C_S]; ring

private lemma varScale_h_zeta_continuous
    {G : E4 → E3 → (S6 →L[ℂ] S6)} {C_G : ℝ} (hCG : 0 < C_G)
    (hGζ : ∀ ν, Continuous (fun ζ => G ζ ν))
    (hGν : ∀ ζ, Continuous (fun ν => G ζ ν))
    (hGbd : ∀ ζ ν, ‖G ζ ν‖ ≤ C_G / ((1 + ‖ζ‖) ^ 6 * √(1 + ‖ν‖ ^ 2)))
    (w : L2S) (i : Fin 6) :
    Continuous (fun ζ : E4 => comp i (fourierS6.symm (mulSym4L2 hCG.le hGν hGbd ζ w))) := by
  have heq : (fun ζ : E4 => comp i (fourierS6.symm (mulSym4L2 hCG.le hGν hGbd ζ w))) =
      fun ζ => (𝓕₂).symm (comp i (mulSym4L2 hCG.le hGν hGbd ζ w)) := funext fun ζ =>
    comp_symm_eq i _
  rw [heq]
  refine (𝓕₂).symm.continuous.comp ?_
  rw [continuous_iff_continuousAt]
  intro ζ₀
  rw [Metric.continuousAt_iff]
  intro δ hδ
  have hten : Tendsto (fun ζ => ‖comp i (mulSym4L2 hCG.le hGν hGbd ζ w) -
      comp i (mulSym4L2 hCG.le hGν hGbd ζ₀ w)‖ ^ 2) (𝓝 ζ₀) (𝓝 0) := by
    have hrew : ∀ ζ, ‖comp i (mulSym4L2 hCG.le hGν hGbd ζ w) -
        comp i (mulSym4L2 hCG.le hGν hGbd ζ₀ w)‖ ^ 2 =
        ∫ ν : E3, ‖(G ζ ν ((fourierS6 w : E3 → S6) ν) -
          G ζ₀ ν ((fourierS6 w : E3 → S6) ν)) i‖ ^ 2 := fun ζ => by
      rw [norm_sq_L2]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (comp i (mulSym4L2 hCG.le hGν hGbd ζ w))
          (comp i (mulSym4L2 hCG.le hGν hGbd ζ₀ w)),
        comp_ae i (mulSym4L2 hCG.le hGν hGbd ζ w),
        comp_ae i (mulSym4L2 hCG.le hGν hGbd ζ₀ w),
        mulSym4L2_ae hCG.le hGν hGbd ζ w, mulSym4L2_ae hCG.le hGν hGbd ζ₀ w]
        with ν hsub hc1 hc2 ht1 ht2
      rw [hsub, Pi.sub_apply, hc1, hc2, ht1, ht2]; rfl
    simp_rw [hrew]
    have h0 : (0 : ℝ) = ∫ _ : E3, (0 : ℝ) := by simp
    rw [h0]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun ν => (2 * C_G) ^ 2 * ‖(fourierS6 w : E3 → S6) ν‖ ^ 2)
      (Filter.Eventually.of_forall fun ζ =>
        ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable
          ((aestronglyMeasurable_clm_apply (hGν ζ).aestronglyMeasurable
              (Lp.aestronglyMeasurable (fourierS6 w))).sub
            (aestronglyMeasurable_clm_apply (hGν ζ₀).aestronglyMeasurable
              (Lp.aestronglyMeasurable (fourierS6 w))))).norm.pow 2)
      (Filter.Eventually.of_forall fun ζ => Filter.Eventually.of_forall fun ν => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hb : ∀ z : E4, ‖G z ν‖ ≤ C_G := fun z =>
          (hGbd z ν).trans (div_le_self hCG.le (by
            have h1 : 1 ≤ (1 + ‖z‖) ^ 6 := one_le_pow₀ (by linarith [norm_nonneg z])
            have h2 : 1 ≤ √(1 + ‖ν‖ ^ 2) :=
              Real.one_le_sqrt.2 (by linarith [sq_nonneg ‖ν‖])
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
                gcongr
                · exact hb ζ
                · exact hb ζ₀
            _ = 2 * C_G * ‖(fourierS6 w : E3 → S6) ν‖ := by ring
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hsub_le 2)
      ((Lp.memLp (fourierS6 w)).norm.integrable_sq.const_mul _)
      (Filter.Eventually.of_forall fun ν => by
        have hc : Continuous (fun ζ : E4 =>
            G ζ ν ((fourierS6 w : E3 → S6) ν) - G ζ₀ ν ((fourierS6 w : E3 → S6) ν)) :=
          ((hGζ ν).clm_apply continuous_const).sub continuous_const
        have h0' : ‖(G ζ₀ ν ((fourierS6 w : E3 → S6) ν) -
            G ζ₀ ν ((fourierS6 w : E3 → S6) ν)) i‖ ^ 2 = 0 := by simp
        rw [← h0']
        exact ((Continuous.comp
          (EuclideanSpace.proj (𝕜 := ℂ) i).continuous hc).norm.pow 2).continuousAt)
  have hsq_ev := (Metric.tendsto_nhds.1 hten) (δ ^ 2) (sq_pos_of_pos hδ)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hsq_ev
  refine ⟨r, hr, fun ζ hζ => ?_⟩
  have h1 := hball hζ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (comp i (mulSym4L2 hCG.le hGν hGbd ζ w) -
    comp i (mulSym4L2 hCG.le hGν hGbd ζ₀ w))]

private lemma varScale_Fint_continuous
    {G : E4 → E3 → (S6 →L[ℂ] S6)} {C_G M4 x R : ℝ} (hCG : 0 < C_G)
    (hGζ : ∀ ν, Continuous (fun ζ => G ζ ν))
    (hGν : ∀ ζ, Continuous (fun ν => G ζ ν))
    (hGbd : ∀ ζ ν, ‖G ζ ν‖ ≤ C_G / ((1 + ‖ζ‖) ^ 6 * √(1 + ‖ν‖ ^ 2)))
    (hM4 : 0 ≤ M4) (hx : 0 < x) (hR : 1 ≤ R)
    {φ : E3 → ℝ} (hφ0 : ∀ Z, |φ Z| ≤ 1)
    {γ4 : E3 → E4} (hγ4_0 : ∀ Z, φ Z ≠ 0 → ‖γ4 Z‖ ≤ M4 * x * R)
    {m : E4 → E3 → ℂ}
    (hm_def : ∀ ζ Z, m ζ Z =
      (φ Z : ℂ) * (Complex.exp ((2 * π * inner ℝ (γ4 Z) ζ : ℝ) * Complex.I) - 1))
    (hm_c1 : ∀ ζ, ContDiff ℝ 1 (m ζ))
    (hm0 : ∀ ζ Z, ‖m ζ Z‖ ≤ 2 * π * ‖ζ‖ * M4 * x * R)
    (w : L2S) (i : Fin 6) :
    Continuous (fun ζ : E4 =>
      mulOpC (hm_c1 ζ).continuous.measurable (hm0 ζ)
        (comp i (fourierS6.symm (mulSym4L2 hCG.le hGν hGbd ζ w)))) := by
  let h_ζ : E4 → L2S := fun ζ => fourierS6.symm (mulSym4L2 hCG.le hGν hGbd ζ w)
  let F_int : E4 → L2 := fun ζ => mulOpC (hm_c1 ζ).continuous.measurable (hm0 ζ) (comp i (h_ζ ζ))
  change Continuous F_int
  have hcont_h : Continuous (fun ζ : E4 => comp i (h_ζ ζ)) :=
    varScale_h_zeta_continuous hCG hGζ hGν hGbd w i
  rw [continuous_iff_continuousAt]
  intro ζ₀
  rw [Metric.continuousAt_iff]
  intro δ hδ
  have hsplit : ∀ ζ : E4, ‖F_int ζ - F_int ζ₀‖ ≤
      2 * π * M4 * x * R * ‖ζ - ζ₀‖ * ‖comp i (h_ζ ζ₀)‖ +
      2 * π * ‖ζ‖ * M4 * x * R * ‖comp i (h_ζ ζ) - comp i (h_ζ ζ₀)‖ := by
    intro ζ
    have htri : F_int ζ - F_int ζ₀ =
        mulOpC (hm_c1 ζ).continuous.measurable (hm0 ζ) (comp i (h_ζ ζ) - comp i (h_ζ ζ₀)) +
        (mulOpC (hm_c1 ζ).continuous.measurable (hm0 ζ) (comp i (h_ζ ζ₀)) -
          mulOpC (hm_c1 ζ₀).continuous.measurable (hm0 ζ₀) (comp i (h_ζ ζ₀))) := by
      rw [map_sub]; abel
    rw [htri]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖mulOpC (hm_c1 ζ).continuous.measurable (hm0 ζ)
        (comp i (h_ζ ζ) - comp i (h_ζ ζ₀))‖ ≤
        2 * π * ‖ζ‖ * M4 * x * R * ‖comp i (h_ζ ζ) - comp i (h_ζ ζ₀)‖ :=
      norm_mulOpC_le _ _ _
    have h2 : ‖mulOpC (hm_c1 ζ).continuous.measurable (hm0 ζ) (comp i (h_ζ ζ₀)) -
        mulOpC (hm_c1 ζ₀).continuous.measurable (hm0 ζ₀) (comp i (h_ζ ζ₀))‖ ≤
        2 * π * M4 * x * R * ‖ζ - ζ₀‖ * ‖comp i (h_ζ ζ₀)‖ := by
      have hsub_eq : mulOpC (hm_c1 ζ).continuous.measurable (hm0 ζ) (comp i (h_ζ ζ₀)) -
          mulOpC (hm_c1 ζ₀).continuous.measurable (hm0 ζ₀) (comp i (h_ζ ζ₀)) =
          mulOpC ((hm_c1 ζ).continuous.sub (hm_c1 ζ₀).continuous).measurable
            (M := 2 * π * M4 * x * R * ‖ζ - ζ₀‖)
            (fun Z => by
              simp only [Pi.sub_apply]
              by_cases hφZ : φ Z = 0
              · rw [hm_def, hm_def, hφZ]
                simp only [Complex.ofReal_zero, Complex.ofReal_mul, Complex.ofReal_ofNat,
                  zero_mul, sub_self, norm_zero]
                positivity
              · have hdiff : m ζ Z - m ζ₀ Z =
                    (φ Z : ℂ) * Complex.exp ((2 * π * inner ℝ (γ4 Z) ζ₀ : ℝ) * Complex.I) *
                    (Complex.exp ((2 * π * inner ℝ (γ4 Z) (ζ - ζ₀) : ℝ) * Complex.I) - 1) := by
                  rw [hm_def, hm_def, inner_sub_right, mul_sub (2 * π), Complex.ofReal_sub,
                    sub_mul _ _ Complex.I, Complex.exp_sub]
                  have hne : Complex.exp ((2 * π * inner ℝ (γ4 Z) ζ₀ : ℝ) * Complex.I) ≠ 0 :=
                    Complex.exp_ne_zero _
                  field_simp [hne]; ring
                rw [hdiff, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                  Complex.norm_exp_ofReal_mul_I, mul_one]
                have hexp := norm_exp_ofReal_mul_I_sub_one_le (2 * π * inner ℝ (γ4 Z) (ζ - ζ₀))
                have hlip : |2 * π * inner ℝ (γ4 Z) (ζ - ζ₀)| ≤
                    2 * π * (M4 * x * R) * ‖ζ - ζ₀‖ := by
                  rw [abs_mul, abs_of_pos (by positivity)]
                  calc 2 * π * |inner ℝ (γ4 Z) (ζ - ζ₀)|
                      ≤ 2 * π * (‖γ4 Z‖ * ‖ζ - ζ₀‖) := by gcongr; exact abs_real_inner_le_norm _ _
                    _ ≤ 2 * π * ((M4 * x * R) * ‖ζ - ζ₀‖) := by gcongr; exact hγ4_0 Z hφZ
                    _ = 2 * π * (M4 * x * R) * ‖ζ - ζ₀‖ := by ring
                calc |φ Z| * ‖Complex.exp ((2 * π * inner ℝ (γ4 Z) (ζ - ζ₀) : ℝ) * Complex.I) - 1‖
                    ≤ 1 * (2 * π * (M4 * x * R) * ‖ζ - ζ₀‖) :=
                      mul_le_mul (hφ0 Z) (hexp.trans hlip) (norm_nonneg _) zero_le_one
                  _ = 2 * π * M4 * x * R * ‖ζ - ζ₀‖ := by ring)
            (comp i (h_ζ ζ₀)) := by
        refine Lp.ext ?_
        filter_upwards [Lp.coeFn_sub
            (mulOpC (hm_c1 ζ).continuous.measurable (hm0 ζ) (comp i (h_ζ ζ₀)))
            (mulOpC (hm_c1 ζ₀).continuous.measurable (hm0 ζ₀) (comp i (h_ζ ζ₀))),
          mulOpC_ae (hm_c1 ζ).continuous.measurable (hm0 ζ) (comp i (h_ζ ζ₀)),
          mulOpC_ae (hm_c1 ζ₀).continuous.measurable (hm0 ζ₀) (comp i (h_ζ ζ₀)),
          mulOpC_ae ((hm_c1 ζ).continuous.sub (hm_c1 ζ₀).continuous).measurable _
            (comp i (h_ζ ζ₀))]
          with Z hs h1' h2' h3'
        rw [hs, Pi.sub_apply, h1', h2', h3', Pi.sub_apply, sub_mul]
      rw [hsub_eq]; exact norm_mulOpC_le _ _ _
    linarith
  set A1 : ℝ := 2 * π * M4 * x * R * ‖comp i (h_ζ ζ₀)‖ + 1
  set A2 : ℝ := 2 * π * (‖ζ₀‖ + 1) * M4 * x * R + 1
  obtain ⟨r2, hr2, hball2⟩ :=
    Metric.continuousAt_iff.1 hcont_h.continuousAt (δ / (2 * A2)) (by positivity)
  set r := min (min 1 r2) (δ / (2 * A1))
  refine ⟨r, lt_min (lt_min one_pos hr2) (by positivity), fun ζ hζ => ?_⟩
  rw [dist_eq_norm] at hζ ⊢
  have h1 : ‖ζ - ζ₀‖ < 1 := hζ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : ‖ζ - ζ₀‖ < r2 := hζ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : ‖ζ - ζ₀‖ < δ / (2 * A1) := hζ.trans_le (min_le_right _ _)
  have hζ_le : ‖ζ‖ ≤ ‖ζ₀‖ + 1 := by have := norm_sub_norm_le ζ ζ₀; linarith
  have hd_h : ‖comp i (h_ζ ζ) - comp i (h_ζ ζ₀)‖ < δ / (2 * A2) := by
    simpa [dist_eq_norm] using hball2 (by simpa [dist_eq_norm] using h2)
  have ht1 : 2 * π * M4 * x * R * ‖ζ - ζ₀‖ * ‖comp i (h_ζ ζ₀)‖ < δ / 2 := by
    have : 2 * π * M4 * x * R * ‖ζ - ζ₀‖ * ‖comp i (h_ζ ζ₀)‖ ≤ A1 * ‖ζ - ζ₀‖ := by
      dsimp only [A1]; nlinarith [norm_nonneg (ζ - ζ₀)]
    have hlt : A1 * ‖ζ - ζ₀‖ < A1 * (δ / (2 * A1)) := mul_lt_mul_of_pos_left h3 (by positivity)
    have heq : A1 * (δ / (2 * A1)) = δ / 2 := by field_simp [(by positivity : A1 ≠ 0)]
    linarith
  have ht2 : 2 * π * ‖ζ‖ * M4 * x * R * ‖comp i (h_ζ ζ) - comp i (h_ζ ζ₀)‖ < δ / 2 := by
    have hle : 2 * π * ‖ζ‖ * M4 * x * R ≤ A2 := by
      dsimp only [A2]; nlinarith [show (0 : ℝ) ≤ 2 * π * M4 * x * R by positivity]
    have : 2 * π * ‖ζ‖ * M4 * x * R * ‖comp i (h_ζ ζ) - comp i (h_ζ ζ₀)‖ ≤
        A2 * ‖comp i (h_ζ ζ) - comp i (h_ζ ζ₀)‖ :=
      mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    have hlt : A2 * ‖comp i (h_ζ ζ) - comp i (h_ζ ζ₀)‖ < A2 * (δ / (2 * A2)) :=
      mul_lt_mul_of_pos_left hd_h (by positivity)
    have heq : A2 * (δ / (2 * A2)) = δ / 2 := by field_simp [(by positivity : A2 ≠ 0)]
    linarith
  linarith [hsplit ζ]

private lemma varScale_pt_Z_eval
    {F κ_min κ_max ε q R x M4 C_G : ℝ} (hF : 1 ≤ F) (hκmin : 0 < κ_min)
    (hκle : κ_min ≤ κ_max) (hε : 0 < ε) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hR : 1 ≤ R) (hx : 0 < x) (hM4 : 0 ≤ M4) (hCG : 0 < C_G)
    {α₀ : E3}
    (hα₀ : ∀ θ, κ_min ≤ bendForm (α₀ 0) (α₀ 1) (α₀ 2) (Real.cos θ) (Real.sin θ) ∧
      bendForm (α₀ 0) (α₀ 1) (α₀ 2) (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {φ : E3 → ℝ} {β : E3 → E3} {t : E3 → ℝ}
    (hsmall' : ∀ Z, φ Z ≠ 0 →
      ‖(WithLp.toLp 2 ![β Z 0, β Z 1, β Z 2, t Z] : E4)‖ ≤ min (κ_min / 20) (1 / 12))
    {CS cS : Fin 6 → Fin 6 → ℝ}
    (hSch : ∀ i j : Fin 6, SchurKernel (varScaleKernel F q ε α₀ φ β t i j)
      (fun Δ => CS i j * decayProf (cS i j) 2 Δ))
    {G : E4 → E3 → (S6 →L[ℂ] S6)}
    (hGjoint : Continuous (Function.uncurry G))
    (hGζ : ∀ ν, Continuous (fun ζ => G ζ ν))
    (hGbd : ∀ ζ ν, ‖G ζ ν‖ ≤ C_G / ((1 + ‖ζ‖) ^ 6 * √(1 + ‖ν‖ ^ 2)))
    (hGexp : ∀ (s : E4) (ν : E3), ‖s‖ ≤ min (κ_min / 20) (1 / 12) →
      scaleCutSymCLM F q (α₀ 0 + s 0) (α₀ 1 + s 1) (α₀ 2 + s 2) (s 3) ε ν -
        cutSymCLM F (α₀ 0) (α₀ 1) (α₀ 2) ε ν =
      ∫ ζ : E4, (Complex.exp ((2 * π * inner ℝ s ζ : ℝ) * Complex.I) - 1) • G ζ ν)
    {m : E4 → E3 → ℂ}
    (hm_def : ∀ ζ Z, m ζ Z =
      (φ Z : ℂ) * (Complex.exp ((2 * π * inner ℝ
        (WithLp.toLp 2 ![β Z 0, β Z 1, β Z 2, t Z] : E4) ζ : ℝ) * Complex.I) - 1))
    (hm0 : ∀ ζ Z, ‖m ζ Z‖ ≤ 2 * π * ‖ζ‖ * M4 * x * R)
    (ψ : 𝓢(E3, S6)) (hψ_f_int : Integrable (𝓕 (ψ : E3 → S6)))
    (i : Fin 6) (Z : E3) :
    ∫ ζ : E4, (m ζ Z * ∫ ν : E3, Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) *
        (G ζ ν (𝓕 (ψ : E3 → S6) ν)) i) =
      (φ Z : ℂ) * (∑ j : Fin 6, ∫ W : E3,
          ((scaleCutKernel F q (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2)
              (t Z) ε i j (W - Z) : ℝ) : ℂ) * (ψ W) j) -
      (φ Z : ℂ) * ∫ ν : E3, Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) *
          (cutSymCLM F (α₀ 0) (α₀ 1) (α₀ 2) ε ν (𝓕 (ψ : E3 → S6) ν)) i := by
  let γ4Z : E4 := WithLp.toLp 2 ![β Z 0, β Z 1, β Z 2, t Z]
  by_cases hφZ : φ Z = 0
  · simp [hm_def, hφZ]
  · have hsmallZ : ‖γ4Z‖ ≤ min (κ_min / 20) (1 / 12) := hsmall' Z hφZ
    have hjoint_ζν : Integrable (fun p : E4 × E3 =>
        m p.1 Z * (Complex.exp ((2 * π * inner ℝ Z p.2 : ℝ) * Complex.I) *
          (G p.1 p.2 (𝓕 (ψ : E3 → S6) p.2)) i)) (volume.prod volume) := by
      have hdom : Integrable (fun p : E4 × E3 =>
          ((2 * π * M4 * x * R * C_G) * (‖p.1‖ / (1 + ‖p.1‖) ^ 6)) *
            ‖𝓕 (ψ : E3 → S6) p.2‖) (volume.prod volume) :=
        (integrable_norm_div_one_add_pow6.const_mul _).mul_prod hψ_f_int.norm
      refine hdom.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
      · have hc1 : Continuous (fun ζ : E4 => m ζ Z) := by
          have heq : (fun ζ : E4 => m ζ Z) = fun ζ =>
              (φ Z : ℂ) * (Complex.exp ((2 * π * inner ℝ γ4Z ζ : ℝ) * Complex.I) - 1) :=
            funext fun ζ => hm_def ζ Z
          rw [heq]
          exact continuous_const.mul ((Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (continuous_const.mul
              (continuous_const.inner continuous_id))).mul
              continuous_const)).sub continuous_const)
        have hc2 : Continuous (fun p : E4 × E3 =>
            Complex.exp ((2 * π * inner ℝ Z p.2 : ℝ) * Complex.I)) := by fun_prop
        have hG_meas : AEStronglyMeasurable
            (fun p : E4 × E3 => (G p.1 p.2 (𝓕 (ψ : E3 → S6) p.2)) i) (volume.prod volume) :=
          (EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable
            (aestronglyMeasurable_clm_apply hGjoint.aestronglyMeasurable
              (hψ_f_int.aestronglyMeasurable.comp_quasiMeasurePreserving
                Measure.quasiMeasurePreserving_snd))
        exact ((hc1.comp continuous_fst).aestronglyMeasurable.mul
          (hc2.aestronglyMeasurable.mul hG_meas))
      · rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        have h1 := hm0 p.1 Z
        have h2 : ‖(G p.1 p.2 (𝓕 (ψ : E3 → S6) p.2)) i‖ ≤
            (C_G / (1 + ‖p.1‖) ^ 6) * ‖𝓕 (ψ : E3 → S6) p.2‖ :=
          calc _ ≤ ‖G p.1 p.2 (𝓕 (ψ : E3 → S6) p.2)‖ := PiLp.norm_apply_le _ i
            _ ≤ ‖G p.1 p.2‖ * ‖𝓕 (ψ : E3 → S6) p.2‖ := (G p.1 p.2).le_opNorm _
            _ ≤ (C_G / (1 + ‖p.1‖) ^ 6) * ‖𝓕 (ψ : E3 → S6) p.2‖ :=
                mul_le_mul_of_nonneg_right
                  ((hGbd p.1 p.2).trans (div_mul_sqrt_le hCG.le (by positivity)))
                  (norm_nonneg _)
        calc ‖m p.1 Z‖ * ‖(G p.1 p.2 (𝓕 (ψ : E3 → S6) p.2)) i‖
            ≤ (2 * π * ‖p.1‖ * M4 * x * R) *
                ((C_G / (1 + ‖p.1‖) ^ 6) * ‖𝓕 (ψ : E3 → S6) p.2‖) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = ((2 * π * M4 * x * R * C_G) * (‖p.1‖ / (1 + ‖p.1‖) ^ 6)) *
                ‖𝓕 (ψ : E3 → S6) p.2‖ := by ring
    have hswap : ∫ ζ : E4, (m ζ Z * ∫ ν : E3,
          Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) *
            (G ζ ν (𝓕 (ψ : E3 → S6) ν)) i) =
        ∫ ν : E3, Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) *
          ((φ Z : ℂ) * ((scaleCutSymCLM F q (α₀ 0 + β Z 0) (α₀ 1 + β Z 1)
              (α₀ 2 + β Z 2) (t Z) ε ν - cutSymCLM F (α₀ 0) (α₀ 1) (α₀ 2) ε ν)
            (𝓕 (ψ : E3 → S6) ν)) i) := by
      have h1 : ∫ ζ : E4, (m ζ Z * ∫ ν : E3,
            Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) *
              (G ζ ν (𝓕 (ψ : E3 → S6) ν)) i) =
          ∫ ζ : E4, ∫ ν : E3, m ζ Z * (Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) *
            (G ζ ν (𝓕 (ψ : E3 → S6) ν)) i) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
        dsimp only; rw [integral_const_mul]
      rw [h1, ← integral_prod _ hjoint_ζν, integral_prod_symm _ hjoint_ζν]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ν => ?_)
      dsimp only
      have hfact : ∫ ζ : E4, m ζ Z * (Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) *
          (G ζ ν (𝓕 (ψ : E3 → S6) ν)) i) =
          Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) * ((φ Z : ℂ) *
            ∫ ζ : E4, (Complex.exp ((2 * π * inner ℝ γ4Z ζ : ℝ) * Complex.I) - 1) *
              (G ζ ν (𝓕 (ψ : E3 → S6) ν)) i) := by
        rw [← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
        dsimp only; rw [hm_def]; ring
      rw [hfact]; congr 2
      have hexp_ν := hGexp γ4Z ν hsmallZ
      have hγ_coords : α₀ 0 + γ4Z 0 = α₀ 0 + β Z 0 ∧ α₀ 1 + γ4Z 1 = α₀ 1 + β Z 1 ∧
          α₀ 2 + γ4Z 2 = α₀ 2 + β Z 2 ∧ γ4Z 3 = t Z :=
        ⟨by simp [γ4Z], by simp [γ4Z], by simp [γ4Z], by simp [γ4Z]⟩
      rw [hγ_coords.1, hγ_coords.2.1, hγ_coords.2.2.1, hγ_coords.2.2.2] at hexp_ν
      rw [hexp_ν]
      let ev : (S6 →L[ℂ] S6) →L[ℂ] ℂ :=
        (EuclideanSpace.proj (𝕜 := ℂ) i).comp
          (ContinuousLinearMap.apply ℂ S6 (𝓕 (ψ : E3 → S6) ν))
      have hGint_ν : Integrable (fun ζ : E4 =>
          (Complex.exp ((2 * π * inner ℝ γ4Z ζ : ℝ) * Complex.I) - 1) • G ζ ν) := by
        refine (integrable_inv_one_add_pow6.const_mul (2 * C_G)).mono'
          ((by fun_prop : Continuous fun ζ : E4 =>
            Complex.exp ((2 * π * inner ℝ γ4Z ζ : ℝ) * Complex.I) - 1).aestronglyMeasurable.smul
            (hGζ ν).aestronglyMeasurable) (Filter.Eventually.of_forall fun ζ => by
              rw [norm_smul]
              have h1' : ‖Complex.exp ((2 * π * inner ℝ γ4Z ζ : ℝ) * Complex.I) - 1‖ ≤ 2 :=
                (norm_sub_le _ _).trans (by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)
              have h2' : ‖G ζ ν‖ ≤ C_G / (1 + ‖ζ‖) ^ 6 :=
                (hGbd ζ ν).trans (div_mul_sqrt_le hCG.le (by positivity))
              calc _ ≤ 2 * (C_G / (1 + ‖ζ‖) ^ 6) := mul_le_mul h1' h2' (norm_nonneg _) (by norm_num)
                _ = 2 * C_G * (1 / (1 + ‖ζ‖) ^ 6) := by ring)
      simpa [ev, smul_eq_mul] using (ev.integral_comp_comm hGint_ν)
    rw [hswap]
    obtain ⟨htZ, hbendZ⟩ := bendForm_add_small_bounds hκle hα₀ hsmallZ
    have hns : ∀ w : S6, ‖w‖ ^ 2 = ScatteringTensorSymbol3D.normSq6 (fun k => w k) := fun w => by
      rw [EuclideanSpace.norm_sq_eq]; unfold ScatteringTensorSymbol3D.normSq6
      simp [Fin.sum_univ_six]
    have hsym_bd_sc : ∃ B : ℝ, 0 < B ∧ ∀ ν : E3,
        ‖scaleCutSymCLM F q (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2) (t Z) ε ν‖ ≤ B := by
      obtain ⟨C, hC, hCb⟩ := ScatCutSymbolCoercive3D.cutNormalOpSym_upper_bound
        (κ_max := 2 * κ_max) hF (half_pos hκmin) (by linarith) hε
      refine ⟨C, hC, fun ν => ContinuousLinearMap.opNorm_le_bound _ hC.le fun v => ?_⟩
      unfold scaleCutSymCLM
      set ν' : E3 := WithLp.toLp 2
        ![ν 0 / gamma0 q (t Z), ν 1 / gamma1 q (t Z), ν 2 / gamma1 q (t Z)]
      have h1 := hCb (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2)
        (2 * π * (ν 0 / gamma0 q (t Z))) (2 * π * (ν 1 / gamma1 q (t Z)))
        (2 * π * (ν 2 / gamma1 q (t Z))) hbendZ (fun k => v k)
      have hden : 1 ≤ √(zetaSq F ν') :=
        Real.one_le_sqrt.2 (by nlinarith [sq_le_zetaSq F ν', hF])
      have hdiv : C / √(zetaSq F ν') ≤ C := div_le_self hC.le hden
      have hsq : ‖cutSymCLM F (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2) ε ν' v‖ ^ 2 ≤
          (C * ‖v‖) ^ 2 := by
        rw [hns, mul_pow, hns]
        calc ScatteringTensorSymbol3D.normSq6
              (fun k => (cutSymCLM F (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2) ε ν' v) k)
            ≤ (C / √(zetaSq F ν')) ^ 2 * ScatteringTensorSymbol3D.normSq6 (fun k => v k) := by
              simpa [cutSymCLM, zetaSq, ν'] using h1
          _ ≤ C ^ 2 * ScatteringTensorSymbol3D.normSq6 (fun k => v k) :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (div_nonneg hC.le (Real.sqrt_nonneg _)) hdiv 2)
                (by unfold ScatteringTensorSymbol3D.normSq6; positivity)
      nlinarith [norm_nonneg (cutSymCLM F (α₀ 0 + β Z 0) (α₀ 1 + β Z 1)
        (α₀ 2 + β Z 2) ε ν' v), show 0 ≤ C * ‖v‖ by positivity]
    obtain ⟨Bsc, hBsc, hBsc_bd⟩ := hsym_bd_sc
    have hsym_bd_0 : ∃ B : ℝ, 0 < B ∧ ∀ ν : E3, ‖cutSymCLM F (α₀ 0) (α₀ 1) (α₀ 2) ε ν‖ ≤ B := by
      obtain ⟨C, hC, hCb⟩ := ScatCutSymbolCoercive3D.cutNormalOpSym_upper_bound hF hκmin hκle hε
      refine ⟨C, hC, fun ν => ContinuousLinearMap.opNorm_le_bound _ hC.le fun v => ?_⟩
      have h1 := hCb (α₀ 0) (α₀ 1) (α₀ 2)
        (2 * π * ν 0) (2 * π * ν 1) (2 * π * ν 2) hα₀ (fun k => v k)
      have hden : 1 ≤ √(zetaSq F ν) :=
        Real.one_le_sqrt.2 (by nlinarith [sq_le_zetaSq F ν, hF])
      have hdiv : C / √(zetaSq F ν) ≤ C := div_le_self hC.le hden
      have hsq : ‖cutSymCLM F (α₀ 0) (α₀ 1) (α₀ 2) ε ν v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
        rw [hns, mul_pow, hns]
        calc ScatteringTensorSymbol3D.normSq6 (fun k => (cutSymCLM F (α₀ 0) (α₀ 1) (α₀ 2) ε ν v) k)
            ≤ (C / √(zetaSq F ν)) ^ 2 * ScatteringTensorSymbol3D.normSq6 (fun k => v k) := by
              simpa [cutSymCLM, zetaSq] using h1
          _ ≤ C ^ 2 * ScatteringTensorSymbol3D.normSq6 (fun k => v k) :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (div_nonneg hC.le (Real.sqrt_nonneg _)) hdiv 2)
                (by unfold ScatteringTensorSymbol3D.normSq6; positivity)
      nlinarith [norm_nonneg (cutSymCLM F (α₀ 0) (α₀ 1) (α₀ 2) ε ν v),
        show 0 ≤ C * ‖v‖ by positivity]
    obtain ⟨B0, hB0, hB0_bd⟩ := hsym_bd_0
    have hI1 : Integrable (fun ν : E3 =>
        Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) *
          (scaleCutSymCLM F q (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2) (t Z) ε ν
            (𝓕 (ψ : E3 → S6) ν)) i) := by
      have hc_sc : Continuous (fun ν : E3 =>
          scaleCutSymCLM F q (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2) (t Z) ε ν) :=
        continuous_scaleCutSymCLM_nu hF hκmin hε hbendZ
      refine (hψ_f_int.norm.const_mul Bsc).mono'
        ((continuous_exp_inner_right (2 * π) Z).aestronglyMeasurable.mul
          ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable
            (aestronglyMeasurable_clm_apply hc_sc.aestronglyMeasurable
              hψ_f_int.aestronglyMeasurable)))
        (Filter.Eventually.of_forall fun ν => by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
          exact (PiLp.norm_apply_le _ i).trans (((scaleCutSymCLM _ _ _ _ _ _ _ _).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hBsc_bd ν) (norm_nonneg _))))
    have hI2 : Integrable (fun ν : E3 =>
        Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) *
          (cutSymCLM F (α₀ 0) (α₀ 1) (α₀ 2) ε ν (𝓕 (ψ : E3 → S6) ν)) i) := by
      have hc0 := ScatCutOpL23D.continuous_cutSymCLM hF hκmin hε hα₀
      refine (hψ_f_int.norm.const_mul B0).mono'
        ((continuous_exp_inner_right (2 * π) Z).aestronglyMeasurable.mul
          ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable
            (aestronglyMeasurable_clm_apply hc0.aestronglyMeasurable
              hψ_f_int.aestronglyMeasurable)))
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
      simp only [sub_apply, PiLp.sub_apply]; ring
    rw [hsplit_I]; congr 2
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
    simp_rw [hsum_ν]
    have hint_j : ∀ j : Fin 6, Integrable (fun p : E3 × E3 =>
        ((scaleCutKernel F q (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2)
          (t Z) ε i j p.2 : ℝ) : ℂ) *
        (Complex.exp ((2 * π * inner ℝ (Z + p.2) p.1 : ℝ) * Complex.I) *
          (𝓕 (ψ : E3 → S6) p.1) j)) (volume.prod volume) := by
      intro j
      have hK_int : Integrable (fun Δ : E3 =>
          scaleCutKernel F q (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2) (t Z) ε i j Δ) := by
        have hsch := (hSch i j).int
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
          ((continuous_exp_inner_prod (2 * π) Z).aestronglyMeasurable.mul
            ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp_aestronglyMeasurable
              (hψ_f_int.aestronglyMeasurable.comp_quasiMeasurePreserving
                Measure.quasiMeasurePreserving_fst))))
      · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, one_mul]
        exact (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ j) (norm_nonneg _)).trans_eq
          (mul_comm _ _)
    have hint_sum : ∀ j : Fin 6, Integrable (fun ν : E3 =>
        Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) *
          (scatCutMatSym F (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2)
            (chiScaleRadius F) (chiScale F) (fun μ => psiCut ε μ ^ 2)
            (2 * π * (ν 0 / gamma0 q (t Z))) (2 * π * (ν 1 / gamma1 q (t Z)))
            (2 * π * (ν 2 / gamma1 q (t Z))) i j * (𝓕 (ψ : E3 → S6) ν) j)) := by
      intro j
      refine (hint_j j).integral_prod_left.congr (Filter.Eventually.of_forall fun ν => ?_)
      dsimp only
      rw [← fourier_scaleCutKernel hF (half_pos hκmin) hε hq0 hq1 htZ hbendZ i j ν]
      rw [← integral_mul_const, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun Δ => ?_)
      dsimp only
      rw [Real.fourierChar_apply, inner_add_left, mul_add, Complex.ofReal_add, add_mul,
        Complex.exp_add]
      ring
    rw [integral_finsetSum _ fun j _ => hint_sum j]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hstep : ∫ ν : E3, Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) *
        (scatCutMatSym F (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2)
          (chiScaleRadius F) (chiScale F) (fun μ => psiCut ε μ ^ 2)
          (2 * π * (ν 0 / gamma0 q (t Z))) (2 * π * (ν 1 / gamma1 q (t Z)))
          (2 * π * (ν 2 / gamma1 q (t Z))) i j * (𝓕 (ψ : E3 → S6) ν) j) =
        ∫ ν : E3, ∫ Δ : E3,
          ((scaleCutKernel F q (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2)
            (t Z) ε i j Δ : ℝ) : ℂ) *
          (Complex.exp ((2 * π * inner ℝ (Z + Δ) ν : ℝ) * Complex.I) *
            (𝓕 (ψ : E3 → S6) ν) j) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ν => ?_)
      dsimp only
      rw [← fourier_scaleCutKernel hF (half_pos hκmin) hε hq0 hq1 htZ hbendZ i j ν,
        ← integral_mul_const, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun Δ => ?_)
      dsimp only
      rw [Real.fourierChar_apply, inner_add_left, mul_add, Complex.ofReal_add, add_mul,
        Complex.exp_add]
      ring
    rw [hstep, ← integral_prod _ (hint_j j), integral_prod_symm _ (hint_j j)]
    have hinv_ψ : ∀ Δ : E3,
        ∫ ν : E3, ((scaleCutKernel F q (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2)
            (t Z) ε i j Δ : ℝ) : ℂ) *
          (Complex.exp ((2 * π * inner ℝ (Z + Δ) ν : ℝ) * Complex.I) * (𝓕 (ψ : E3 → S6) ν) j) =
        ((scaleCutKernel F q (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2)
          (t Z) ε i j Δ : ℝ) : ℂ) * (ψ (Z + Δ)) j := fun Δ => by
      have hinv := ψ.integrable.fourierInv_fourier_eq hψ_f_int
        (ψ.continuous.continuousAt (x := Z + Δ))
      rw [Real.fourierInv_eq'] at hinv
      have hinv' : ∫ ν : E3, Complex.exp ((2 * π * inner ℝ (Z + Δ) ν : ℝ) * Complex.I) •
          𝓕 (ψ : E3 → S6) ν = ψ (Z + Δ) := by
        rw [← hinv]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ν => ?_)
        dsimp only; rw [real_inner_comm]
      have hproj := (EuclideanSpace.proj (𝕜 := ℂ) j).integral_comp_comm
        (integrable_exp_smul hψ_f_int (2 * π) (Z + Δ))
      have h1 : (EuclideanSpace.proj (𝕜 := ℂ) j)
          (∫ ν : E3, Complex.exp ((2 * π * inner ℝ (Z + Δ) ν : ℝ) * Complex.I) •
            𝓕 (ψ : E3 → S6) ν) = (ψ (Z + Δ)) j := congrArg (fun v : S6 => v j) hinv'
      have h2 : ∫ ν : E3, Complex.exp ((2 * π * inner ℝ (Z + Δ) ν : ℝ) * Complex.I) *
          (𝓕 (ψ : E3 → S6) ν) j = (ψ (Z + Δ)) j := by
        rw [← hproj.trans h1]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ν => ?_)
        change Complex.exp ((2 * π * inner ℝ (Z + Δ) ν : ℝ) * Complex.I) * (𝓕 (ψ : E3 → S6) ν) j =
          (EuclideanSpace.proj (𝕜 := ℂ) j)
            (Complex.exp ((2 * π * inner ℝ (Z + Δ) ν : ℝ) * Complex.I) • 𝓕 (ψ : E3 → S6) ν)
        rw [map_smul, smul_eq_mul]; rfl
      rw [integral_const_mul, h2]
    simp_rw [hinv_ψ]
    have hshift := MeasureTheory.integral_add_left_eq_self (μ := (volume : Measure E3))
      (f := fun W : E3 =>
        ((scaleCutKernel F q (α₀ 0 + β Z 0) (α₀ 1 + β Z 1) (α₀ 2 + β Z 2)
            (t Z) ε i j (W - Z) : ℝ) : ℂ) * (ψ W) j) Z
    simpa [add_sub_cancel_left] using hshift

private lemma varScale_F_sch_ae {C_G M4 x R : ℝ} (hCG : 0 < C_G)
    {G : E4 → E3 → (S6 →L[ℂ] S6)}
    (hGν : ∀ ζ, Continuous (fun ν => G ζ ν))
    (hGbd : ∀ ζ ν, ‖G ζ ν‖ ≤ C_G / ((1 + ‖ζ‖) ^ 6 * √(1 + ‖ν‖ ^ 2)))
    {m : E4 → E3 → ℂ} (hm_c1 : ∀ ζ, ContDiff ℝ 1 (m ζ))
    (hm0 : ∀ ζ Z, ‖m ζ Z‖ ≤ 2 * π * ‖ζ‖ * M4 * x * R)
    (ψ : 𝓢(E3, S6)) (hψ_f_int : Integrable (𝓕 (ψ : E3 → S6))) (i : Fin 6) (ζ : E4) :
    ∀ᵐ Z : E3,
      (mulOpC (hm_c1 ζ).continuous.measurable (hm0 ζ)
        (comp i (fourierS6.symm (mulSym4L2 hCG.le hGν hGbd ζ (ψ.toLp 2 volume)))) : E3 → ℂ) Z =
      m ζ Z * ∫ ν : E3, Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) *
        (G ζ ν (𝓕 (ψ : E3 → S6) ν)) i := by
  have hmul_eq : (mulSym4L2 hCG.le hGν hGbd ζ (ψ.toLp 2 volume) : E3 → S6) =ᵐ[volume]
      fun ν => G ζ ν (𝓕 (ψ : E3 → S6) ν) := by
    filter_upwards [mulSym4L2_ae hCG.le hGν hGbd ζ (ψ.toLp 2 volume), fourierS6_toLp ψ]
      with ν h1 h2
    rw [h1, h2]
  have hmul_int : Integrable (fun ν : E3 => G ζ ν (𝓕 (ψ : E3 → S6) ν)) :=
    (hψ_f_int.norm.const_mul (C_G / (1 + ‖ζ‖) ^ 6)).mono'
      (aestronglyMeasurable_clm_apply (hGν ζ).aestronglyMeasurable
        hψ_f_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ν => by
        calc ‖G ζ ν (𝓕 (ψ : E3 → S6) ν)‖ ≤ ‖G ζ ν‖ * ‖𝓕 (ψ : E3 → S6) ν‖ := (G ζ ν).le_opNorm _
          _ ≤ (C_G / (1 + ‖ζ‖) ^ 6) * ‖𝓕 (ψ : E3 → S6) ν‖ :=
            mul_le_mul_of_nonneg_right
              ((hGbd ζ ν).trans (div_mul_sqrt_le hCG.le (by positivity)))
              (norm_nonneg _))
  have hinv_ae :
      (fourierS6.symm (mulSym4L2 hCG.le hGν hGbd ζ (ψ.toLp 2 volume)) : E3 → S6) =ᵐ[volume]
      fun Z => ∫ ν : E3, Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) •
        G ζ ν (𝓕 (ψ : E3 → S6) ν) := by
    have h1 := fourierS6_symm_eq_integral_ae (mulSym4L2 hCG.le hGν hGbd ζ (ψ.toLp 2 volume))
      (hmul_int.congr hmul_eq.symm)
    filter_upwards [h1] with Z hZ
    rw [hZ]; refine integral_congr_ae ?_
    filter_upwards [hmul_eq] with ν hν; rw [hν]
  filter_upwards [mulOpC_ae _ _ _,
    comp_ae i (fourierS6.symm (mulSym4L2 hCG.le hGν hGbd ζ (ψ.toLp 2 volume))), hinv_ae]
    with Z h1 h2 h3
  rw [h1, h2, h3]; congr 1
  have hproj := (EuclideanSpace.proj (𝕜 := ℂ) i).integral_comp_comm
    (integrable_exp_smul hmul_int (2 * π) Z)
  simpa [smul_eq_mul] using hproj.symm

private lemma varScale_K_pt_integrable {R x M4 C_G : ℝ} (hCG : 0 < C_G)
    {φ : E3 → ℝ} (hφ : ContDiff ℝ 1 φ)
    {β : E3 → E3} {t : E3 → ℝ}
    (hγ4_c1 : ContDiff ℝ 1 (fun Z => (WithLp.toLp 2 ![β Z 0, β Z 1, β Z 2, t Z] : E4)))
    {G : E4 → E3 → (S6 →L[ℂ] S6)}
    (hGζ : ∀ ν, Continuous (fun ζ => G ζ ν))
    (hGν : ∀ ζ, Continuous (fun ν => G ζ ν))
    (hGbd : ∀ ζ ν, ‖G ζ ν‖ ≤ C_G / ((1 + ‖ζ‖) ^ 6 * √(1 + ‖ν‖ ^ 2)))
    {m : E4 → E3 → ℂ}
    (hm_def : ∀ ζ Z, m ζ Z =
      (φ Z : ℂ) * (Complex.exp ((2 * π * inner ℝ
        (WithLp.toLp 2 ![β Z 0, β Z 1, β Z 2, t Z] : E4) ζ : ℝ) * Complex.I) - 1))
    (hm_c1 : ∀ ζ, ContDiff ℝ 1 (m ζ))
    (hm0 : ∀ ζ Z, ‖m ζ Z‖ ≤ 2 * π * ‖ζ‖ * M4 * x * R)
    (ψ : 𝓢(E3, S6)) (hψ_f_int : Integrable (𝓕 (ψ : E3 → S6))) (i : Fin 6)
    (hF_norm : ∀ ζ : E4,
      ‖mulOpC (hm_c1 ζ).continuous.measurable (hm0 ζ)
        (comp i (fourierS6.symm (mulSym4L2 hCG.le hGν hGbd ζ (ψ.toLp 2 volume))))‖ ≤
        (2 * π * M4 * C_G * x * R * ‖ψ.toLp 2 volume‖) * (‖ζ‖ / (1 + ‖ζ‖) ^ 6))
    (f : L2) :
    Integrable (fun p : E4 × E3 =>
      starRingEnd ℂ ((f : E3 → ℂ) p.2) *
        (m p.1 p.2 * ∫ ν : E3, Complex.exp ((2 * π * inner ℝ p.2 ν : ℝ) * Complex.I) *
          (G p.1 ν (𝓕 (ψ : E3 → S6) ν)) i)) (volume.prod volume) := by
  let γ4 : E3 → E4 := fun Z => WithLp.toLp 2 ![β Z 0, β Z 1, β Z 2, t Z]
  let F_ψ : E4 → L2 := fun ζ =>
    mulOpC (hm_c1 ζ).continuous.measurable (hm0 ζ)
      (comp i (fourierS6.symm (mulSym4L2 hCG.le hGν hGbd ζ (ψ.toLp 2 volume))))
  let K_pt : E4 → E3 → ℂ := fun ζ Z =>
    m ζ Z * ∫ ν : E3, Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) *
      (G ζ ν (𝓕 (ψ : E3 → S6) ν)) i
  have hF_sch : ∀ ζ : E4, ∀ᵐ Z : E3, (F_ψ ζ : E3 → ℂ) Z = K_pt ζ Z :=
    fun ζ => varScale_F_sch_ae hCG hGν hGbd hm_c1 hm0 ψ hψ_f_int i ζ
  have haesm : AEStronglyMeasurable
      (fun p : E4 × E3 => starRingEnd ℂ ((f : E3 → ℂ) p.2) * K_pt p.1 p.2)
      (volume.prod volume) := by
    have hm_m : Continuous (fun p : E4 × E3 => m p.1 p.2) := by
      have heq : (fun p : E4 × E3 => m p.1 p.2) = fun p =>
          (φ p.2 : ℂ) * (Complex.exp ((2 * π * inner ℝ (γ4 p.2) p.1 : ℝ) * Complex.I) - 1) :=
        funext fun p => hm_def p.1 p.2
      rw [heq]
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
        (fun p => ((continuous_exp_inner_right (2 * π) p.2).aestronglyMeasurable.mul
          ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable
            (aestronglyMeasurable_clm_apply (hGν p.1).aestronglyMeasurable
              hψ_f_int.aestronglyMeasurable))))
        (fun p => Filter.Eventually.of_forall fun ν => by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
          have hden1 : 1 ≤ (1 + ‖p.1‖) ^ 6 := one_le_pow₀ (by linarith [norm_nonneg p.1])
          have hden2 : 1 ≤ √(1 + ‖ν‖ ^ 2) :=
            Real.one_le_sqrt.2 (by linarith [sq_nonneg ‖ν‖])
          calc ‖(G p.1 ν (𝓕 (ψ : E3 → S6) ν)) i‖ ≤ ‖G p.1 ν (𝓕 (ψ : E3 → S6) ν)‖ :=
                PiLp.norm_apply_le _ i
            _ ≤ ‖G p.1 ν‖ * ‖𝓕 (ψ : E3 → S6) ν‖ := (G p.1 ν).le_opNorm _
            _ ≤ C_G * ‖𝓕 (ψ : E3 → S6) ν‖ := by
                gcongr
                exact (hGbd p.1 ν).trans (div_le_self hCG.le
                  (one_le_mul_of_one_le_of_one_le hden1 hden2)))
        (hψ_f_int.norm.const_mul C_G)
        (Filter.Eventually.of_forall fun ν =>
          (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp
              (continuous_const.mul (continuous_inner.comp
                (continuous_snd.prodMk continuous_const)))).mul continuous_const)).mul
            ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp
              (((hGζ ν).comp continuous_fst).clm_apply continuous_const)))
    exact ((Complex.continuous_conj.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)).mul (hm_m.mul hm_I).aestronglyMeasurable)
  rw [integrable_prod_iff haesm]
  refine ⟨Filter.Eventually.of_forall fun ζ => ?_, ?_⟩
  · have hfc : MemLp (fun Z : E3 => starRingEnd ℂ ((f : E3 → ℂ) Z)) 2 volume := by
      simpa [Function.comp_def, Complex.conjCLE_apply] using
        Complex.conjCLE.toContinuousLinearMap.comp_memLp f
    exact (hfc.integrable_mul (Lp.memLp (F_ψ ζ))).congr (by
      filter_upwards [hF_sch ζ] with Z hZ
      dsimp only [Pi.mul_apply, K_pt]; rw [hZ])
  · refine (integrable_norm_div_one_add_pow6.const_mul
      (‖f‖ * (2 * π * M4 * C_G * x * R * ‖ψ.toLp 2 volume‖))).mono'
      (haesm.norm.integral_prod_right') (Filter.Eventually.of_forall fun ζ => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hcs : ∫ Z : E3, ‖starRingEnd ℂ ((f : E3 → ℂ) Z) * K_pt ζ Z‖ ≤
        ‖f‖ * ‖F_ψ ζ‖ := by
      have heq_n : ∫ Z : E3, ‖starRingEnd ℂ ((f : E3 → ℂ) Z) * K_pt ζ Z‖ =
          ∫ Z : E3, ‖(f : E3 → ℂ) Z‖ * ‖(F_ψ ζ : E3 → ℂ) Z‖ := by
        refine integral_congr_ae ?_
        filter_upwards [hF_sch ζ] with Z hZ
        rw [hZ, norm_mul, Complex.norm_conj]
      rw [heq_n]
      let g0 := F_ψ ζ
      let fn : Lp ℝ 2 (volume : Measure E3) :=
        (Lp.memLp f).norm.toLp (fun Z => ‖(f : E3 → ℂ) Z‖)
      let gn : Lp ℝ 2 (volume : Measure E3) :=
        (Lp.memLp g0).norm.toLp (fun Z => ‖(g0 : E3 → ℂ) Z‖)
      have hfn : ‖fn‖ = ‖f‖ := by
        rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm]; exact Lp.aestronglyMeasurable f
      have hgn : ‖gn‖ = ‖g0‖ := by
        rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm]; exact Lp.aestronglyMeasurable g0
      have hin : ∫ Z : E3, ‖(f : E3 → ℂ) Z‖ * ‖(g0 : E3 → ℂ) Z‖ = inner ℝ fn gn := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(Lp.memLp f).norm.coeFn_toLp, (Lp.memLp g0).norm.coeFn_toLp]
          with Z h1 h2
        simp [fn, gn, h1, h2, mul_comm]
      rw [hin, ← hfn, ← hgn]
      exact (le_abs_self _).trans (abs_real_inner_le_norm fn gn)
    exact hcs.trans ((mul_le_mul_of_nonneg_left (hF_norm ζ) (norm_nonneg f)).trans_eq (by ring))

private lemma varScale_hv_int_eq
    {F κ_min κ_max ε q R x M4 C_G : ℝ} (hF : 1 ≤ F) (hκmin : 0 < κ_min)
    (hκle : κ_min ≤ κ_max) (hε : 0 < ε) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hR : 1 ≤ R) (hx : 0 < x) (hM4 : 0 ≤ M4) (hCG : 0 < C_G)
    {α₀ : E3}
    (hα₀ : ∀ θ, κ_min ≤ bendForm (α₀ 0) (α₀ 1) (α₀ 2) (Real.cos θ) (Real.sin θ) ∧
      bendForm (α₀ 0) (α₀ 1) (α₀ 2) (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {φ : E3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ0 : ∀ Z, |φ Z| ≤ 1)
    {β : E3 → E3} {t : E3 → ℝ}
    (hγ4_c1 : ContDiff ℝ 1 (fun Z => (WithLp.toLp 2 ![β Z 0, β Z 1, β Z 2, t Z] : E4)))
    (hsmall' : ∀ Z, φ Z ≠ 0 →
      ‖(WithLp.toLp 2 ![β Z 0, β Z 1, β Z 2, t Z] : E4)‖ ≤ min (κ_min / 20) (1 / 12))
    {CS cS : Fin 6 → Fin 6 → ℝ}
    (hSch : ∀ i j : Fin 6, SchurKernel (varScaleKernel F q ε α₀ φ β t i j)
      (fun Δ => CS i j * decayProf (cS i j) 2 Δ))
    {Vop : L2S →L[ℂ] L2S}
    (hVop_ae : ∀ (w : L2S) (i : Fin 6), ∀ᵐ Z : E3,
      ((Vop w : E3 → S6) Z) i =
        ∑ j : Fin 6, ∫ W : E3,
          ((varScaleKernel F q ε α₀ φ β t i j Z W : ℝ) : ℂ) * ((w : E3 → S6) W) j)
    {G : E4 → E3 → (S6 →L[ℂ] S6)}
    (hGjoint : Continuous (Function.uncurry G))
    (hGζ : ∀ ν, Continuous (fun ζ => G ζ ν))
    (hGν : ∀ ζ, Continuous (fun ν => G ζ ν))
    (hGbd : ∀ ζ ν, ‖G ζ ν‖ ≤ C_G / ((1 + ‖ζ‖) ^ 6 * √(1 + ‖ν‖ ^ 2)))
    (hGexp : ∀ (s : E4) (ν : E3), ‖s‖ ≤ min (κ_min / 20) (1 / 12) →
      scaleCutSymCLM F q (α₀ 0 + s 0) (α₀ 1 + s 1) (α₀ 2 + s 2) (s 3) ε ν -
        cutSymCLM F (α₀ 0) (α₀ 1) (α₀ 2) ε ν =
      ∫ ζ : E4, (Complex.exp ((2 * π * inner ℝ s ζ : ℝ) * Complex.I) - 1) • G ζ ν)
    {m : E4 → E3 → ℂ}
    (hm_def : ∀ ζ Z, m ζ Z =
      (φ Z : ℂ) * (Complex.exp ((2 * π * inner ℝ
        (WithLp.toLp 2 ![β Z 0, β Z 1, β Z 2, t Z] : E4) ζ : ℝ) * Complex.I) - 1))
    (hm_c1 : ∀ ζ, ContDiff ℝ 1 (m ζ))
    (hm0 : ∀ ζ Z, ‖m ζ Z‖ ≤ 2 * π * ‖ζ‖ * M4 * x * R)
    (hF_norm : ∀ (u : L2S) (i : Fin 6) (ζ : E4),
      ‖mulOpC (hm_c1 ζ).continuous.measurable (hm0 ζ)
        (comp i (fourierS6.symm (mulSym4L2 hCG.le hGν hGbd ζ u)))‖ ≤
        (2 * π * M4 * C_G * x * R * ‖u‖) * (‖ζ‖ / (1 + ‖ζ‖) ^ 6))
    (hF_int : ∀ (u : L2S) (i : Fin 6), Integrable fun ζ : E4 =>
      mulOpC (hm_c1 ζ).continuous.measurable (hm0 ζ)
        (comp i (fourierS6.symm (mulSym4L2 hCG.le hGν hGbd ζ u))))
    (w : L2S) (i : Fin 6) :
    comp i (Vop w - cutL φ hφ hφ0 (cutNormalOpL2 hF hκmin hκle hε hα₀ w)) =
      ∫ ζ : E4, mulOpC (hm_c1 ζ).continuous.measurable (hm0 ζ)
        (comp i (fourierS6.symm (mulSym4L2 hCG.le hGν hGbd ζ w))) := by
  let h_ζ : L2S → E4 → L2S := fun u ζ => fourierS6.symm (mulSym4L2 hCG.le hGν hGbd ζ u)
  let F_int : L2S → E4 → L2 := fun u ζ =>
    mulOpC (hm_c1 ζ).continuous.measurable (hm0 ζ) (comp i (h_ζ u ζ))
  set Ncut := cutNormalOpL2 hF hκmin hκle hε hα₀
  set I_ζ := ∫ ζ : E4, ‖ζ‖ / (1 + ‖ζ‖) ^ 6
  let LHS : L2S →L[ℂ] L2 := (compCLM i).comp (Vop - (cutL φ hφ hφ0).comp Ncut)
  let RHS : L2S →L[ℂ] L2 :=
    LinearMap.mkContinuous
      { toFun := fun u => ∫ ζ : E4, F_int u ζ
        map_add' := fun u₁ u₂ => by
          rw [← integral_add (hF_int u₁ i) (hF_int u₂ i)]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
          have hadd_h : comp i (h_ζ (u₁ + u₂) ζ) = comp i (h_ζ u₁ ζ) + comp i (h_ζ u₂ ζ) := by
            rw [← map_add]; congr 1; simp only [h_ζ, ← map_add]; congr 1
            refine Lp.ext ?_
            filter_upwards [mulSym4L2_ae hCG.le hGν hGbd ζ (u₁ + u₂),
              Lp.coeFn_add (mulSym4L2 hCG.le hGν hGbd ζ u₁) (mulSym4L2 hCG.le hGν hGbd ζ u₂),
              mulSym4L2_ae hCG.le hGν hGbd ζ u₁, mulSym4L2_ae hCG.le hGν hGbd ζ u₂,
              Lp.coeFn_add (fourierS6 u₁) (fourierS6 u₂)] with ν h1 h2 h3 h4 h5
            rw [h2, Pi.add_apply, h1, map_add, h5, Pi.add_apply, map_add, h3, h4]
          dsimp only [F_int, Pi.add_apply]; rw [hadd_h, map_add]
        map_smul' := fun c u => by
          simp only [RingHom.id_apply, ← integral_smul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
          have hsm_h : comp i (h_ζ (c • u) ζ) = c • comp i (h_ζ u ζ) := by
            rw [← map_smul]; congr 1; simp only [h_ζ, ← map_smul]; congr 1
            refine Lp.ext ?_
            filter_upwards [mulSym4L2_ae hCG.le hGν hGbd ζ (c • u),
              Lp.coeFn_smul c (mulSym4L2 hCG.le hGν hGbd ζ u),
              mulSym4L2_ae hCG.le hGν hGbd ζ u, Lp.coeFn_smul c (fourierS6 u)]
              with ν h1 h2 h3 h4
            rw [h2, Pi.smul_apply, h1, map_smul, h4, Pi.smul_apply, map_smul, h3]
          dsimp only [F_int, Pi.smul_apply]; rw [hsm_h, map_smul] }
      (2 * π * M4 * C_G * I_ζ * x * R)
      (fun u => by
        calc ‖∫ ζ : E4, F_int u ζ‖ ≤ ∫ ζ : E4, ‖F_int u ζ‖ :=
              MeasureTheory.norm_integral_le_integral_norm _
          _ ≤ ∫ ζ : E4, (2 * π * M4 * C_G * x * R * ‖u‖) * (‖ζ‖ / (1 + ‖ζ‖) ^ 6) :=
              integral_mono (hF_int u i).norm (integrable_norm_div_one_add_pow6.const_mul _)
                (hF_norm u i)
          _ = 2 * π * M4 * C_G * I_ζ * x * R * ‖u‖ := by rw [integral_const_mul]; ring)
  have hEqFun : (LHS : L2S → L2) = (RHS : L2S → L2) := by
    have hdense := SchwartzMap.denseRange_toLpCLM (E := E3) (F := S6) (p := 2)
      (by norm_num) (μ := volume)
    refine hdense.equalizer LHS.continuous RHS.continuous (funext fun ψ => ?_)
    change LHS (ψ.toLp 2 volume) = RHS (ψ.toLp 2 volume)
    refine ext_inner_left ℂ fun f => ?_
    have hψ_f_int : Integrable (𝓕 (ψ : E3 → S6)) := by
      rw [← SchwartzMap.fourier_coe ψ]; exact (𝓕 ψ).integrable
    let K_pt : E4 → E3 → ℂ := fun ζ Z =>
      m ζ Z * ∫ ν : E3, Complex.exp ((2 * π * inner ℝ Z ν : ℝ) * Complex.I) *
        (G ζ ν (𝓕 (ψ : E3 → S6) ν)) i
    have hF_sch : ∀ ζ : E4, ∀ᵐ Z : E3, (F_int (ψ.toLp 2 volume) ζ : E3 → ℂ) Z = K_pt ζ Z :=
      fun ζ => varScale_F_sch_ae hCG hGν hGbd hm_c1 hm0 ψ hψ_f_int i ζ
    have hK_joint : Integrable (fun p : E4 × E3 =>
        starRingEnd ℂ ((f : E3 → ℂ) p.2) * K_pt p.1 p.2) (volume.prod volume) :=
      varScale_K_pt_integrable hCG hφ hγ4_c1 hGζ hGν hGbd hm_def hm_c1 hm0 ψ hψ_f_int i
        (hF_norm (ψ.toLp 2 volume) i) f
    have hRHS_in : ⟪f, RHS (ψ.toLp 2 volume)⟫ =
        ∫ Z : E3, starRingEnd ℂ ((f : E3 → ℂ) Z) * ∫ ζ : E4, K_pt ζ Z := by
      change (innerSL ℂ f) (∫ ζ : E4, F_int (ψ.toLp 2 volume) ζ) = _
      rw [← (innerSL ℂ f).integral_comp_comm (hF_int (ψ.toLp 2 volume) i)]
      have hstep1 : ∫ ζ : E4, (innerSL ℂ f) (F_int (ψ.toLp 2 volume) ζ) =
          ∫ ζ : E4, ∫ Z : E3, starRingEnd ℂ ((f : E3 → ℂ) Z) * K_pt ζ Z := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
        change ⟪f, F_int (ψ.toLp 2 volume) ζ⟫ = _
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hF_sch ζ] with Z hZ
        simp [inner, K_pt, hZ, mul_comm]
      rw [hstep1, ← integral_prod _ hK_joint, integral_prod_symm _ hK_joint]
      refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
      dsimp only; rw [integral_const_mul]
    rw [hRHS_in, L2.inner_def]
    refine integral_congr_ae ?_
    have hLHS_ae : ((LHS (ψ.toLp 2 volume) : L2) : E3 → ℂ) =ᵐ[volume]
        fun Z => ∫ ζ : E4, K_pt ζ Z := by
      have hVae := hVop_ae (ψ.toLp 2 volume) i
      have hNcut_ae := cutNormalOpL2_schwartz_ae hF hκmin hκle hε hα₀ ψ i
      filter_upwards [comp_ae i (Vop (ψ.toLp 2 volume) - cutL φ hφ hφ0 (Ncut (ψ.toLp 2 volume))),
        Lp.coeFn_sub (Vop (ψ.toLp 2 volume)) (cutL φ hφ hφ0 (Ncut (ψ.toLp 2 volume))),
        hVae, cutL_ae φ hφ hφ0 (Ncut (ψ.toLp 2 volume)), hNcut_ae]
        with Z h1 h2 h3 h4 h5
      have hpt := varScale_pt_Z_eval hF hκmin hκle hε hq0 hq1 hR hx hM4 hCG hα₀ hsmall' hSch
        hGjoint hGζ hGbd hGexp hm_def hm0 ψ hψ_f_int i Z
      have hLdef : ((LHS (ψ.toLp 2 volume) : L2) : E3 → ℂ) Z =
          (comp i (Vop (ψ.toLp 2 volume) -
            cutL φ hφ hφ0 (Ncut (ψ.toLp 2 volume))) : E3 → ℂ) Z := rfl
      rw [hLdef, h1, h2, Pi.sub_apply, PiLp.sub_apply, h3, h4,
        PiLp.smul_apply, smul_eq_mul, h5, hpt]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [ψ.coeFn_toLp (p := 2) (μ := volume)] with W hW
        rw [hW]; unfold varScaleKernel; push_cast; ring
    filter_upwards [hLHS_ae] with Z hZ
    simp [inner, hZ, mul_comm]
  exact congrFun hEqFun w

private lemma varScale_gamma4_bounds {Mβ Lβ Mt Lt R x : ℝ}
    (hLβ : 0 ≤ Lβ) (hLt : 0 ≤ Lt) (hx : 0 < x)
    {φ : E3 → ℝ} {β : E3 → E3} (hβ : ContDiff ℝ 1 β)
    (hβ0 : ∀ Z, φ Z ≠ 0 → ‖β Z‖ ≤ Mβ * x * R)
    (hβ1 : ∀ Z, φ Z ≠ 0 → ‖fderiv ℝ β Z‖ ≤ Lβ * x)
    {t : E3 → ℝ} (ht : ContDiff ℝ 1 t)
    (ht0 : ∀ Z, φ Z ≠ 0 → |t Z| ≤ Mt * x * R)
    (ht1 : ∀ Z, φ Z ≠ 0 → ‖fderiv ℝ t Z‖ ≤ Lt * x) :
    let γ4 : E3 → E4 := fun Z => WithLp.toLp 2 ![β Z 0, β Z 1, β Z 2, t Z]
    ContDiff ℝ 1 γ4 ∧
    (∀ Z, φ Z ≠ 0 → ‖γ4 Z‖ ≤ (Mβ + Mt) * x * R) ∧
    (∀ Z, φ Z ≠ 0 → ‖fderiv ℝ γ4 Z‖ ≤ (Lβ + Lt) * x) := by
  intro γ4
  have hγ4_c1 : ContDiff ℝ 1 γ4 := by
    have h1 : ContDiff ℝ 1 (fun Z : E3 => (![β Z 0, β Z 1, β Z 2, t Z] : Fin 4 → ℝ)) :=
      contDiff_pi.2 fun m => by
        fin_cases m
        · exact (EuclideanSpace.proj (0 : Fin 3)).contDiff.comp hβ
        · exact (EuclideanSpace.proj (1 : Fin 3)).contDiff.comp hβ
        · exact (EuclideanSpace.proj (2 : Fin 3)).contDiff.comp hβ
        · exact ht
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp h1
  have hγ4_0 : ∀ Z, φ Z ≠ 0 → ‖γ4 Z‖ ≤ (Mβ + Mt) * x * R := fun Z hφZ => by
    have hsq : ‖γ4 Z‖ ^ 2 ≤ (‖β Z‖ + |t Z|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      have hβsq : ‖β Z‖ ^ 2 = (β Z 0) ^ 2 + (β Z 1) ^ 2 + (β Z 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
      simp [γ4, Real.norm_eq_abs, sq_abs]
      nlinarith [hβsq, sq_abs (t Z), norm_nonneg (β Z), abs_nonneg (t Z)]
    have hle : ‖γ4 Z‖ ≤ ‖β Z‖ + |t Z| := by
      nlinarith [norm_nonneg (γ4 Z), norm_nonneg (β Z), abs_nonneg (t Z)]
    calc ‖γ4 Z‖ ≤ ‖β Z‖ + |t Z| := hle
      _ ≤ Mβ * x * R + Mt * x * R := add_le_add (hβ0 Z hφZ) (ht0 Z hφZ)
      _ = (Mβ + Mt) * x * R := by ring
  have hγ4_1 : ∀ Z, φ Z ≠ 0 → ‖fderiv ℝ γ4 Z‖ ≤ (Lβ + Lt) * x := fun Z hφZ => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hc : ∀ (k : Fin 3), fderiv ℝ γ4 Z v k.castSucc = fderiv ℝ β Z v k := fun k => by
      have h1 := ((EuclideanSpace.proj k.castSucc).hasFDerivAt.comp Z
        (hγ4_c1.differentiable one_ne_zero Z).hasFDerivAt).fderiv
      have h2 := ((EuclideanSpace.proj k).hasFDerivAt.comp Z
        (hβ.differentiable one_ne_zero Z).hasFDerivAt).fderiv
      have hfun : (EuclideanSpace.proj k.castSucc) ∘ γ4 = (EuclideanSpace.proj k) ∘ β := by
        funext W; fin_cases k <;> simp [γ4]
      rw [hfun] at h1
      have h3 := congrArg (fun L : E3 →L[ℝ] ℝ => L v) (h1.symm.trans h2)
      exact h3
    have hc3 : fderiv ℝ γ4 Z v 3 = fderiv ℝ t Z v := by
      have h1 := ((EuclideanSpace.proj (3 : Fin 4)).hasFDerivAt.comp Z
        (hγ4_c1.differentiable one_ne_zero Z).hasFDerivAt).fderiv
      have hfun : (EuclideanSpace.proj (3 : Fin 4)) ∘ γ4 = t := funext fun W => by simp [γ4]
      rw [hfun] at h1
      exact (congrArg (fun L : E3 →L[ℝ] ℝ => L v) h1).symm
    have hsq : ‖fderiv ℝ γ4 Z v‖ ^ 2 ≤ (‖fderiv ℝ β Z v‖ + |fderiv ℝ t Z v|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      have hβsq : ‖fderiv ℝ β Z v‖ ^ 2 =
          (fderiv ℝ β Z v 0) ^ 2 + (fderiv ℝ β Z v 1) ^ 2 + (fderiv ℝ β Z v 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
      have h0 : fderiv ℝ γ4 Z v 0 = fderiv ℝ β Z v 0 := hc 0
      have h1 : fderiv ℝ γ4 Z v 1 = fderiv ℝ β Z v 1 := hc 1
      have h2 : fderiv ℝ γ4 Z v 2 = fderiv ℝ β Z v 2 := hc 2
      rw [h0, h1, h2, hc3]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [hβsq, sq_abs (fderiv ℝ t Z v),
        norm_nonneg (fderiv ℝ β Z v), abs_nonneg (fderiv ℝ t Z v)]
    have hle : ‖fderiv ℝ γ4 Z v‖ ≤ ‖fderiv ℝ β Z v‖ + |fderiv ℝ t Z v| := by
      nlinarith [norm_nonneg (fderiv ℝ γ4 Z v), norm_nonneg (fderiv ℝ β Z v),
        abs_nonneg (fderiv ℝ t Z v)]
    calc ‖fderiv ℝ γ4 Z v‖ ≤ ‖fderiv ℝ β Z‖ * ‖v‖ + ‖fderiv ℝ t Z‖ * ‖v‖ :=
          hle.trans (add_le_add ((fderiv ℝ β Z).le_opNorm v) (by
            simpa [Real.norm_eq_abs] using (fderiv ℝ t Z).le_opNorm v))
      _ ≤ (Lβ * x) * ‖v‖ + (Lt * x) * ‖v‖ := by
          gcongr
          · exact hβ1 Z hφZ
          · exact ht1 Z hφZ
      _ = (Lβ + Lt) * x * ‖v‖ := by ring
  exact ⟨hγ4_c1, hγ4_0, hγ4_1⟩

private lemma varScale_m_bounds {Gφ M4 L4 R x : ℝ}
    (hGφ : 0 ≤ Gφ) (hM4 : 0 ≤ M4) (hL4 : 0 ≤ L4) (hR : 1 ≤ R) (hx : 0 < x)
    {φ : E3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ0 : ∀ Z, |φ Z| ≤ 1)
    (hφ1 : ∀ Z, ‖fderiv ℝ φ Z‖ ≤ Gφ / R)
    {γ4 : E3 → E4} (hγ4_c1 : ContDiff ℝ 1 γ4)
    (hγ4_0 : ∀ Z, φ Z ≠ 0 → ‖γ4 Z‖ ≤ M4 * x * R)
    (hγ4_1 : ∀ Z, φ Z ≠ 0 → ‖fderiv ℝ γ4 Z‖ ≤ L4 * x) :
    let m : E4 → E3 → ℂ := fun ζ Z =>
      (φ Z : ℂ) * (Complex.exp ((2 * π * inner ℝ (γ4 Z) ζ : ℝ) * Complex.I) - 1)
    (∀ ζ, ContDiff ℝ 1 (m ζ)) ∧
    (∀ ζ Z, ‖m ζ Z‖ ≤ 2 * π * ‖ζ‖ * M4 * x * R) ∧
    (∀ ζ Z, ‖fderiv ℝ (m ζ) Z‖ ≤ 2 * π * ‖ζ‖ * (Gφ * M4 + L4) * x * R) := by
  intro m
  have hm_c1 : ∀ ζ, ContDiff ℝ 1 (m ζ) := fun ζ => by
    have hm_eq : m ζ = fun Z =>
        (φ Z : ℂ) * (Complex.exp ((2 * π * (innerSL ℝ ζ (γ4 Z)) : ℝ) * Complex.I) - 1) :=
      funext fun Z => by simp only [m, innerSL_apply_apply, real_inner_comm]
    rw [hm_eq]
    exact (Complex.ofRealCLM.contDiff.comp hφ).mul
      ((Complex.contDiff_exp.comp
        ((Complex.ofRealCLM.contDiff.comp
          (contDiff_const.mul ((innerSL ℝ ζ).contDiff.comp hγ4_c1))).mul contDiff_const)).sub
        contDiff_const)
  have hm0 : ∀ ζ Z, ‖m ζ Z‖ ≤ 2 * π * ‖ζ‖ * M4 * x * R := fun ζ Z => by
    by_cases hφZ : φ Z = 0
    · simp only [m, hφZ, Complex.ofReal_zero, zero_mul, norm_zero]; positivity
    · have hexp : ‖Complex.exp ((2 * π * inner ℝ (γ4 Z) ζ : ℝ) * Complex.I) - 1‖ ≤
          2 * π * ‖γ4 Z‖ * ‖ζ‖ := by
        calc _ ≤ |2 * π * inner ℝ (γ4 Z) ζ| := norm_exp_ofReal_mul_I_sub_one_le _
          _ = 2 * π * |inner ℝ (γ4 Z) ζ| := by rw [abs_mul, abs_of_pos (by positivity)]
          _ ≤ 2 * π * (‖γ4 Z‖ * ‖ζ‖) := by gcongr; exact abs_real_inner_le_norm _ _
          _ = 2 * π * ‖γ4 Z‖ * ‖ζ‖ := by ring
      calc ‖m ζ Z‖ = |φ Z| * ‖Complex.exp ((2 * π * inner ℝ (γ4 Z) ζ : ℝ) * Complex.I) - 1‖ := by
            simp [m]
        _ ≤ 1 * (2 * π * (M4 * x * R) * ‖ζ‖) := by
            gcongr
            · exact hφ0 Z
            · exact hexp.trans (by gcongr; exact hγ4_0 Z hφZ)
        _ = 2 * π * ‖ζ‖ * M4 * x * R := by ring
  have hm1 : ∀ ζ Z, ‖fderiv ℝ (m ζ) Z‖ ≤ 2 * π * ‖ζ‖ * (Gφ * M4 + L4) * x * R := by
    intro ζ Z
    by_cases hcl : Z ∈ closure {Z' | φ Z' ≠ 0}
    · have hγZ : ‖γ4 Z‖ ≤ M4 * x * R :=
        (isClosed_le hγ4_c1.continuous.norm continuous_const).closure_subset_iff.2
          (fun Z' hZ' => hγ4_0 Z' hZ') hcl
      have hDγZ : ‖fderiv ℝ γ4 Z‖ ≤ L4 * x :=
        (isClosed_le (hγ4_c1.continuous_fderiv one_ne_zero).norm
          continuous_const).closure_subset_iff.2
          (fun Z' hZ' => hγ4_1 Z' hZ') hcl
      have hexp : ‖Complex.exp ((2 * π * inner ℝ (γ4 Z) ζ : ℝ) * Complex.I) - 1‖ ≤
          2 * π * ‖ζ‖ * M4 * x * R := by
        calc _ ≤ |2 * π * inner ℝ (γ4 Z) ζ| := norm_exp_ofReal_mul_I_sub_one_le _
          _ = 2 * π * |inner ℝ (γ4 Z) ζ| := by rw [abs_mul, abs_of_pos (by positivity)]
          _ ≤ 2 * π * (‖γ4 Z‖ * ‖ζ‖) := by gcongr; exact abs_real_inner_le_norm _ _
          _ ≤ 2 * π * ((M4 * x * R) * ‖ζ‖) := by gcongr
          _ = 2 * π * ‖ζ‖ * M4 * x * R := by ring
      have hdf1 : HasFDerivAt (fun W => (φ W : ℂ))
          (Complex.ofRealCLM.comp (fderiv ℝ φ Z)) Z :=
        Complex.ofRealCLM.hasFDerivAt.comp Z (hφ.differentiable one_ne_zero Z).hasFDerivAt
      set ψ : E3 → ℂ := fun W => Complex.exp ((2 * π * inner ℝ (γ4 W) ζ : ℝ) * Complex.I) - 1
      have hdf2 : HasFDerivAt ψ
          (Complex.exp ((2 * π * inner ℝ (γ4 Z) ζ : ℝ) * Complex.I) •
            (((2 * π : ℂ) * Complex.I) •
              (Complex.ofRealCLM.comp ((innerSL ℝ ζ).comp (fderiv ℝ γ4 Z))))) Z := by
        have h1 : HasFDerivAt (fun W => inner ℝ (γ4 W) ζ)
            ((innerSL ℝ ζ).comp (fderiv ℝ γ4 Z)) Z := by
          have h1' := (innerSL ℝ ζ).hasFDerivAt.comp Z
            (hγ4_c1.differentiable one_ne_zero Z).hasFDerivAt
          exact h1'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun W => real_inner_comm _ _)
        have h2 : HasFDerivAt (fun W => ((2 * π * inner ℝ (γ4 W) ζ : ℝ) : ℂ) * Complex.I)
            (((2 * π : ℂ) * Complex.I) •
              (Complex.ofRealCLM.comp ((innerSL ℝ ζ).comp (fderiv ℝ γ4 Z)))) Z := by
          have := (Complex.ofRealCLM.hasFDerivAt.comp Z
            (h1.const_mul (2 * π))).mul_const Complex.I
          exact this.congr_fderiv (by ext v; simp [mul_comm, mul_assoc])
        exact (h2.cexp.sub_const 1).congr_fderiv (by ext v; simp [smul_eq_mul])
      have hprod := (hdf1.mul hdf2).fderiv
      rw [show m ζ = (fun W => (φ W : ℂ)) * ψ from rfl, hprod]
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
      have hn2 : ‖ψ Z • (Complex.ofRealCLM.comp (fderiv ℝ φ Z))‖ ≤
          2 * π * ‖ζ‖ * (Gφ * M4) * x := by
        rw [norm_smul]
        have hclm : ‖Complex.ofRealCLM.comp (fderiv ℝ φ Z)‖ ≤ Gφ / R := by
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          rw [show ‖Complex.ofRealCLM‖ = 1 by simp, one_mul]; exact hφ1 Z
        calc ‖ψ Z‖ * ‖Complex.ofRealCLM.comp (fderiv ℝ φ Z)‖
            ≤ (2 * π * ‖ζ‖ * M4 * x * R) * (Gφ / R) := by gcongr
          _ = 2 * π * ‖ζ‖ * (Gφ * M4) * x := by field_simp [(by linarith : R ≠ 0)]
      have hsum : 2 * π * ‖ζ‖ * (Gφ * M4 + L4) * x ≤ 2 * π * ‖ζ‖ * (Gφ * M4 + L4) * x * R := by
        nlinarith [show (0 : ℝ) ≤ 2 * π * ‖ζ‖ * (Gφ * M4 + L4) * x by positivity]
      linarith
    · have hev : m ζ =ᶠ[𝓝 Z] fun _ => (0 : ℂ) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with Z' hZ'
        have h0 : φ Z' = 0 := by by_contra hne; exact hZ' (subset_closure hne)
        simp [m, h0]
      rw [hev.fderiv_eq]
      simp only [fderiv_fun_const, Pi.zero_apply, norm_zero, ge_iff_le]
      positivity
  exact ⟨hm_c1, hm0, hm1⟩

private lemma varScale_boxH1_of_integral_rep {Gφ M4 L4 C_G R x I_ζ M_tot C_fr : ℝ}
    (hGφ : 0 ≤ Gφ) (hM4 : 0 ≤ M4) (hL4 : 0 ≤ L4) (hCG : 0 < C_G)
    (hR : 1 ≤ R) (hx : 0 < x)
    (hIζ : I_ζ = ∫ ζ : E4, ‖ζ‖ / (1 + ‖ζ‖) ^ 6)
    (hMtot : M_tot = 2 * π * (Gφ * M4 + L4 + 2 * π * M4))
    (hCfr_eq : C_fr = 48 * π * (M_tot + 1) * C_G * (I_ζ + 1))
    (w v : L2S) (F_int : Fin 6 → E4 → L2)
    (hF_norm : ∀ (i : Fin 6) (ζ : E4),
      ‖F_int i ζ‖ ≤ (2 * π * M4 * C_G * x * R * ‖w‖) * (‖ζ‖ / (1 + ‖ζ‖) ^ 6))
    (hF_int : ∀ i : Fin 6, Integrable (F_int i))
    (hv_eq : ∀ i : Fin 6, comp i v = ∫ ζ : E4, F_int i ζ)
    (hweak : ∀ (i : Fin 6) (ζ : E4) (j : Fin 3) (ψ : 𝓢(E3, ℂ)),
      ‖⟪(∂_{ej j} ψ).toLp 2 volume, F_int i ζ⟫‖ ≤
        (M_tot * (2 * π * C_G) * x * R * ‖w‖ * ‖ψ.toLp 2 volume‖) * (‖ζ‖ / (1 + ‖ζ‖) ^ 6)) :
    WIntS6 v ∧ boxH1 v ≤ C_fr * x * R * ‖w‖ := by
  have hIζ_nn : 0 ≤ I_ζ := by rw [hIζ]; exact integral_nonneg fun _ => by positivity
  have hMtot_nn : 0 ≤ M_tot := by rw [hMtot]; positivity
  have hCfr : 0 < C_fr := by rw [hCfr_eq]; positivity
  have hcomp_all : ∀ i : Fin 6,
      WInt (halfWeight 1) (𝓕₂ (comp i v)) ∧
      wSq (halfWeight 1) (𝓕₂ (comp i v)) ≤ (C_fr / 6 * x * R * ‖w‖) ^ 2 := by
    intro i
    have hL2 : ‖comp i v‖ ≤ 2 * π * M4 * C_G * I_ζ * x * R * ‖w‖ := by
      rw [hv_eq i]
      calc ‖∫ ζ, F_int i ζ‖ ≤ ∫ ζ, ‖F_int i ζ‖ := MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ ζ, (2 * π * M4 * C_G * x * R * ‖w‖) * (‖ζ‖ / (1 + ‖ζ‖) ^ 6) :=
            integral_mono (hF_int i).norm
              (integrable_norm_div_one_add_pow6.const_mul _) (hF_norm i)
        _ = 2 * π * M4 * C_G * I_ζ * x * R * ‖w‖ := by rw [integral_const_mul, ← hIζ]; ring
    have hW : ∀ j (ψ : 𝓢(E3, ℂ)),
        ‖⟪(∂_{ej j} ψ).toLp 2 volume, comp i v⟫‖ ≤
          (M_tot * (2 * π * C_G) * I_ζ * x * R * ‖w‖) * ‖ψ.toLp 2 volume‖ := by
      intro j ψ
      let uψ : L2 := (∂_{ej j} ψ).toLp 2 volume
      have hcomm : (innerSL ℂ uψ) (∫ ζ : E4, F_int i ζ) =
          ∫ ζ : E4, (innerSL ℂ uψ) (F_int i ζ) :=
        ((innerSL ℂ uψ).integral_comp_comm (hF_int i)).symm
      change ‖(innerSL ℂ uψ) (comp i v)‖ ≤ _
      rw [hv_eq i, hcomm]
      calc ‖∫ ζ, (innerSL ℂ uψ) (F_int i ζ)‖
          ≤ ∫ ζ, ‖(innerSL ℂ uψ) (F_int i ζ)‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ ζ, (M_tot * (2 * π * C_G) * x * R * ‖w‖ * ‖ψ.toLp 2 volume‖) *
              (‖ζ‖ / (1 + ‖ζ‖) ^ 6) :=
            integral_mono (((innerSL ℂ uψ).integrable_comp (hF_int i)).norm)
              (integrable_norm_div_one_add_pow6.const_mul _) (fun ζ => hweak i ζ j ψ)
        _ = _ := by rw [integral_const_mul, ← hIζ]; ring
    have hw_res := wSq_le_of_weak zero_le_one (comp i v) (fun _ => by positivity) hW
    refine ⟨hw_res.1, hw_res.2.trans ?_⟩
    have hL2sq : ‖comp i v‖ ^ 2 ≤ ((C_fr / 12) * x * R * ‖w‖) ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) (hL2.trans ?_) 2
      have h1 : 2 * π * M4 ≤ M_tot := by
        rw [hMtot]
        have hinner : M4 ≤ Gφ * M4 + L4 + 2 * π * M4 := by
          nlinarith [Real.pi_gt_three, hGφ, hM4, hL4]
        nlinarith [Real.pi_gt_three]
      have h2 : M_tot * C_G * I_ζ ≤ C_fr / 12 := by
        have hmi : M_tot * I_ζ ≤ (M_tot + 1) * (I_ζ + 1) := by nlinarith
        calc M_tot * C_G * I_ζ
            = (M_tot * I_ζ) * C_G := by ring
          _ ≤ ((M_tot + 1) * (I_ζ + 1)) * C_G := by gcongr
          _ ≤ 4 * π * (M_tot + 1) * C_G * (I_ζ + 1) := by
              nlinarith [Real.pi_gt_three,
                show (0 : ℝ) ≤ (M_tot + 1) * (I_ζ + 1) * C_G by positivity]
          _ = C_fr / 12 := by rw [hCfr_eq]; ring
      have : 0 ≤ x * R * ‖w‖ := by positivity
      calc 2 * π * M4 * C_G * I_ζ * x * R * ‖w‖
          = (2 * π * M4 * C_G * I_ζ) * (x * R * ‖w‖) := by ring
        _ ≤ (M_tot * C_G * I_ζ) * (x * R * ‖w‖) := by gcongr
        _ ≤ (C_fr / 12) * (x * R * ‖w‖) := by gcongr
        _ = C_fr / 12 * x * R * ‖w‖ := by ring
    have hWsq : (M_tot * (2 * π * C_G) * I_ζ * x * R * ‖w‖) ^ 2 ≤
        ((C_fr / 24) * x * R * ‖w‖) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have h2 : 2 * π * M_tot * C_G * I_ζ ≤ C_fr / 24 := by
        have hmi : M_tot * I_ζ ≤ (M_tot + 1) * (I_ζ + 1) := by nlinarith
        calc 2 * π * M_tot * C_G * I_ζ
            = 2 * π * (M_tot * I_ζ) * C_G := by ring
          _ ≤ 2 * π * ((M_tot + 1) * (I_ζ + 1)) * C_G := by gcongr
          _ = C_fr / 24 := by rw [hCfr_eq]; ring
      have : 0 ≤ x * R * ‖w‖ := by positivity
      calc M_tot * (2 * π * C_G) * I_ζ * x * R * ‖w‖
          = (2 * π * M_tot * C_G * I_ζ) * (x * R * ‖w‖) := by ring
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

private lemma varScale_build_Vop {F κ_min κ_max ε q : ℝ}
    (hF : 1 ≤ F) (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hε : 0 < ε)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {α₀ : E3} (hα₀ : ∀ θ, κ_min ≤ bendForm (α₀ 0) (α₀ 1) (α₀ 2) (Real.cos θ) (Real.sin θ) ∧
      bendForm (α₀ 0) (α₀ 1) (α₀ 2) (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {φ : E3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ0 : ∀ Z, |φ Z| ≤ 1)
    {β : E3 → E3} (hβ : ContDiff ℝ 1 β) {t : E3 → ℝ} (ht : ContDiff ℝ 1 t)
    (hsmall' : ∀ Z, φ Z ≠ 0 →
      ‖(WithLp.toLp 2 ![β Z 0, β Z 1, β Z 2, t Z] : E4)‖ ≤ min (κ_min / 20) (1 / 12)) :
    ∃ (CS cS : Fin 6 → Fin 6 → ℝ) (Vop : L2S →L[ℂ] L2S),
      (∀ i j : Fin 6, SchurKernel (varScaleKernel F q ε α₀ φ β t i j)
        (fun Δ => CS i j * decayProf (cS i j) 2 Δ)) ∧
      (∀ (w : L2S) (i : Fin 6), ∀ᵐ Z : E3,
        ((Vop w : E3 → S6) Z) i =
          ∑ j : Fin 6, ∫ W : E3,
            ((varScaleKernel F q ε α₀ φ β t i j Z W : ℝ) : ℂ) * ((w : E3 → S6) W) j) := by
  have hschur_all : ∀ i j : Fin 6, ∃ (C_S c_S : ℝ), 0 < C_S ∧ 0 < c_S ∧
      SchurKernel (varScaleKernel F q ε α₀ φ β t i j) (fun Δ => C_S * decayProf c_S 2 Δ) :=
    fun i j => schurKernel_varScaleKernel hF hκmin hκle hε hq0 hq1 hα₀ hφ hφ0 hβ ht hsmall' i j
  choose CS cS hCS hcS hSch using hschur_all
  let V_ij : Fin 6 → Fin 6 → (L2 →L[ℂ] L2) := fun i j => (hSch i j).op
  let Vop : L2S →L[ℂ] L2S :=
    ∑ i : Fin 6, ∑ j : Fin 6,
      (embedComp i).comp ((V_ij i j).comp (compCLM j))
  refine ⟨CS, cS, Vop, hSch, fun w i => ?_⟩
  have hcomp_eq : comp i (Vop w) = ∑ j : Fin 6, V_ij i j (comp j w) :=
    comp_embedComp_sum V_ij i w
  filter_upwards [comp_ae i (Vop w),
    coeFn_finset_sum_L2 (Finset.univ : Finset (Fin 6)) (fun j => V_ij i j (comp j w)),
    ae_all_iff.2 fun j => (hSch i j).op_ae (comp j w)] with Z h1 h2 h3
  rw [← h1, hcomp_eq, h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h3 j]
  refine integral_congr_ae ?_
  filter_upwards [comp_ae j w] with W hW
  rw [hW]

private lemma varScale_Fint_norm_and_int {C_G M4 x R : ℝ}
    (hCG : 0 < C_G) (hM4 : 0 ≤ M4) (hx : 0 < x) (hR : 1 ≤ R)
    {G : E4 → E3 → (S6 →L[ℂ] S6)}
    (hGζ : ∀ ν, Continuous (fun ζ => G ζ ν))
    (hGν : ∀ ζ, Continuous (fun ν => G ζ ν))
    (hGbd : ∀ ζ ν, ‖G ζ ν‖ ≤ C_G / ((1 + ‖ζ‖) ^ 6 * √(1 + ‖ν‖ ^ 2)))
    {φ : E3 → ℝ} (hφ0 : ∀ Z, |φ Z| ≤ 1)
    {γ4 : E3 → E4} (hγ4_0 : ∀ Z, φ Z ≠ 0 → ‖γ4 Z‖ ≤ M4 * x * R)
    {m : E4 → E3 → ℂ}
    (hm_def : ∀ ζ Z, m ζ Z =
      (φ Z : ℂ) * (Complex.exp ((2 * π * inner ℝ (γ4 Z) ζ : ℝ) * Complex.I) - 1))
    (hm_c1 : ∀ ζ, ContDiff ℝ 1 (m ζ))
    (hm0 : ∀ ζ Z, ‖m ζ Z‖ ≤ 2 * π * ‖ζ‖ * M4 * x * R) :
    (∀ (w : L2S) (i : Fin 6) (ζ : E4),
      ‖mulOpC (hm_c1 ζ).continuous.measurable (hm0 ζ)
        (comp i (fourierS6.symm (mulSym4L2 hCG.le hGν hGbd ζ w)))‖ ≤
        (2 * π * M4 * C_G * x * R * ‖w‖) * (‖ζ‖ / (1 + ‖ζ‖) ^ 6)) ∧
    (∀ (w : L2S) (i : Fin 6), Integrable fun ζ : E4 =>
      mulOpC (hm_c1 ζ).continuous.measurable (hm0 ζ)
        (comp i (fourierS6.symm (mulSym4L2 hCG.le hGν hGbd ζ w)))) := by
  have hF_norm : ∀ (w : L2S) (i : Fin 6) (ζ : E4),
      ‖mulOpC (hm_c1 ζ).continuous.measurable (hm0 ζ)
        (comp i (fourierS6.symm (mulSym4L2 hCG.le hGν hGbd ζ w)))‖ ≤
        (2 * π * M4 * C_G * x * R * ‖w‖) * (‖ζ‖ / (1 + ‖ζ‖) ^ 6) := fun w i ζ => by
    have hhL2 := norm_comp_mulSym4L2_le hCG hGν hGbd ζ w i
    calc _ ≤ (2 * π * ‖ζ‖ * M4 * x * R) *
            ‖comp i (fourierS6.symm (mulSym4L2 hCG.le hGν hGbd ζ w))‖ := norm_mulOpC_le _ _ _
      _ ≤ (2 * π * ‖ζ‖ * M4 * x * R) * (C_G / (1 + ‖ζ‖) ^ 6 * ‖w‖) := by gcongr
      _ = (2 * π * M4 * C_G * x * R * ‖w‖) * (‖ζ‖ / (1 + ‖ζ‖) ^ 6) := by ring
  refine ⟨hF_norm, fun w i =>
    (integrable_norm_div_one_add_pow6.const_mul _).mono'
      ((varScale_Fint_continuous hCG hGζ hGν hGbd hM4 hx hR hφ0 hγ4_0
        hm_def hm_c1 hm0 w i).aestronglyMeasurable)
      (Filter.Eventually.of_forall (hF_norm w i))⟩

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
          (_hφ1 : ∀ Z, ‖fderiv ℝ φ Z‖ ≤ Gφ / R)
          (β : E3 → E3) (_hβ : ContDiff ℝ 1 β)
          (_hβ0 : ∀ Z, φ Z ≠ 0 → ‖β Z‖ ≤ Mβ * x * R)
          (_hβ1 : ∀ Z, φ Z ≠ 0 → ‖fderiv ℝ β Z‖ ≤ Lβ * x)
          (t : E3 → ℝ) (_ht : ContDiff ℝ 1 t)
          (_ht0 : ∀ Z, φ Z ≠ 0 → |t Z| ≤ Mt * x * R)
          (_ht1 : ∀ Z, φ Z ≠ 0 → ‖fderiv ℝ t Z‖ ≤ Lt * x),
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
  have hM4 : 0 ≤ M4 := add_nonneg hMβ hMt
  have hL4 : 0 ≤ L4 := add_nonneg hLβ hLt
  set M_tot : ℝ := 2 * π * (Gφ * M4 + L4 + 2 * π * M4)
  set C_fr : ℝ := 48 * π * (M_tot + 1) * C_G * (I_ζ + 1)
  have hCfr : 0 < C_fr := by positivity
  refine ⟨C_fr, hCfr, fun {q R x} hq0 hq1 hR hx hsmall α₀ hα₀ φ hφ hφ0 hφ1 => ?_⟩
  intro β hβ hβ0 hβ1 t ht ht0 ht1
  obtain ⟨hγ4_c1, hγ4_0, hγ4_1⟩ :=
    varScale_gamma4_bounds hLβ hLt hx hβ hβ0 hβ1 ht ht0 ht1
  have hsmall' : ∀ Z, φ Z ≠ 0 →
      ‖(WithLp.toLp 2 ![β Z 0, β Z 1, β Z 2, t Z] : E4)‖ ≤ min (κ_min / 20) (1 / 12) :=
    fun Z hφZ => (hγ4_0 Z hφZ).trans hsmall
  obtain ⟨CS, cS, Vop, hSch, hVop_ae⟩ :=
    varScale_build_Vop hF hκmin hκle hε hq0 hq1 hα₀ hφ hφ0 hβ ht hsmall'
  obtain ⟨G, hGjoint, hGζ, hGν, hGbd, hGexp⟩ := hExp hq0 hq1 α₀ hα₀
  obtain ⟨hm_c1, hm0, hm1⟩ :=
    varScale_m_bounds hGφ hM4 hL4 hR hx hφ hφ0 hφ1 hγ4_c1 hγ4_0 hγ4_1
  obtain ⟨hF_norm, hF_int⟩ := varScale_Fint_norm_and_int hCG hM4 hx hR hGζ hGν hGbd hφ0 hγ4_0
    (fun _ _ => rfl) hm_c1 hm0
  have hv_int_eq : ∀ (w : L2S) (i : Fin 6),
      comp i (Vop w - cutL φ hφ hφ0 (cutNormalOpL2 hF hκmin hκle hε hα₀ w)) =
        ∫ ζ : E4, mulOpC (hm_c1 ζ).continuous.measurable (hm0 ζ)
          (comp i (fourierS6.symm (mulSym4L2 hCG.le hGν hGbd ζ w))) := fun w i =>
    varScale_hv_int_eq hF hκmin hκle hε hq0 hq1 hR hx hM4 hCG hα₀ hφ hφ0
      hγ4_c1 hsmall' hSch hVop_ae hGjoint hGζ hGν hGbd hGexp (fun _ _ => rfl) hm_c1 hm0
      hF_norm hF_int w i
  refine ⟨Vop, hVop_ae, fun w =>
    varScale_boxH1_of_integral_rep hGφ hM4 hL4 hCG hR hx rfl rfl rfl
      w (Vop w - cutL φ hφ hφ0 (cutNormalOpL2 hF hκmin hκle hε hα₀ w))
      (fun i ζ => mulOpC (hm_c1 ζ).continuous.measurable (hm0 ζ)
        (comp i (fourierS6.symm (mulSym4L2 hCG.le hGν hGbd ζ w))))
      (hF_norm w) (hF_int w) (hv_int_eq w) fun i ζ j ψ => ?_⟩
  have hw1 := weak_deriv_mul_le (hm_c1 ζ) (hm0 ζ) (hm1 ζ)
    (comp i (fourierS6.symm (mulSym4L2 hCG.le hGν hGbd ζ w)))
    (by positivity) (wSq_mulSym4L2_le hCG hGν hGbd ζ w i) j ψ
  exact hw1.trans (le_of_eq (by ring))

end ScaleEFrameBound

end MathlibExt.Analysis.Scattering.ScatScaleBendEFrame3D
