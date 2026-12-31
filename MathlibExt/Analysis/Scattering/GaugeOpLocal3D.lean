/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GaugeKernelFrozen3D
public import MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.LpSpace
public import MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D

/-!
# Localizing the gauge operator in a scattering box (tensor rigidity rung 4e-op-F)

PARTIAL: work in progress.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.GaugeOpLocal3D

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D
open MathlibExt.Analysis.Scattering.ScatCommutatorBound3D (FrozenKernel CutOff)
open MathlibExt.Analysis.Scattering.GaugeKernelFrozen3D
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2 (fourier_toLp_ae_eq)
open MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D (decayProf decayProf_nonneg)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (zParam dScatCurved bendForm
  norm_sq_zParam)
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D (scatGaugeOpSym)
open MathlibExt.Analysis.Scattering.ScatCommutatorBound3D (h1Const)
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D (mulOp wSq WInt halfWeight)
open MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D (wSq_le_of_weak ej)
open Set MeasureTheory Real Filter FourierTransform
open scoped ComplexInnerProductSpace ComplexConjugate SchwartzMap Convolution

local notation "L2" => Lp (α := E3) ℂ 2
local notation "𝓕₂" => Lp.fourierTransformₗᵢ E3 ℂ

/-! ## Bounded complex multipliers on `L²` -/

section Mult

variable {m : E3 → ℂ} {M : ℝ}

theorem memLp_cmul (hm : AEStronglyMeasurable m) (hb : ∀ ξ, ‖m ξ‖ ≤ M) (f : L2) :
    MemLp (fun ξ => m ξ * f ξ) 2 :=
  MemLp.of_le_mul (Lp.memLp f) (hm.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun ξ => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb ξ) (norm_nonneg _))

/-- Multiplication by a bounded measurable complex function, as a bounded operator on `L²`. -/
def cmulOp (hm : AEStronglyMeasurable m) (hb : ∀ ξ, ‖m ξ‖ ≤ M) : L2 →L[ℂ] L2 :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_cmul hm hb f).toLp _
      map_add' := fun f g => by
        refine Lp.ext ?_
        filter_upwards [(memLp_cmul hm hb (f + g)).coeFn_toLp, (memLp_cmul hm hb f).coeFn_toLp,
          (memLp_cmul hm hb g).coeFn_toLp, Lp.coeFn_add f g,
          Lp.coeFn_add ((memLp_cmul hm hb f).toLp _) ((memLp_cmul hm hb g).toLp _)] with
          ξ h1 h2 h3 h4 h5
        rw [h5, h1, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        refine Lp.ext ?_
        filter_upwards [(memLp_cmul hm hb (c • f)).coeFn_toLp, (memLp_cmul hm hb f).coeFn_toLp,
          Lp.coeFn_smul c f, Lp.coeFn_smul c ((memLp_cmul hm hb f).toLp _)] with ξ h1 h2 h3 h4
        rw [RingHom.id_apply, h4, h1, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]
        ring }
    M fun f => Lp.norm_le_mul_norm_of_ae_le_mul (by
      filter_upwards [(memLp_cmul hm hb f).coeFn_toLp] with ξ h
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [h, norm_mul]; exact mul_le_mul_of_nonneg_right (hb ξ) (norm_nonneg _))

theorem cmulOp_ae (hm : AEStronglyMeasurable m) (hb : ∀ ξ, ‖m ξ‖ ≤ M) (f : L2) :
    (cmulOp hm hb f : E3 → ℂ) =ᵐ[volume] fun ξ => m ξ * f ξ :=
  (memLp_cmul hm hb f).coeFn_toLp

end Mult

/-! ## The kernel operator of a convolution kernel is the Fourier multiplier `𝓕 G` -/

section Bridge

variable {G : E3 → ℂ} {K' : E3 → E3 → (E3 →L[ℝ] ℂ)} {A c : ℝ}

/-- On a Schwartz input, the kernel operator is the classical integral `∫ G(x - y) ψ(y) dy`. -/
theorem op_toLp_ae (h : FrozenKernel (fun x y => G (x - y)) K' A c) (hG : Integrable G)
    (ψ : 𝓢(E3, ℂ)) :
    (h.op (ψ.toLp 2) : E3 → ℂ) =ᵐ[volume] fun x => ∫ y, G (x - y) * ψ y := by
  have hψ := ψ.coeFn_toLp 2 (volume : Measure E3)
  have hbd : ∀ᵐ y ∂(volume : Measure E3), ‖ψ y‖ ≤ SchwartzMap.seminorm ℝ 0 0 ψ :=
    Eventually.of_forall fun y => SchwartzMap.norm_le_seminorm ℝ ψ y
  have hre : ∀ x, Integrable fun y => (((G (x - y)).re : ℝ) : ℂ) * ψ y := fun x =>
    (hG.comp_sub_left x).re.ofReal.mul_bdd ψ.continuous.aestronglyMeasurable hbd
  have him : ∀ x, Integrable fun y => (((G (x - y)).im : ℝ) : ℂ) * ψ y := fun x =>
    (hG.comp_sub_left x).im.ofReal.mul_bdd ψ.continuous.aestronglyMeasurable hbd
  have e1 := h.schurRe.op_ae (ψ.toLp 2)
  have e2 := h.schurIm.op_ae (ψ.toLp 2)
  have e3 := Lp.coeFn_add (h.schurRe.op (ψ.toLp 2)) (Complex.I • h.schurIm.op (ψ.toLp 2))
  have e4 := Lp.coeFn_smul Complex.I (h.schurIm.op (ψ.toLp 2))
  have hop : h.op (ψ.toLp 2) = h.schurRe.op (ψ.toLp 2) + Complex.I • h.schurIm.op (ψ.toLp 2) :=
    rfl
  rw [hop]
  filter_upwards [e1, e2, e3, e4] with x h1 h2 h3 h4
  rw [h3, Pi.add_apply, h4, Pi.smul_apply, h1, h2, smul_eq_mul]
  have c1 : ∫ y, (((G (x - y)).re : ℝ) : ℂ) * (ψ.toLp 2 : E3 → ℂ) y =
      ∫ y, (((G (x - y)).re : ℝ) : ℂ) * ψ y :=
    integral_congr_ae (hψ.mono fun y hy => by simp only [hy])
  have c2 : ∫ y, (((G (x - y)).im : ℝ) : ℂ) * (ψ.toLp 2 : E3 → ℂ) y =
      ∫ y, (((G (x - y)).im : ℝ) : ℂ) * ψ y :=
    integral_congr_ae (hψ.mono fun y hy => by simp only [hy])
  rw [c1, c2, ← integral_const_mul, ← integral_add (hre x) ((him x).const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only []
  conv_rhs => rw [← Complex.re_add_im (G (x - y))]
  ring

/-- The classical integral is Mathlib's convolution `ψ ⋆ G`. -/
theorem conv_eq (G : E3 → ℂ) (ψ : 𝓢(E3, ℂ)) :
    (fun x => ∫ y, G (x - y) * ψ y) =
      (ψ : E3 → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] G := by
  funext x
  simp only [convolution_def, ContinuousLinearMap.mul_apply']
  exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)

theorem continuous_fourier_of_integrable (hG : Integrable G) : Continuous (𝓕 G) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hG

theorem norm_fourier_le (G : E3 → ℂ) (ν : E3) : ‖𝓕 G ν‖ ≤ ∫ z, ‖G z‖ :=
  Real.norm_fourier_le_integral_norm G ν

/-- The multiplier `𝓕 G` on `L²`. -/
def fourierMult (hG : Integrable G) : L2 →L[ℂ] L2 :=
  cmulOp (continuous_fourier_of_integrable hG).aestronglyMeasurable (norm_fourier_le G)

/-- **Kernel form = Fourier form on Schwartz inputs.** -/
theorem fourier_op_toLp (h : FrozenKernel (fun x y => G (x - y)) K' A c) (hG : Integrable G)
    (ψ : 𝓢(E3, ℂ)) :
    𝓕₂ (h.op (ψ.toLp 2)) = fourierMult hG (𝓕₂ (ψ.toLp 2)) := by
  have hae := op_toLp_ae h hG ψ
  rw [conv_eq] at hae
  obtain ⟨f, hf⟩ : ∃ f : E3 → ℂ,
      f = (ψ : E3 → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] G := ⟨_, rfl⟩
  rw [← hf] at hae
  have hint : Integrable f := hf ▸ ψ.integrable.integrable_convolution _ hG
  have hmem : MemLp f 2 volume := MemLp.ae_eq hae (Lp.memLp _)
  have hop : h.op (ψ.toLp 2) = hmem.toLp f := by
    refine Lp.ext ?_
    exact hae.trans hmem.coeFn_toLp.symm
  have hF : 𝓕 f = fun ν => 𝓕 (ψ : E3 → ℂ) ν * 𝓕 G ν := by
    rw [hf]; exact funext fun ν => Real.fourier_mul_convolution_eq ψ.integrable hG ν
  have h1 : ((𝓕₂ (hmem.toLp f) : L2) : E3 → ℂ) =ᵐ[volume] 𝓕 f := fourier_toLp_ae_eq hint hmem
  have h2 := cmulOp_ae (continuous_fourier_of_integrable hG).aestronglyMeasurable
    (norm_fourier_le G) (𝓕₂ (ψ.toLp 2))
  have hS : 𝓕₂ (ψ.toLp 2) = (𝓕 ψ).toLp 2 := SchwartzMap.toLp_fourier_eq ψ
  have h3 : (((𝓕 ψ).toLp 2 : L2) : E3 → ℂ) =ᵐ[volume] (𝓕 ψ : 𝓢(E3, ℂ)) :=
    (𝓕 ψ).coeFn_toLp 2 volume
  rw [hop]
  refine Lp.ext ?_
  refine h1.trans (h2.trans ?_).symm
  rw [hS]
  filter_upwards [h3] with ν hν
  rw [hν, SchwartzMap.fourier_coe, hF, mul_comm]

/-- **Kernel form = Fourier form on `L²`** (review item 1 of 4e-op-K): for a convolution kernel
`G(x - y)` of the frozen class, `𝓕 (T u) = 𝓕 G · 𝓕 u` for every `u ∈ L²`. -/
theorem fourier_op (h : FrozenKernel (fun x y => G (x - y)) K' A c) (hG : Integrable G)
    (u : L2) : 𝓕₂ (h.op u) = fourierMult hG (𝓕₂ u) := by
  have hd := SchwartzMap.denseRange_toLpCLM (F := ℂ) (E := E3) (p := 2)
      (μ := (volume : Measure E3)) ENNReal.ofNat_ne_top
  have key := hd.equalizer
    (g := fun u : L2 => 𝓕₂ (h.op u)) (h := fun u : L2 => fourierMult hG (𝓕₂ u))
    ((𝓕₂).continuous.comp h.op.continuous)
    ((fourierMult hG).continuous.comp (𝓕₂).continuous)
    (funext fun ψ => by
      simp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]
      exact fourier_op_toLp h hG ψ)
  exact congrFun key u

theorem fourier_op_ae (h : FrozenKernel (fun x y => G (x - y)) K' A c) (hG : Integrable G)
    (u : L2) :
    ((𝓕₂ (h.op u) : L2) : E3 → ℂ) =ᵐ[volume] fun ν => 𝓕 G ν * (𝓕₂ u : L2) ν := by
  rw [fourier_op h hG]
  exact cmulOp_ae _ _ _

end Bridge

/-! ## The frozen gauge operator -/

section Gauge

/-- A frozen kernel stays frozen with a larger constant. -/
theorem frozenKernel_mono {K : E3 → E3 → ℂ} {K' : E3 → E3 → (E3 →L[ℝ] ℂ)} {A A' c : ℝ}
    (h : FrozenKernel K K' A c) (hA : A ≤ A') : FrozenKernel K K' A' c where
  c_pos := h.c_pos
  A_nonneg := h.A_nonneg.trans hA
  meas := h.meas
  meas' := h.meas'
  deriv := h.deriv
  le x y := (h.le x y).trans (mul_le_mul_of_nonneg_right hA (decayProf_nonneg _ _ _))
  le' x y hxy := (h.le' x y hxy).trans (mul_le_mul_of_nonneg_right hA (decayProf_nonneg _ _ _))

/-- Entry `(i, j)` of the frozen gauge operator `A_{G} = d_F ⟨D⟩⁻³ div_F` on `L²`, as the kernel
operator of `gaugeKerMat` (convolution convention `K(x, y) = G(x - y)`). -/
def gaugeOp {F : ℝ} (hF : 0 < F) (a₁ a₂ b : ℝ) (i j : Fin 6) : L2 →L[ℂ] L2 :=
  (frozenKernel_gaugeKerMat hF a₁ a₂ b i j).op

/-- **The kernel operator is the symbol `a_G(2πν)` on `L²`**: for `u ∈ L²(ℝ³; ℂ⁶)`, a.e. in `ν`,
`Σ_j 𝓕(A_{ij} u_j)(ν) = a_G(2πν) (𝓕 u(ν))`, the `scatGaugeOpSym` of #1689. -/
theorem fourier_gaugeOp_ae {F : ℝ} (hF : 0 < F) (a₁ a₂ b : ℝ) (u : Fin 6 → L2) :
    ∀ᵐ ν ∂(volume : Measure E3), ∀ i, ∑ j, ((𝓕₂ (gaugeOp hF a₁ a₂ b i j (u j)) : L2) : E3 → ℂ) ν =
      scatGaugeOpSym F a₁ a₂ b (2 * π * ν 0) (2 * π * ν 1) (2 * π * ν 2)
        (fun j => ((𝓕₂ (u j) : L2) : E3 → ℂ) ν) i := by
  have h : ∀ i j, ∀ᵐ ν ∂(volume : Measure E3),
      ((𝓕₂ (gaugeOp hF a₁ a₂ b i j (u j)) : L2) : E3 → ℂ) ν =
        𝓕 (gaugeKerMat F a₁ a₂ b i j) ν * ((𝓕₂ (u j) : L2) : E3 → ℂ) ν := fun i j =>
    fourier_op_ae (frozenKernel_gaugeKerMat hF a₁ a₂ b i j) (integrable_gaugeKer hF _) (u j)
  have h' : ∀ᵐ ν ∂(volume : Measure E3), ∀ i j,
      ((𝓕₂ (gaugeOp hF a₁ a₂ b i j (u j)) : L2) : E3 → ℂ) ν =
        𝓕 (gaugeKerMat F a₁ a₂ b i j) ν * ((𝓕₂ (u j) : L2) : E3 → ℂ) ν :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => h i j
  filter_upwards [h'] with ν hν i
  rw [fourier_gaugeKerMat hF]
  exact Finset.sum_congr rfl fun j _ => hν i j

/-! ### Sign conventions (review item 2)

`gaugeOp` uses the convolution convention `K(x, y) = G(x - y)`. W-A's normal kernel uses the
correlation convention `K(y - x)` (`frozenNormalOp`). `negLin` flips the linear part, and
`gaugeKer F P (-z) = gaugeKer F (negLin P) z`, so the gauge kernel in the correlation convention is
again in the frozen class, with the same constant. -/

/-- The quadratic symbol `ν ↦ P(-ν)`. -/
def negLin (P : QP) : QP where
  α := P.α
  β k := -P.β k
  γ := P.γ

theorem eval_negLin (P : QP) (ν : E3) : (negLin P).eval ν = P.eval (-ν) := by
  simp only [QP.eval, negLin, PiLp.neg_apply, Complex.ofReal_neg]
  congr 1
  · congr 1; exact Finset.sum_congr rfl fun k _ => by ring
  · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem size_negLin (P : QP) : (negLin P).size = P.size := by
  simp [QP.size, negLin]

theorem gaugeKer_neg (F : ℝ) (P : QP) (z : E3) : gaugeKer F P (-z) = gaugeKer F (negLin P) z := by
  unfold gaugeKer
  simp only [neg_eq_zero]
  split_ifs with hz
  · rfl
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  simp only [gk, QP.amp, QP.tr, negLin, gauss, norm_neg, PiLp.neg_apply, Complex.ofReal_neg]
  congr 2
  congr 1
  · congr 1; congr 1; congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  · congr 1
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- The gauge kernel in the correlation convention `K(x, y) = G(y - x)` is frozen, with the same
constant and rate. -/
theorem frozenKernel_gaugeKer_corr {F : ℝ} (hF : 0 < F) (P : QP) :
    FrozenKernel (fun x y => gaugeKer F P (y - x))
      (fun x y => fderiv ℝ (gaugeKer F (negLin P)) (x - y)) (kerConst F P) (F / 4) := by
  have h := frozenKernel_gaugeKer hF (negLin P)
  have hK : (fun x y => gaugeKer F P (y - x)) = fun x y => gaugeKer F (negLin P) (x - y) := by
    funext x y; rw [← neg_sub, gaugeKer_neg]
  have hc : kerConst F (negLin P) = kerConst F P := by simp only [kerConst, size_negLin]
  rw [hK, ← hc]
  exact h

/-! ### A constant uniform over the admissible bends (review item 3) -/

theorem norm_dScatCurved_single_le {F a₁ a₂ b ξ e₁ e₂ B : ℝ} (hF : 0 ≤ F) (hξ : |ξ| ≤ 2 * π)
    (h₁ : |e₁| ≤ 2 * π) (h₂ : |e₂| ≤ 2 * π) (ha₁ : |a₁| ≤ B) (ha₂ : |a₂| ≤ B) (hb : |b| ≤ B)
    (i : Fin 6) (l : Fin 3) :
    ‖dScatCurved F a₁ a₂ b ξ e₁ e₂ (Pi.single l 1) i‖ ≤ F + 4 * π + 3 * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hb
  have hpi := Real.pi_pos
  have hz : ‖zParam F ξ‖ ≤ F + 2 * π := by
    have h2 := norm_sq_zParam F ξ
    have h0 : 0 ≤ ‖zParam F ξ‖ := norm_nonneg _
    nlinarith [sq_abs ξ, abs_nonneg ξ]
  have hs1 : 1 ≤ |√2| := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.one_le_sqrt.2 (by norm_num)
  have hs2 : |√2| ≤ 3 / 2 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left (by norm_num)]; norm_num
  have hs0 : 0 < |√2| := by linarith
  fin_cases i <;> fin_cases l <;> simp [dScatCurved] <;>
    first
    | positivity
    | linarith
    | (rw [div_le_iff₀ hs0]; nlinarith [abs_nonneg e₁, abs_nonneg e₂, norm_nonneg (zParam F ξ)])
    | nlinarith [abs_nonneg b]

theorem norm_dEnt_le {F a₁ a₂ b B : ℝ} (hF : 0 ≤ F) (ha₁ : |a₁| ≤ B) (ha₂ : |a₂| ≤ B)
    (hb : |b| ≤ B) {ν : E3} (hν : ∀ m, |ν m| ≤ 1) (i : Fin 6) (l : Fin 3) :
    ‖dEnt F a₁ a₂ b i l ν‖ ≤ F + 4 * π + 3 * B := by
  have hpi := Real.pi_pos
  have h : ∀ m, |2 * π * ν m| ≤ 2 * π := fun m => by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    nlinarith [hν m, abs_nonneg (ν m)]
  exact norm_dScatCurved_single_le hF (h 0) (h 1) (h 2) ha₁ ha₂ hb i l

theorem norm_dC_le {F a₁ a₂ b B : ℝ} (hF : 0 ≤ F) (ha₁ : |a₁| ≤ B) (ha₂ : |a₂| ≤ B)
    (hb : |b| ≤ B) (i : Fin 6) (l : Fin 3) :
    ‖dC F a₁ a₂ b i l‖ ≤ 2 * (F + 4 * π + 3 * B) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hb
  have := norm_dEnt_le hF ha₁ ha₂ hb (ν := 0) (fun m => by simp) i l
  have hpi := Real.pi_pos
  unfold dC; linarith

theorem norm_dL_le {F a₁ a₂ b B : ℝ} (hF : 0 ≤ F) (ha₁ : |a₁| ≤ B) (ha₂ : |a₂| ≤ B)
    (hb : |b| ≤ B) (i : Fin 6) (l k : Fin 3) :
    ‖dL F a₁ a₂ b i l k‖ ≤ 2 * (F + 4 * π + 3 * B) := by
  have h0 := norm_dEnt_le hF ha₁ ha₂ hb (ν := 0) (fun m => by simp) i l
  have h1 := norm_dEnt_le hF ha₁ ha₂ hb (ν := EuclideanSpace.single k 1) (fun m => by
    by_cases hm : m = k
    · subst hm; simp
    · simp [hm]) i l
  unfold dL
  refine (norm_sub_le _ _).trans ?_
  linarith

theorem size_gaugeQP_le {F a₁ a₂ b D : ℝ} (hC : ∀ i l, ‖dC F a₁ a₂ b i l‖ ≤ D)
    (hL : ∀ i l k, ‖dL F a₁ a₂ b i l k‖ ≤ D) (i j : Fin 6) :
    (gaugeQP F a₁ a₂ b i j).size ≤ 48 * D ^ 2 := by
  have hm : ∀ x y : ℂ, ‖x‖ ≤ D → ‖y‖ ≤ D → ‖x * starRingEnd ℂ y‖ ≤ D ^ 2 := by
    intro x y hx hy
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg x, norm_nonneg y]
  have hα : ‖(gaugeQP F a₁ a₂ b i j).α‖ ≤ 3 * D ^ 2 := by
    simp only [gaugeQP]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ =>
      hm _ _ (hC i l) (hC j l)).trans_eq ?_)
    simp
  have hβ : ∀ k, ‖(gaugeQP F a₁ a₂ b i j).β k‖ ≤ 6 * D ^ 2 := fun k => by
    simp only [gaugeQP]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ =>
      (norm_add_le _ _).trans (add_le_add (hm _ _ (hL i l k) (hC j l))
        (hm _ _ (hC i l) (hL j l k)))).trans_eq ?_)
    simp; ring
  have hγ : ∀ k m, ‖(gaugeQP F a₁ a₂ b i j).γ k m‖ ≤ 3 * D ^ 2 := fun k m => by
    simp only [gaugeQP]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ =>
      hm _ _ (hL i l k) (hL j l m)).trans_eq ?_)
    simp
  have h2 : ∑ k, ‖(gaugeQP F a₁ a₂ b i j).β k‖ ≤ 18 * D ^ 2 :=
    (Finset.sum_le_sum fun k _ => hβ k).trans_eq (by simp; ring)
  have h3 : ∑ k, ∑ m, ‖(gaugeQP F a₁ a₂ b i j).γ k m‖ ≤ 27 * D ^ 2 :=
    (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun m _ => hγ k m).trans_eq (by simp; ring)
  unfold QP.size
  linarith

/-- The uniform constant `48 (2(F + 4π + 3B))² / 4π² · (48 + 40/F + 128/F²)`. -/
def gaugeA (F B : ℝ) : ℝ :=
  48 * (2 * (F + 4 * π + 3 * B)) ^ 2 / (4 * π ^ 2) * (48 + 40 / F + 128 / F ^ 2)

theorem kerConst_gaugeQP_le {F a₁ a₂ b B : ℝ} (hF : 0 < F) (ha₁ : |a₁| ≤ B) (ha₂ : |a₂| ≤ B)
    (hb : |b| ≤ B) (i j : Fin 6) : kerConst F (gaugeQP F a₁ a₂ b i j) ≤ gaugeA F B := by
  have h := size_gaugeQP_le (norm_dC_le hF.le ha₁ ha₂ hb) (norm_dL_le hF.le ha₁ ha₂ hb) i j
  unfold kerConst gaugeA
  have hpos : 0 ≤ 48 + 40 / F + 128 / F ^ 2 := by positivity
  gcongr

/-- An admissible bend `κ_min ≤ bendForm ≤ κ_max` (`0 < κ_min`) has `|a₁|, |a₂|, |b| ≤ κ_max`. -/
theorem abs_le_of_bend {κ_min κ_max a₁ a₂ b : ℝ} (hκ : 0 < κ_min)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) :
    |a₁| ≤ κ_max ∧ |a₂| ≤ κ_max ∧ |b| ≤ κ_max := by
  have h0 := hbend 0
  have h1 := hbend (π / 2)
  have h2 := hbend (π / 4)
  have h3 := hbend (-(π / 4))
  have hs : (√2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  simp only [bendForm, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four] at h0 h1 h2 h3
  have e2 : a₁ * (√2 / 2) ^ 2 + 2 * b * (√2 / 2) * (√2 / 2) + a₂ * (√2 / 2) ^ 2 =
      (a₁ + 2 * b + a₂) / 2 := by
    rw [mul_assoc (2 * b), ← sq, hs]; ring
  have e3 : a₁ * (√2 / 2) ^ 2 + 2 * b * (√2 / 2) * -(√2 / 2) + a₂ * (-(√2 / 2)) ^ 2 =
      (a₁ - 2 * b + a₂) / 2 := by
    rw [neg_sq, mul_neg, mul_assoc (2 * b), ← sq, hs]; ring
  rw [e2] at h2
  rw [e3] at h3
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> nlinarith

/-- **Review item 3**: one frozen-class constant `gaugeA F κ_max` for every entry and every
admissible bend. -/
theorem frozenKernel_gaugeKerMat_unif {F κ_min κ_max a₁ a₂ b : ℝ} (hF : 0 < F) (hκ : 0 < κ_min)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) (i j : Fin 6) :
    FrozenKernel (fun x y => gaugeKerMat F a₁ a₂ b i j (x - y))
      (fun x y => fderiv ℝ (gaugeKerMat F a₁ a₂ b i j) (x - y)) (gaugeA F κ_max) (F / 4) := by
  obtain ⟨h1, h2, h3⟩ := abs_le_of_bend hκ hbend
  exact frozenKernel_mono (frozenKernel_gaugeKerMat hF a₁ a₂ b i j) (kerConst_gaugeQP_le hF h1 h2 h3 i j)

end Gauge

/-! ## The commutator `[φ, A_G]`, `L² → H¹` (pieces 1 and 2 of the 4e-op spec) -/

section Commutator

open SchwartzMap LineDeriv

/-- The kernel operator does not depend on which frozen-class constants certify it. -/
theorem frozenKernel_op_eq {K : E3 → E3 → ℂ} {K₁ K₂ : E3 → E3 → (E3 →L[ℝ] ℂ)} {A₁ A₂ c₁ c₂ : ℝ}
    (h₁ : FrozenKernel K K₁ A₁ c₁) (h₂ : FrozenKernel K K₂ A₂ c₂) : h₁.op = h₂.op := by
  have hre : h₁.schurRe.op = h₂.schurRe.op := by
    ext1 u
    exact Lp.ext ((h₁.schurRe.op_ae u).trans (h₂.schurRe.op_ae u).symm)
  have him : h₁.schurIm.op = h₂.schurIm.op := by
    ext1 u
    exact Lp.ext ((h₁.schurIm.op_ae u).trans (h₂.schurIm.op_ae u).symm)
  change h₁.schurRe.op + Complex.I • h₁.schurIm.op = h₂.schurRe.op + Complex.I • h₂.schurIm.op
  rw [hre, him]

/-- Row `i` of the commutator `φ A_G u - A_G (φ u)` on `L²(ℝ³; ℂ⁶)`. -/
def gaugeComm {F : ℝ} (hF : 0 < F) (a₁ a₂ b : ℝ) {φ : E3 → ℝ} {M G : ℝ} (hφ : CutOff φ M G)
    (u : Fin 6 → L2) (i : Fin 6) : L2 :=
  mulOp hφ.measurable hφ.bound (∑ j, gaugeOp hF a₁ a₂ b i j (u j)) -
    ∑ j, gaugeOp hF a₁ a₂ b i j (mulOp hφ.measurable hφ.bound (u j))

/-- **The gauge commutator in `H¹`**, uniformly over admissible bends:
`Σ_i ∫ (1 + π²|ξ|²) |𝓕(φ A_G u - A_G(φ u))_i|² ≤ 36 h1Const(F/4, 2 G A) Σ_j ‖u_j‖²`
with `A = gaugeA F κ_max`. With 4b′'s `exists_cutOff_phiOf`, `G = C_g / R`: this is the `C/R`
term of 4e-op. -/
theorem h1_gaugeComm_le {F κ_min κ_max a₁ a₂ b : ℝ} (hF : 0 < F) (hκ : 0 < κ_min)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {φ : E3 → ℝ} {M G : ℝ} (hφ : CutOff φ M G) (u : Fin 6 → L2) :
    (∀ i, WInt (halfWeight 1) (𝓕₂ (gaugeComm hF a₁ a₂ b hφ u i))) ∧
      ∑ i, wSq (halfWeight 1) (𝓕₂ (gaugeComm hF a₁ a₂ b hφ u i)) ≤
        36 * h1Const (F / 4) (2 * G * gaugeA F κ_max) * ∑ j, ‖u j‖ ^ 2 := by
  set hU := fun i j => frozenKernel_gaugeKerMat_unif hF hκ hbend (a₁ := a₁) (a₂ := a₂) (b := b) i j
  have hop : ∀ i j, gaugeOp hF a₁ a₂ b i j = (hU i j).op := fun i j =>
    frozenKernel_op_eq _ _
  have hrow : ∀ i, gaugeComm hF a₁ a₂ b hφ u i = ∑ j, (hU i j).comm hφ (u j) := fun i => by
    simp only [gaugeComm, FrozenKernel.comm, hop, map_sum, Finset.sum_sub_distrib]
  set S := ∑ j, ‖u j‖ with hS
  set a := 2 * (4 * π / (F / 4) ^ 2) * (2 * G * gaugeA F κ_max)
  set b' := 2 * (4 * π / (F / 4)) * (2 * G * gaugeA F κ_max)
  have hA0 : 0 ≤ gaugeA F κ_max := (hU 0 0).A_nonneg
  have hG0 : 0 ≤ G := hφ.G_nonneg
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b' := by positivity
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => norm_nonneg _
  have hL2 : ∀ i, ‖gaugeComm hF a₁ a₂ b hφ u i‖ ≤ a * S := fun i => by
    rw [hrow, hS, Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
      (hU i j).norm_commutator_le hφ (u j))
  have hW : ∀ i k (ψ : 𝓢(E3, ℂ)),
      ‖⟪(∂_{ej k} ψ).toLp 2, gaugeComm hF a₁ a₂ b hφ u i⟫‖ ≤ b' * S * ‖ψ.toLp 2‖ :=
    fun i k ψ => by
      rw [hrow, inner_sum, hS, Finset.mul_sum, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      have h := (hU i j).weak_commutator_le hφ (ej k) (u j) ψ
      have hej : ‖ej k‖ = 1 := by simp [ej]
      rw [hej, mul_one] at h
      exact h
  have hrowH : ∀ i, WInt (halfWeight 1) (𝓕₂ (gaugeComm hF a₁ a₂ b hφ u i)) ∧
      wSq (halfWeight 1) (𝓕₂ (gaugeComm hF a₁ a₂ b hφ u i)) ≤
        h1Const (F / 4) (2 * G * gaugeA F κ_max) * S ^ 2 := fun i => by
    have h := wSq_le_of_weak zero_le_one (gaugeComm hF a₁ a₂ b hφ u i)
      (C := fun _ => b' * S) (fun _ => by positivity) (hW i)
    refine ⟨h.1, h.2.trans ?_⟩
    have h0 : ‖gaugeComm hF a₁ a₂ b hφ u i‖ ^ 2 ≤ (a * S) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hL2 i) 2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h1Const]
    change _ ≤ (a ^ 2 + 3 * b' ^ 2 / 4) * S ^ 2
    nlinarith
  have hS2 : S ^ 2 ≤ 6 * ∑ j, ‖u j‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin 6 => ‖u j‖)
    simpa using this
  refine ⟨fun i => (hrowH i).1, ?_⟩
  have hc0 : 0 ≤ h1Const (F / 4) (2 * G * gaugeA F κ_max) := by unfold h1Const; positivity
  calc ∑ i, wSq (halfWeight 1) (𝓕₂ (gaugeComm hF a₁ a₂ b hφ u i))
      ≤ ∑ _i : Fin 6, h1Const (F / 4) (2 * G * gaugeA F κ_max) * S ^ 2 :=
        Finset.sum_le_sum fun i _ => (hrowH i).2
    _ = 6 * (h1Const (F / 4) (2 * G * gaugeA F κ_max) * S ^ 2) := by simp
    _ ≤ 6 * (h1Const (F / 4) (2 * G * gaugeA F κ_max) * (6 * ∑ j, ‖u j‖ ^ 2)) := by gcongr
    _ = _ := by ring

end Commutator

end MathlibExt.Analysis.Scattering.GaugeOpLocal3D
