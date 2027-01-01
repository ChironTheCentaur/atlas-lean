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
public import MathlibExt.Analysis.Scattering.GaugePenaltyLocalization3D

/-!
# Localizing the gauge operator in a scattering box (tensor rigidity rung 4e-op-F)

Rung 4e-op asks for `‖φ_j A_G^true u - A_{G,j}(φ_j u)‖_{H¹} ≤ (C/R + C x_j R) ‖u‖_{L²}` with
`A_G = d ⟨D⟩⁻³ δ`. Rung 4e-op-K (`GaugeKernelFrozen3D`) put the entries of the frozen
`a_G = ⟨ζ⟩⁻³ d_F d_F*` in rung 4b′'s `FrozenKernel` class. This file proves the operator-level
pieces on top of it.

## Main results

* `fourier_op`: the kernel operator of a convolution kernel `G(x - y)` in the frozen class is the
  Fourier multiplier `𝓕 G` on all of `L²` (Schwartz inputs by Mathlib's convolution theorem, then
  density). `fourier_gaugeOp_ae`: the `6 × 6` kernel operator `gaugeOp` is `scatGaugeOpSym`
  (#1689) on `L²`. This is the operator ↔ multiplier bridge (4e-op-K review item 1).
* `frozenKernel_gaugeKer_corr`: the correlation convention `K(y - x)` of W-A's normal kernel is
  also in the frozen class, through `gaugeKer F P (-z) = gaugeKer F (negLin P) z` (item 2).
* `frozenKernel_gaugeKerMat_unif`: one constant `gaugeA F κ_max` for every entry and every
  admissible bend `κ_min ≤ bendForm ≤ κ_max` (item 3, via `abs_le_of_bend`).
* `h1_gaugeComm_le` (pieces 1 and 2 of the 4e-op spec): `Σ_i ‖(φ A_G u - A_G(φ u))_i‖²_{H¹} ≤
  36 h1Const(F/4, 2 G A) ‖u‖²`, halfWeight-1 `H¹` as in 4b′. With `exists_cutOff_phiOf`,
  `G = C_g/R`: the `C/R` term.
* `negSob1_coeff_deriv_le` (piece 3): the `H⁻¹` multiplier bound by Leibniz,
  `‖c ∂_k u‖²_{H⁻¹} ≤ 2 (C₀² + C₁²/F²) ‖u‖²` with `|c| ≤ C₀`, `|∂_k c| ≤ C₁` only on the support
  of `u` (REVIEW_1693 minor (a)). Only `C¹` coefficients: no Peetre inequality, no `C⁵` frame.
* `dM_symbol_le`: `d_F ⟨D⟩⁻³` maps `H⁻¹` to `H¹`, uniformly for `|a₁|, |a₂|, |b| ≤ B`.
* `h1_dM_errOp_le`: the inner freezing error `d_F ⟨D⟩⁻³ (δ^true - δ_F) u` (4e-i's `errOp`) in
  `H¹`, `≤ 3 dMConst(F, B) W² ‖u‖²`. With coefficient bounds `C x_j R` on the box this is the
  `C x_j R` term.

## What is not proved here (owed to 4f, or a follow-up)

* The OUTER freezing `φ (d^true - d_F) ⟨D⟩⁻³ δ^true u` in `H¹`. It needs an `H¹` multiplier
  bound for `φ (c - c_j)` and, for the zero-order part `∂c` of `d^true = (δ^true)*`, one more
  derivative of the coefficients (`C²`).
* The single assembled 4e-op inequality for a true operator `A_G^true` on `L²`: there is no
  `L²` definition of `A_G^true` in the repo yet. The inner freezing is stated on `C¹_c` fields
  (`IsBoxFn`), on the Fourier side, and the commutator on `L²`.
* A Lean control showing the commutator cannot be dropped; the gate plants defects instead.

No mathematical novelty is claimed. The route follows Stefanov–Uhlmann–Vasy, *Inverting the local
geodesic X-ray transform on tensors*, J. Anal. Math. 136 (2018), and Uhlmann–Vasy, *The inverse
problem for the local geodesic ray transform*, Invent. Math. 205 (2016).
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

theorem norm_dScatCurved_single_le' {F a₁ a₂ b ξ e₁ e₂ B J : ℝ} (hz : ‖zParam F ξ‖ ≤ J)
    (h₁ : |e₁| ≤ J) (h₂ : |e₂| ≤ J) (ha₁ : |a₁| ≤ B) (ha₂ : |a₂| ≤ B) (hb : |b| ≤ B)
    (i : Fin 6) (l : Fin 3) :
    ‖dScatCurved F a₁ a₂ b ξ e₁ e₂ (Pi.single l 1) i‖ ≤ 2 * J + 3 * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hb
  have hJ : 0 ≤ J := (norm_nonneg _).trans hz
  have hs1 : 1 ≤ |√2| := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.one_le_sqrt.2 (by norm_num)
  have hs2 : |√2| ≤ 3 / 2 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left (by norm_num)]; norm_num
  have hs0 : 0 < |√2| := by linarith
  fin_cases i <;> fin_cases l <;>
    simp only [Complex.norm_I, Complex.norm_div, Complex.norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Fin.isValue, Fin.mk_one, Fin.reduceEq, Fin.reduceFinMk, Fin.zero_eta,
    Pi.single_eq_of_ne, Pi.single_eq_same, add_zero, dScatCurved, mul_one, mul_zero, ne_eq,
    norm_eq_abs, norm_neg, norm_zero, not_false_eq_true, one_mul, one_ne_zero, sub_self, sub_zero,
    zero_add, zero_div, zero_ne_one, zero_sub] <;>
    first
    | positivity
    | linarith
    | (rw [div_le_iff₀ hs0]; nlinarith [abs_nonneg e₁, abs_nonneg e₂, norm_nonneg (zParam F ξ)])
    | nlinarith [abs_nonneg b]

theorem norm_dScatCurved_single_le {F a₁ a₂ b ξ e₁ e₂ B : ℝ} (hF : 0 ≤ F) (hξ : |ξ| ≤ 2 * π)
    (h₁ : |e₁| ≤ 2 * π) (h₂ : |e₂| ≤ 2 * π) (ha₁ : |a₁| ≤ B) (ha₂ : |a₂| ≤ B) (hb : |b| ≤ B)
    (i : Fin 6) (l : Fin 3) :
    ‖dScatCurved F a₁ a₂ b ξ e₁ e₂ (Pi.single l 1) i‖ ≤ 2 * F + 4 * π + 3 * B := by
  have hz : ‖zParam F ξ‖ ≤ F + 2 * π := by
    have h2 := norm_sq_zParam F ξ
    have h0 : 0 ≤ ‖zParam F ξ‖ := norm_nonneg _
    nlinarith [sq_abs ξ, abs_nonneg ξ]
  have h := norm_dScatCurved_single_le' (a₁ := a₁) (a₂ := a₂) (b := b) (e₁ := e₁) (e₂ := e₂) hz
    (by linarith) (by linarith) ha₁ ha₂ hb i l
  linarith

theorem norm_dEnt_le {F a₁ a₂ b B : ℝ} (hF : 0 ≤ F) (ha₁ : |a₁| ≤ B) (ha₂ : |a₂| ≤ B)
    (hb : |b| ≤ B) {ν : E3} (hν : ∀ m, |ν m| ≤ 1) (i : Fin 6) (l : Fin 3) :
    ‖dEnt F a₁ a₂ b i l ν‖ ≤ 2 * F + 4 * π + 3 * B := by
  have hpi := Real.pi_pos
  have h : ∀ m, |2 * π * ν m| ≤ 2 * π := fun m => by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    nlinarith [hν m, abs_nonneg (ν m)]
  exact norm_dScatCurved_single_le hF (h 0) (h 1) (h 2) ha₁ ha₂ hb i l

theorem norm_dC_le {F a₁ a₂ b B : ℝ} (hF : 0 ≤ F) (ha₁ : |a₁| ≤ B) (ha₂ : |a₂| ≤ B)
    (hb : |b| ≤ B) (i : Fin 6) (l : Fin 3) :
    ‖dC F a₁ a₂ b i l‖ ≤ 2 * (2 * F + 4 * π + 3 * B) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hb
  have := norm_dEnt_le hF ha₁ ha₂ hb (ν := 0) (fun m => by simp) i l
  have hpi := Real.pi_pos
  unfold dC; linarith

theorem norm_dL_le {F a₁ a₂ b B : ℝ} (hF : 0 ≤ F) (ha₁ : |a₁| ≤ B) (ha₂ : |a₂| ≤ B)
    (hb : |b| ≤ B) (i : Fin 6) (l k : Fin 3) :
    ‖dL F a₁ a₂ b i l k‖ ≤ 2 * (2 * F + 4 * π + 3 * B) := by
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

/-- The uniform constant `48 (2(2F + 4π + 3B))² / 4π² · (48 + 40/F + 128/F²)`. -/
def gaugeA (F B : ℝ) : ℝ :=
  48 * (2 * (2 * F + 4 * π + 3 * B)) ^ 2 / (4 * π ^ 2) * (48 + 40 / F + 128 / F ^ 2)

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
  exact frozenKernel_mono (frozenKernel_gaugeKerMat hF a₁ a₂ b i j)
    (kerConst_gaugeQP_le hF h1 h2 h3 i j)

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

/-! ## Freezing at the `H⁻¹` level from `C¹` coefficients (piece 3 of the 4e-op spec)

`negSob1 F w = ∫ ⟨ζ⟩⁻² |𝓕 w|²` is the `H⁻¹_F` quantity (`⟨ζ⟩ = jw F ν`). A derivative costs one
order (`negSob1 (∂_k g) ≤ ‖g‖²`), and a bounded factor costs `1/F²` (`negSob1 w ≤ ‖w‖²/F²`). So by
Leibniz, `c ∂_k u = ∂_k(c u) - (∂_k c) u`, a `C¹` coefficient is a bounded multiplier
`L² → H⁻¹` after a derivative: `negSob1 (c ∂_k u) ≤ 2 (C₀² + C₁²/F²) ‖u‖²` with `|c| ≤ C₀` and
`|∂_k c| ≤ C₁` on the support of `u` only (review minor (a)). No Peetre inequality and no `C⁵`
frame are needed. -/

section NegSobolevOne

open MathlibExt.Analysis.Scattering.GaugePenaltyLocalization3D (jw jw_pos F_le_jw continuous_jw
  jw_sq IsBoxFn fourier_sum_fn isBoxFn_coordDeriv fourier_coordDeriv_box coordDeriv_mul dphi
  isBoxFn_of_contDiff)
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D (coordDeriv)
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2 (memLp_two_fourier
  integral_norm_sq_fourier_eq)

/-- The `H⁻¹_F` quantity `∫ ⟨ζ⟩⁻² |𝓕 w|²`. -/
def negSob1 (F : ℝ) (w : E3 → ℂ) : ℝ := ∫ ν, (1 / jw F ν ^ 2) * ‖𝓕 w ν‖ ^ 2

theorem integrable_negSob1 {F : ℝ} (hF : 0 < F) {f : E3 → ℂ} (hf1 : Integrable f)
    (hf2 : MemLp f 2) : Integrable fun ν => (1 / jw F ν ^ 2) * ‖𝓕 f ν‖ ^ 2 := by
  have hsq : Integrable fun ν => ‖𝓕 f ν‖ ^ 2 :=
    (memLp_two_fourier hf1 hf2).integrable_norm_pow two_ne_zero
  refine hsq.bdd_mul (c := 1 / F ^ 2) ?_ (.of_forall fun ν => ?_)
  · exact (continuous_const.div ((continuous_jw F).pow 2) fun ν =>
      (pow_pos (jw_pos hF ν) 2).ne').aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (by have := jw_pos hF ν; positivity)]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hF.le (F_le_jw hF ν) 2)

theorem negSob1_nonneg {F : ℝ} (hF : 0 < F) (f : E3 → ℂ) : 0 ≤ negSob1 F f :=
  integral_nonneg fun ν => by have := jw_pos hF ν; positivity

/-- `negSob1` of a finite sum: `≤ card s · Σ negSob1` (Cauchy–Schwarz). -/
theorem negSob1_sum_le {F : ℝ} (hF : 0 < F) {ι : Type*} (s : Finset ι) {f : ι → E3 → ℂ}
    (hf : ∀ n ∈ s, IsBoxFn (f n)) :
    negSob1 F (fun x => ∑ n ∈ s, f n x) ≤ s.card * ∑ n ∈ s, negSob1 F (f n) := by
  unfold negSob1
  rw [← integral_finsetSum s fun n hn => integrable_negSob1 hF (hf n hn).integrable
    (hf n hn).memLp, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun ν => by have := jw_pos hF ν; positivity)
    ((integrable_finsetSum s fun n hn => integrable_negSob1 hF (hf n hn).integrable
      (hf n hn).memLp).const_mul _) (.of_forall fun ν => ?_)
  simp only
  rw [fourier_sum_fn s (fun n hn => (hf n hn).integrable) ν, ← Finset.mul_sum, ← mul_assoc,
    mul_comm (s.card : ℝ), mul_assoc]
  have hw : 0 ≤ 1 / jw F ν ^ 2 := by have := jw_pos hF ν; positivity
  refine mul_le_mul_of_nonneg_left ?_ hw
  calc ‖∑ n ∈ s, 𝓕 (f n) ν‖ ^ 2 ≤ (∑ n ∈ s, ‖𝓕 (f n) ν‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ s.card * ∑ n ∈ s, ‖𝓕 (f n) ν‖ ^ 2 := sq_sum_le_card_mul_sum_sq

/-- A bounded factor costs `1/F²`: `negSob1 w ≤ ‖w‖² / F²`. -/
theorem negSob1_le_l2 {F : ℝ} (hF : 0 < F) {w : E3 → ℂ} (hw : IsBoxFn w) :
    negSob1 F w ≤ (1 / F ^ 2) * ∫ x, ‖w x‖ ^ 2 := by
  rw [← integral_norm_sq_fourier_eq hw.integrable hw.memLp, ← integral_const_mul]
  have hsq : Integrable fun ν => ‖𝓕 w ν‖ ^ 2 :=
    (memLp_two_fourier hw.integrable hw.memLp).integrable_norm_pow two_ne_zero
  refine integral_mono (integrable_negSob1 hF hw.integrable hw.memLp) (hsq.const_mul _)
    fun ν => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hF.le (F_le_jw hF ν) 2)

/-- A derivative costs one order: `negSob1 (∂_k g) ≤ ‖g‖²`. -/
theorem negSob1_coordDeriv_le {F : ℝ} (hF : 0 < F) {g : E3 → ℂ} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (k : Fin 3) :
    negSob1 F (coordDeriv k g) ≤ ∫ x, ‖g x‖ ^ 2 := by
  have hb := isBoxFn_of_contDiff hg hc
  have hdb := isBoxFn_coordDeriv hg hc k
  rw [← integral_norm_sq_fourier_eq hb.integrable hb.memLp]
  have hsq : Integrable fun ν => ‖𝓕 g ν‖ ^ 2 :=
    (memLp_two_fourier hb.integrable hb.memLp).integrable_norm_pow two_ne_zero
  refine integral_mono (integrable_negSob1 hF hdb.integrable hdb.memLp) hsq fun ν => ?_
  simp only
  rw [fourier_coordDeriv_box hg hc k ν, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_assoc]
  have hj := jw_pos hF ν
  have hk : (2 * Real.pi * ν k) ^ 2 ≤ jw F ν ^ 2 := by
    rw [GaugePenaltyLocalization3D.jw, Real.sq_sqrt (by positivity)]
    fin_cases k <;> simp <;> nlinarith [sq_nonneg (2 * π * ν 0), sq_nonneg (2 * π * ν 1),
      sq_nonneg (2 * π * ν 2), sq_nonneg F]
  have hw : 1 / jw F ν ^ 2 * (2 * Real.pi * ν k) ^ 2 ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; exact hk
  calc 1 / jw F ν ^ 2 * (2 * Real.pi * ν k) ^ 2 * ‖𝓕 g ν‖ ^ 2 ≤ 1 * ‖𝓕 g ν‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    _ = _ := one_mul _

theorem integral_norm_sq_mul_le {c : E3 → ℂ} {u : E3 → ℂ} {C : ℝ}
    (hu : IsBoxFn u) (hc : ∀ x ∈ tsupport u, ‖c x‖ ≤ C) (hcc : Continuous c) :
    ∫ x, ‖c x * u x‖ ^ 2 ≤ C ^ 2 * ∫ x, ‖u x‖ ^ 2 := by
  have hb := hu.mul_left hcc
  rw [← integral_const_mul]
  refine integral_mono (hb.memLp.integrable_norm_pow two_ne_zero)
    ((hu.memLp.integrable_norm_pow two_ne_zero).const_mul _) fun x => ?_
  simp only
  by_cases hx : x ∈ tsupport u
  · rw [norm_mul, mul_pow]
    have h0 : 0 ≤ ‖c x‖ := norm_nonneg _
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 (hc x hx) 2) (sq_nonneg _)
  · have : u x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [this]

/-- **The `H⁻¹` multiplier bound by Leibniz**: for a `C¹` real coefficient `c` with `|c| ≤ C₀` and
`|∂_k c| ≤ C₁` on `tsupport u`, and `u ∈ C¹_c`,
`negSob1 (c ∂_k u) ≤ 2 (C₀² + C₁² / F²) ‖u‖²`. -/
theorem negSob1_coeff_deriv_le {F : ℝ} (hF : 0 < F) {c : E3 → ℝ} {u : E3 → ℂ} {C₀ C₁ : ℝ}
    (hc : ContDiff ℝ 1 c) (hu : ContDiff ℝ 1 u) (hus : HasCompactSupport u) (k : Fin 3)
    (h₀ : ∀ x ∈ tsupport u, |c x| ≤ C₀) (h₁ : ∀ x ∈ tsupport u, |dphi c k x| ≤ C₁) :
    negSob1 F (fun x => (c x : ℂ) * coordDeriv k u x) ≤
      2 * (C₀ ^ 2 + C₁ ^ 2 / F ^ 2) * ∫ x, ‖u x‖ ^ 2 := by
  have hcC : ContDiff ℝ 1 fun x => (c x : ℂ) := Complex.ofRealCLM.contDiff.comp hc
  have hcu : ContDiff ℝ 1 fun x => (c x : ℂ) * u x := hcC.mul hu
  have hcus : HasCompactSupport fun x => (c x : ℂ) * u x := hus.mul_left
  have hub := isBoxFn_of_contDiff hu hus
  have hdc : Continuous fun x => (dphi c k x : ℂ) :=
    Complex.continuous_ofReal.comp ((hc.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)
  -- Leibniz
  have hL : (fun x => (c x : ℂ) * coordDeriv k u x) =
      fun x => coordDeriv k (fun y => (c y : ℂ) * u y) x + (-1 : ℂ) * ((dphi c k x : ℂ) * u x) := by
    funext x
    rw [coordDeriv_mul (hc.differentiable one_ne_zero x) (hu.differentiable one_ne_zero x) k]
    ring
  have hA := isBoxFn_coordDeriv hcu hcus k
  have hB : IsBoxFn fun x => (-1 : ℂ) * ((dphi c k x : ℂ) * u x) :=
    (hub.mul_left hdc).const_mul _
  rw [hL]
  have hsum := negSob1_sum_le hF (Finset.univ : Finset (Fin 2))
    (f := ![coordDeriv k (fun y => (c y : ℂ) * u y),
      fun x => (-1 : ℂ) * ((dphi c k x : ℂ) * u x)]) (fun n _ => by fin_cases n; exacts [hA, hB])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.card_univ,
    Fintype.card_fin, Nat.cast_ofNat] at hsum
  have h1 : negSob1 F (coordDeriv k fun y => (c y : ℂ) * u y) ≤ C₀ ^ 2 * ∫ x, ‖u x‖ ^ 2 :=
    (negSob1_coordDeriv_le hF hcu hcus k).trans (integral_norm_sq_mul_le hub (fun x hx => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact h₀ x hx) (Complex.continuous_ofReal.comp
        hc.continuous))
  have h2 : negSob1 F (fun x => (-1 : ℂ) * ((dphi c k x : ℂ) * u x)) ≤
      (1 / F ^ 2) * (C₁ ^ 2 * ∫ x, ‖u x‖ ^ 2) := by
    refine (negSob1_le_l2 hF hB).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have : ∀ x, ‖(-1 : ℂ) * ((dphi c k x : ℂ) * u x)‖ ^ 2 = ‖(dphi c k x : ℂ) * u x‖ ^ 2 := by
      intro x; rw [norm_mul, norm_neg, norm_one, one_mul]
    simp_rw [this]
    exact integral_norm_sq_mul_le hub (fun x hx => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact h₁ x hx) hdc
  have hu0 : 0 ≤ ∫ x, ‖u x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have := hsum.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num : (0 : ℝ) ≤ 2))
  refine this.trans (le_of_eq ?_)
  ring

/-- The zero-order part: `negSob1 (d u) ≤ C² ‖u‖² / F²` when `|d| ≤ C` on `tsupport u`. -/
theorem negSob1_coeff_le {F : ℝ} (hF : 0 < F) {d : E3 → ℝ} {u : E3 → ℂ} {C : ℝ}
    (hd : Continuous d) (hu : IsBoxFn u) (h : ∀ x ∈ tsupport u, |d x| ≤ C) :
    negSob1 F (fun x => (d x : ℂ) * u x) ≤ C ^ 2 / F ^ 2 * ∫ x, ‖u x‖ ^ 2 := by
  refine (negSob1_le_l2 hF (hu.mul_left (Complex.continuous_ofReal.comp hd))).trans ?_
  rw [show C ^ 2 / F ^ 2 = 1 / F ^ 2 * C ^ 2 by ring, mul_assoc]
  exact mul_le_mul_of_nonneg_left (integral_norm_sq_mul_le (c := fun x => (d x : ℂ)) hu
    (fun x hx => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact h x hx) (Complex.continuous_ofReal.comp hd))
    (by positivity)

end NegSobolevOne

/-! ## The frozen `d_F ⟨D⟩⁻³` maps `H⁻¹` to `H¹`, uniformly over bends -/

section DM

open MathlibExt.Analysis.Scattering.GaugePenaltyLocalization3D (jw jw_pos F_le_jw continuous_jw
  jw_sq sum_sq_coords)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (normSq6 normSq3)

theorem norm_dEnt_le_jw {F a₁ a₂ b B : ℝ} (hF : 0 < F) (ha₁ : |a₁| ≤ B) (ha₂ : |a₂| ≤ B)
    (hb : |b| ≤ B) (ν : E3) (i : Fin 6) (l : Fin 3) :
    ‖dEnt F a₁ a₂ b i l ν‖ ≤ (2 + 3 * B / F) * jw F ν := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hb
  have hj := jw_pos hF ν
  have hJ2 := jw_sq F ν
  have hsc := sum_sq_coords ν
  have hcoord : ∀ m, |2 * π * ν m| ≤ jw F ν := fun m => by
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, ← Real.sqrt_sq hj.le]
    refine Real.sqrt_le_sqrt ?_
    fin_cases m <;> simp <;> nlinarith [sq_nonneg (2 * π * ν 0), sq_nonneg (2 * π * ν 1),
      sq_nonneg (2 * π * ν 2)]
  have hz : ‖zParam F (2 * π * ν 0)‖ ≤ jw F ν := by
    have h2 := norm_sq_zParam F (2 * π * ν 0)
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hj.le]
    refine Real.sqrt_le_sqrt ?_
    rw [h2]; nlinarith [sq_nonneg (2 * π * ν 1), sq_nonneg (2 * π * ν 2)]
  have h := norm_dScatCurved_single_le' (a₁ := a₁) (a₂ := a₂) (b := b) hz (hcoord 1) (hcoord 2)
    ha₁ ha₂ hb i l
  have hBF : 3 * B ≤ 3 * B / F * jw F ν := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hF]
    exact mul_le_mul_of_nonneg_left (F_le_jw hF ν) (by positivity)
  unfold dEnt
  nlinarith

/-- The constant `18 (2 + 3B/F)² (1/F² + 1/4)`. -/
def dMConst (F B : ℝ) : ℝ := 18 * (2 + 3 * B / F) ^ 2 * (1 / F ^ 2 + 1 / 4)

/-- **The symbol of `d_F ⟨D⟩⁻³` is `H⁻¹ → H¹`** (halfWeight-1 `H¹`, as in 4b′):
`(1 + π²|ν|²) |⟨ζ⟩⁻³ d_F(ζ) w|² ≤ dMConst F B · ⟨ζ⟩⁻² |w|²` at `ζ = 2πν`, for every bend with
`|a₁|, |a₂|, |b| ≤ B`. -/
theorem dM_symbol_le {F a₁ a₂ b B : ℝ} (hF : 0 < F) (ha₁ : |a₁| ≤ B) (ha₂ : |a₂| ≤ B)
    (hb : |b| ≤ B) (ν : E3) (w : Fin 3 → ℂ) :
    (1 + π ^ 2 * ‖ν‖ ^ 2) * normSq6 (fun i => ((1 / jw F ν ^ 3 : ℝ) : ℂ) *
        dScatCurved F a₁ a₂ b (2 * π * ν 0) (2 * π * ν 1) (2 * π * ν 2) w i) ≤
      dMConst F B * (1 / jw F ν ^ 2) * normSq3 w := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hb
  set J := jw F ν with hJdef
  have hj : 0 < J := jw_pos hF ν
  set D := 2 + 3 * B / F
  have hD : 0 ≤ D := by positivity
  set S := ∑ l, ‖w l‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hrow : ∀ i, ‖dScatCurved F a₁ a₂ b (2 * π * ν 0) (2 * π * ν 1) (2 * π * ν 2) w i‖ ≤
      D * J * S := fun i => by
    rw [dScatCurved_eq_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_dEnt_le_jw hF ha₁ ha₂ hb ν i l) (norm_nonneg _)
  have hS2 : S ^ 2 ≤ 3 * normSq3 w := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun l : Fin 3 => ‖w l‖)
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at this
    simpa [S, normSq3, Fin.sum_univ_three, add_assoc] using this
  have hN : normSq6 (fun i => ((1 / J ^ 3 : ℝ) : ℂ) *
      dScatCurved F a₁ a₂ b (2 * π * ν 0) (2 * π * ν 1) (2 * π * ν 2) w i) ≤
      (1 / J ^ 3) ^ 2 * (6 * (D * J * S) ^ 2) := by
    have hsq : ∀ i, ‖((1 / J ^ 3 : ℝ) : ℂ) *
        dScatCurved F a₁ a₂ b (2 * π * ν 0) (2 * π * ν 1) (2 * π * ν 2) w i‖ ^ 2 ≤
        (1 / J ^ 3) ^ 2 * (D * J * S) ^ 2 := fun i => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2)
        (by positivity)
    unfold normSq6
    have := hsq 0; have := hsq 1; have := hsq 2; have := hsq 3; have := hsq 4; have := hsq 5
    linarith
  have hw : 1 + π ^ 2 * ‖ν‖ ^ 2 ≤ (1 / F ^ 2 + 1 / 4) * J ^ 2 := by
    have hJ2 : J ^ 2 = F ^ 2 + 4 * π ^ 2 * ‖ν‖ ^ 2 := jw_sq F ν
    have hFJ : F ^ 2 ≤ J ^ 2 := pow_le_pow_left₀ hF.le (F_le_jw hF ν) 2
    have h1 : 1 ≤ J ^ 2 / F ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
    rw [add_mul, div_mul_eq_mul_div, one_mul]
    nlinarith
  have hw0 : 0 ≤ 1 + π ^ 2 * ‖ν‖ ^ 2 := by positivity
  calc (1 + π ^ 2 * ‖ν‖ ^ 2) * normSq6 _
      ≤ ((1 / F ^ 2 + 1 / 4) * J ^ 2) * ((1 / J ^ 3) ^ 2 * (6 * (D * J * S) ^ 2)) :=
        mul_le_mul hw hN (ScatteringTensorSymbol3D.normSq6_nonneg _) (by positivity)
    _ = 6 * D ^ 2 * (1 / F ^ 2 + 1 / 4) * (1 / J ^ 2) * S ^ 2 := by
        field_simp
    _ ≤ 6 * D ^ 2 * (1 / F ^ 2 + 1 / 4) * (1 / J ^ 2) * (3 * normSq3 w) :=
        mul_le_mul_of_nonneg_left hS2 (by positivity)
    _ = _ := by unfold dMConst; ring

end DM

/-! ## The inner freezing error in `H¹` (the `C x_j R` term of 4e-op) -/

section InnerFreezing

open MathlibExt.Analysis.Scattering.GaugePenaltyLocalization3D (jw jw_pos IsBoxFn errOp dphi
  isBoxFn_coordDeriv isBoxFn_of_contDiff)
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D (coordDeriv)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (normSq6 normSq3)

theorem negSob1_add_le {F : ℝ} (hF : 0 < F) {f g : E3 → ℂ} (hf : IsBoxFn f) (hg : IsBoxFn g) :
    negSob1 F (fun x => f x + g x) ≤ 2 * (negSob1 F f + negSob1 F g) := by
  have h := negSob1_sum_le hF (Finset.univ : Finset (Fin 2)) (f := ![f, g])
    (fun n _ => by fin_cases n; exacts [hf, hg])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.card_univ,
    Fintype.card_fin, Nat.cast_ofNat] at h
  exact h

variable {c : Fin 3 → Fin 6 → Fin 3 → E3 → ℝ} {d : Fin 3 → Fin 6 → E3 → ℝ}
  {u : Fin 6 → E3 → ℂ} {C₀ C₁ C₂ : ℝ}

/-- **The freezing error of the divergence is `L² → H⁻¹`** with constant
`216 (C₀² + C₁²/F²) + 12 C₂²/F²`, from `C¹` coefficients bounded on the support of `u`:
`|c_{jik}| ≤ C₀`, `|∂_k c_{jik}| ≤ C₁`, `|d_{ji}| ≤ C₂`. -/
theorem negSob1_errOp_le {F : ℝ} (hF : 0 < F) (hc : ∀ j i k, ContDiff ℝ 1 (c j i k))
    (hd : ∀ j i, Continuous (d j i)) (hu : ∀ i, ContDiff ℝ 1 (u i))
    (hus : ∀ i, HasCompactSupport (u i))
    (h₀ : ∀ j i k, ∀ x ∈ tsupport (u i), |c j i k x| ≤ C₀)
    (h₁ : ∀ j i k, ∀ x ∈ tsupport (u i), |dphi (c j i k) k x| ≤ C₁)
    (h₂ : ∀ j i, ∀ x ∈ tsupport (u i), |d j i x| ≤ C₂) (j : Fin 3) :
    negSob1 F (errOp c d u j) ≤
      (216 * (C₀ ^ 2 + C₁ ^ 2 / F ^ 2) + 12 * (C₂ ^ 2 / F ^ 2)) * ∑ i, ∫ x, ‖u i x‖ ^ 2 := by
  have hub : ∀ i, IsBoxFn (u i) := fun i => isBoxFn_of_contDiff (hu i) (hus i)
  have hf : ∀ i k, IsBoxFn fun x => (c j i k x : ℂ) * coordDeriv k (u i) x := fun i k =>
    (isBoxFn_coordDeriv (hu i) (hus i) k).mul_left
      (Complex.continuous_ofReal.comp (hc j i k).continuous)
  have hg : ∀ i, IsBoxFn fun x => (d j i x : ℂ) * u i x := fun i =>
    (hub i).mul_left (Complex.continuous_ofReal.comp (hd j i))
  have hfi : ∀ i, IsBoxFn fun x => ∑ k, (c j i k x : ℂ) * coordDeriv k (u i) x := fun i =>
    IsBoxFn.sum _ fun k _ => hf i k
  have hA : IsBoxFn fun x => ∑ i, ∑ k, (c j i k x : ℂ) * coordDeriv k (u i) x :=
    IsBoxFn.sum _ fun i _ => hfi i
  have hB : IsBoxFn fun x => ∑ i, (d j i x : ℂ) * u i x := IsBoxFn.sum _ fun i _ => hg i
  set N := ∑ i, ∫ x, ‖u i x‖ ^ 2
  have hN : ∀ i, 0 ≤ ∫ x, ‖u i x‖ ^ 2 := fun i => integral_nonneg fun _ => sq_nonneg _
  have hfk : ∀ i k, negSob1 F (fun x => (c j i k x : ℂ) * coordDeriv k (u i) x) ≤
      2 * (C₀ ^ 2 + C₁ ^ 2 / F ^ 2) * ∫ x, ‖u i x‖ ^ 2 := fun i k =>
    negSob1_coeff_deriv_le hF (hc j i k) (hu i) (hus i) k (h₀ j i k) (h₁ j i k)
  have hAi : ∀ i, negSob1 F (fun x => ∑ k, (c j i k x : ℂ) * coordDeriv k (u i) x) ≤
      3 * (3 * (2 * (C₀ ^ 2 + C₁ ^ 2 / F ^ 2) * ∫ x, ‖u i x‖ ^ 2)) := fun i => by
    refine (negSob1_sum_le hF Finset.univ fun k _ => hf i k).trans ?_
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun k _ => hfk i k).trans_eq ?_)
      (by norm_num)
    simp
  have hAs : negSob1 F (fun x => ∑ i, ∑ k, (c j i k x : ℂ) * coordDeriv k (u i) x) ≤
      108 * (C₀ ^ 2 + C₁ ^ 2 / F ^ 2) * N := by
    refine (negSob1_sum_le hF Finset.univ fun i _ => hfi i).trans ?_
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
    calc (6 : ℝ) * ∑ i, negSob1 F (fun x => ∑ k, (c j i k x : ℂ) * coordDeriv k (u i) x)
        ≤ 6 * ∑ i, 3 * (3 * (2 * (C₀ ^ 2 + C₁ ^ 2 / F ^ 2) * ∫ x, ‖u i x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hAi i) (by norm_num)
      _ = _ := by simp only [N, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
  have hBs : negSob1 F (fun x => ∑ i, (d j i x : ℂ) * u i x) ≤ 6 * (C₂ ^ 2 / F ^ 2) * N := by
    refine (negSob1_sum_le hF Finset.univ fun i _ => hg i).trans ?_
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
    calc (6 : ℝ) * ∑ i, negSob1 F (fun x => (d j i x : ℂ) * u i x)
        ≤ 6 * ∑ i, C₂ ^ 2 / F ^ 2 * ∫ x, ‖u i x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            negSob1_coeff_le hF (hd j i) (hub i) (h₂ j i)) (by norm_num)
      _ = _ := by simp only [N, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
  have h := negSob1_add_le hF hA hB
  have hE : errOp c d u j = fun x => (∑ i, ∑ k, (c j i k x : ℂ) * coordDeriv k (u i) x) +
      ∑ i, (d j i x : ℂ) * u i x := rfl
  rw [hE]
  refine h.trans ?_
  nlinarith

/-- **Inner freezing in `H¹`**: the frozen `d_F ⟨D⟩⁻³` applied to the freezing error
`E u = δ^true u - δ_F u` of the divergence (rung 4e-i's `errOp`) has
`∫ (1 + π²|ν|²) |⟨ζ⟩⁻³ d_F(ζ) 𝓕(E u)(ν)|² ≤ 3 dMConst(F, B) W² Σ_i ‖u_i‖²`,
`W² = 216 (C₀² + C₁²/F²) + 12 C₂²/F²`, for every bend with `|a₁|, |a₂|, |b| ≤ B`. With the
coefficients of the error bounded by `C x_j R` on the box, this is the `C x_j R` term. -/
theorem h1_dM_errOp_le {F a₁ a₂ b B : ℝ} (hF : 0 < F) (ha₁ : |a₁| ≤ B) (ha₂ : |a₂| ≤ B)
    (hb : |b| ≤ B) (hc : ∀ j i k, ContDiff ℝ 1 (c j i k))
    (hd : ∀ j i, Continuous (d j i)) (hu : ∀ i, ContDiff ℝ 1 (u i))
    (hus : ∀ i, HasCompactSupport (u i))
    (h₀ : ∀ j i k, ∀ x ∈ tsupport (u i), |c j i k x| ≤ C₀)
    (h₁ : ∀ j i k, ∀ x ∈ tsupport (u i), |dphi (c j i k) k x| ≤ C₁)
    (h₂ : ∀ j i, ∀ x ∈ tsupport (u i), |d j i x| ≤ C₂) :
    ∫ ν, (1 + π ^ 2 * ‖ν‖ ^ 2) * normSq6 (fun i => ((1 / jw F ν ^ 3 : ℝ) : ℂ) *
        dScatCurved F a₁ a₂ b (2 * π * ν 0) (2 * π * ν 1) (2 * π * ν 2)
          (fun j => 𝓕 (errOp c d u j) ν) i) ≤
      3 * dMConst F B * (216 * (C₀ ^ 2 + C₁ ^ 2 / F ^ 2) + 12 * (C₂ ^ 2 / F ^ 2)) *
        ∑ i, ∫ x, ‖u i x‖ ^ 2 := by
  have hub : ∀ i, IsBoxFn (u i) := fun i => isBoxFn_of_contDiff (hu i) (hus i)
  have hEb : ∀ j, IsBoxFn (errOp c d u j) := fun j => by
    have hf : ∀ i k, IsBoxFn fun x => (c j i k x : ℂ) * coordDeriv k (u i) x := fun i k =>
      (isBoxFn_coordDeriv (hu i) (hus i) k).mul_left
        (Complex.continuous_ofReal.comp (hc j i k).continuous)
    have hg : ∀ i, IsBoxFn fun x => (d j i x : ℂ) * u i x := fun i =>
      (hub i).mul_left (Complex.continuous_ofReal.comp (hd j i))
    exact (IsBoxFn.sum _ fun i _ => IsBoxFn.sum _ fun k _ => hf i k).add
      (IsBoxFn.sum _ fun i _ => hg i)
  have hI : ∀ j, Integrable fun ν => (1 / jw F ν ^ 2) * ‖𝓕 (errOp c d u j) ν‖ ^ 2 := fun j =>
    integrable_negSob1 hF (hEb j).integrable (hEb j).memLp
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hb
  have hK : 0 ≤ dMConst F B := by unfold dMConst; positivity
  have hrhs : Integrable fun ν => dMConst F B * ((1 / jw F ν ^ 2) * ‖𝓕 (errOp c d u 0) ν‖ ^ 2 +
      (1 / jw F ν ^ 2) * ‖𝓕 (errOp c d u 1) ν‖ ^ 2 +
      (1 / jw F ν ^ 2) * ‖𝓕 (errOp c d u 2) ν‖ ^ 2) :=
    (((hI 0).add (hI 1)).add (hI 2)).const_mul _
  refine (integral_mono_of_nonneg (.of_forall fun ν => ?_) hrhs (.of_forall fun ν => ?_)).trans ?_
  · have := ScatteringTensorSymbol3D.normSq6_nonneg (fun i => ((1 / jw F ν ^ 3 : ℝ) : ℂ) *
      dScatCurved F a₁ a₂ b (2 * π * ν 0) (2 * π * ν 1) (2 * π * ν 2)
        (fun j => 𝓕 (errOp c d u j) ν) i)
    simp only [Pi.zero_apply]; positivity
  · refine (dM_symbol_le hF ha₁ ha₂ hb ν _).trans (le_of_eq ?_)
    simp only [normSq3]; ring
  rw [integral_const_mul]
  have h01 : Integrable fun ν => (1 / jw F ν ^ 2) * ‖𝓕 (errOp c d u 0) ν‖ ^ 2 +
      (1 / jw F ν ^ 2) * ‖𝓕 (errOp c d u 1) ν‖ ^ 2 := (hI 0).add (hI 1)
  rw [integral_add h01 (hI 2)]
  rw [integral_add (hI 0) (hI 1)]
  have e := fun j => negSob1_errOp_le hF hc hd hu hus h₀ h₁ h₂ (C₀ := C₀) (C₁ := C₁) (C₂ := C₂) j
  have e0 := e 0; have e1 := e 1; have e2 := e 2
  unfold negSob1 at e0 e1 e2
  have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add e0 e1) e2) hK
  refine this.trans (le_of_eq ?_)
  ring

end InnerFreezing

end MathlibExt.Analysis.Scattering.GaugeOpLocal3D
