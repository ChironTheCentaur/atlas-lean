/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GaugeOpTrue3D
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Far-apart box interactions of the gauge operator (tensor rigidity rung 4f-B)

The true gauge operator `A_G^true = d^true ⟨D⟩⁻³ δ^true` of `GaugeOpTrue3D` is built from the
Fourier multipliers `pOp F K = 𝓕⁻¹ (2πiν)^K ⟨ζ⟩⁻³ 𝓕`, `|K| ≤ 2` (`⟨ζ⟩² = F² + 4π²|ν|²`).
4e-op localizes it with the inner deviation `g = β - β_F` cut off near box `j`; what is left is
the off-diagonal term `φ_j α · pOp F K ((1 - χ_j) g u)`, where `(1 - χ_j) g u` vanishes on the
`ρ`-neighbourhood of `supp φ_j`. This file bounds the sum of these terms over the boxes.

## Kernels of the single pieces

For `|K| ≤ 2` the symbol `(2πiν)^K ⟨ζ⟩⁻³` is `P(ν) ⟨ζ⟩⁻³` with a monomial quadratic `P`
(`monoQP`), so 4e-op-K's subordinated kernel `gaugeKer F P` (which was proved for every
quadratic `P`, not only for the `6 × 6` entries) is its kernel: `fourier_pieceKer`,
`norm_pieceKer_le` (`|k_K(z)| ≤ A e^{-F|z|/4} |z|⁻²`) and `norm_fderiv_pieceKer_le`
(`|∇k_K(z)| ≤ A e^{-F|z|/4} |z|⁻³`), `A = 48 + 40/F + 128/F²`. A piece with `|K| = 3` enters
only as `∂_m` of a `|K| = 2` piece (the derivative in the `H¹` norm), and off the diagonal its
kernel is `∂_m k_K`, bounded by `norm_fderiv_pieceKer_le`.

## Main results

* `pOp_eq_convOp`: `pOp F K` is convolution with `pieceKer F K` on all of `L²`.
* `farKer` (`k_K θ_ρ`, `θ_ρ = 0` on `|z| < ρ/2`, `= 1` on `|z| ≥ ρ`): differentiable, with
  `‖farKer‖₁ ≤ farT0`, `‖∇ farKer‖₁ ≤ farT1`, both `≲ e^{-Fρ/16}` (`farT0`, `farT1` explicit).
* `mulF_pOp_eq_far`: if `w = 0` on the `ρ`-neighbourhood of `{c ≠ 0}`, then
  `c · pOp F K w = c · (farKer * w)`.
* `h1_offDiag_sum` (**4f-B**): for any finite family of boxes, with pointwise overlap bounds
  `Σ_j |c_j|² ≤ N₀²`, `Σ_j ‖∇c_j‖² ≤ N₁²` and `|w_j| ≤ B |u|`,
  `Σ_j ‖c_j · pOp F K w_j‖²_{H¹} ≤ B² (4 N₀² T₀² + 6 (N₀² T₁² + N₁² T₀²)) ‖u‖²`.
  The proof uses one common majorant `|farKer| * |u|` (and `|∇farKer| * |u|`) for every box,
  so the sum needs only the overlap bound, not a box-pair Schur estimate (REVIEW_1693 (d)).

No mathematical novelty is claimed: exponential off-diagonal decay of Bessel-potential kernels is
classical (E. M. Stein, *Singular Integrals*, 1970, Ch. V); the localization follows
P. Stefanov, G. Uhlmann, A. Vasy, J. Anal. Math. 136 (2018).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.GaugeOffDiag3D

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.GaugeOpTrue3D
open MathlibExt.Analysis.Scattering.GaugeKernelFrozen3D (QP gaugeKer fourier_gaugeKer
  norm_gaugeKer_le norm_fderiv_gaugeKer_le hasFDerivAt_gaugeKer integrable_gaugeKer
  measurable_gaugeKer kerConst)
open MathlibExt.Analysis.Scattering.GaugeOpLocal3D (cmulOp cmulOp_ae fourierMult
  continuous_fourier_of_integrable norm_fourier_le conv_eq)
open MathlibExt.Analysis.Scattering.GaugePenaltyLocalization3D (jw)
open MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D (SchurKernel)
open MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D (decayProf decayProf_nonneg
  integrable_decayProf_iff integral_decayProf)
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2 (fourier_toLp_ae_eq)
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D (wSq WInt halfWeight
  measurable_halfWeight)
open MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D (wSq_le_of_weak ej)
open Set MeasureTheory Real Filter FourierTransform LineDeriv
open scoped ComplexInnerProductSpace ComplexConjugate SchwartzMap Convolution Topology

local notation "L2" => Lp (α := E3) ℂ 2 (volume : Measure E3)
local notation "𝓕₂" => Lp.fourierTransformₗᵢ E3 ℂ

/-! ## The single pieces `(2πiν)^K ⟨ζ⟩⁻³`, `|K| ≤ 2` -/

/-- The monomial `Π_{k ∈ K} (2πi ν_k)` as a quadratic polynomial (`|K| ≤ 2`; zero beyond). -/
def monoQP : List (Fin 3) → QP
  | [] => ⟨1, 0, 0⟩
  | [k] => ⟨0, fun a => if a = k then 2 * π * Complex.I else 0, 0⟩
  | [k, l] => ⟨0, 0, fun a b => if a = k ∧ b = l then (2 * π * Complex.I) ^ 2 else 0⟩
  | _ => ⟨0, 0, 0⟩

theorem monoQP_eval {K : List (Fin 3)} (hK : K.length ≤ 2) (ν : E3) :
    (monoQP K).eval ν = (K.map fun k => 2 * π * Complex.I * ((ν k : ℝ) : ℂ)).prod := by
  match K, hK with
  | [], _ => simp [monoQP, QP.eval]
  | [k], _ =>
    simp only [monoQP, QP.eval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, zero_add, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, ite_mul]
    simp
  | [k, l], _ =>
    simp only [monoQP, QP.eval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, zero_add, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    have : ∀ a b : Fin 3, (if a = k ∧ b = l then (2 * π * Complex.I) ^ 2 else 0) *
        ((ν a : ℝ) : ℂ) * ((ν b : ℝ) : ℂ) =
        if a = k then (if b = l then (2 * π * Complex.I) ^ 2 * ((ν k : ℝ) : ℂ) *
          ((ν l : ℝ) : ℂ) else 0) else 0 := by
      intro a b
      by_cases ha : a = k <;> by_cases hb : b = l <;> simp [ha, hb]
    simp only [this]
    rw [Finset.sum_eq_single k (fun a _ ha => by simp [ha]) (by simp)]
    rw [Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
    simp only [↓reduceIte]
    ring
  | _ :: _ :: _ :: _, h => simp at h

theorem size_monoQP_le (K : List (Fin 3)) : (monoQP K).size ≤ 4 * π ^ 2 := by
  have hp := pi_gt_three
  have h1 : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
    simp [abs_of_pos pi_pos]
  match K with
  | [] => simp [monoQP, QP.size]; nlinarith
  | [k] =>
    simp only [monoQP, QP.size, norm_zero, zero_add, Pi.zero_apply, Finset.sum_const_zero,
      add_zero]
    have : ∑ a : Fin 3, ‖(if a = k then 2 * π * Complex.I else 0 : ℂ)‖ = 2 * π := by
      simp only [apply_ite norm, norm_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, h1]
    rw [this]; nlinarith
  | [k, l] =>
    simp only [monoQP, QP.size, norm_zero, zero_add, Pi.zero_apply, Finset.sum_const_zero]
    have : ∑ a : Fin 3, ∑ b : Fin 3,
        ‖(if a = k ∧ b = l then (2 * π * Complex.I) ^ 2 else 0 : ℂ)‖ = 4 * π ^ 2 := by
      have e : ∀ a b : Fin 3, ‖(if a = k ∧ b = l then (2 * π * Complex.I) ^ 2 else 0 : ℂ)‖ =
          if a = k then (if b = l then 4 * π ^ 2 else 0) else 0 := by
        intro a b
        by_cases ha : a = k <;> by_cases hb : b = l <;> simp [ha, hb, norm_pow]; ring
      simp only [e]
      rw [Finset.sum_eq_single k (fun a _ ha => by simp [ha]) (by simp)]
      rw [Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
      simp only [↓reduceIte]
    rw [this]
  | _ :: _ :: _ :: _ =>
    simp only [monoQP, QP.size, norm_zero, Pi.zero_apply, Finset.sum_const_zero, add_zero]
    positivity

/-- The kernel of the piece `(2πiν)^K ⟨ζ⟩⁻³`. -/
def pieceKer (F : ℝ) (K : List (Fin 3)) : E3 → ℂ := gaugeKer F (monoQP K)

/-- The piece constant `48 + 40/F + 128/F²`. -/
def pieceA (F : ℝ) : ℝ := 48 + 40 / F + 128 / F ^ 2

theorem pieceA_pos {F : ℝ} (hF : 0 < F) : 0 < pieceA F := by unfold pieceA; positivity

theorem kerConst_monoQP_le {F : ℝ} (hF : 0 < F) (K : List (Fin 3)) :
    kerConst F (monoQP K) ≤ pieceA F := by
  unfold kerConst pieceA
  have h4 : 0 < 4 * π ^ 2 := by positivity
  have hA : 0 ≤ 48 + 40 / F + 128 / F ^ 2 := by positivity
  calc (monoQP K).size / (4 * π ^ 2) * (48 + 40 / F + 128 / F ^ 2)
      ≤ (4 * π ^ 2) / (4 * π ^ 2) * (48 + 40 / F + 128 / F ^ 2) := by
        gcongr; exact size_monoQP_le K
    _ = _ := by rw [div_self h4.ne', one_mul]

/-- **Fourier transform of a piece**: `𝓕 k_K = (2πiν)^K ⟨ζ⟩⁻³`, the symbol `msym` of `pOp`. -/
theorem fourier_pieceKer {F : ℝ} (hF : 0 < F) {K : List (Fin 3)} (hK : K.length ≤ 2) (ν : E3) :
    𝓕 (pieceKer F K) ν = msym F K ν := by
  rw [pieceKer, fourier_gaugeKer hF, monoQP_eval hK, msym, weight_jw]

/-- **Decay of a piece**: `|k_K(z)| ≤ A e^{-F|z|/4} |z|⁻²`. -/
theorem norm_pieceKer_le {F : ℝ} (hF : 0 < F) (K : List (Fin 3)) (z : E3) :
    ‖pieceKer F K z‖ ≤ pieceA F * decayProf (F / 4) 2 z :=
  (norm_gaugeKer_le hF _ z).trans
    (mul_le_mul_of_nonneg_right (kerConst_monoQP_le hF K) (decayProf_nonneg _ _ _))

/-- **Decay of the gradient of a piece** (the off-diagonal kernel of the `|K| + 1` piece):
`|∇k_K(z)| ≤ A e^{-F|z|/4} |z|⁻³`. -/
theorem norm_fderiv_pieceKer_le {F : ℝ} (hF : 0 < F) (K : List (Fin 3)) {z : E3} (hz : z ≠ 0) :
    ‖fderiv ℝ (pieceKer F K) z‖ ≤ pieceA F * decayProf (F / 4) 3 z :=
  (norm_fderiv_gaugeKer_le hF _ hz).trans
    (mul_le_mul_of_nonneg_right (kerConst_monoQP_le hF K) (decayProf_nonneg _ _ _))

theorem hasFDerivAt_pieceKer {F : ℝ} (hF : 0 < F) (K : List (Fin 3)) {z : E3} (hz : z ≠ 0) :
    HasFDerivAt (pieceKer F K) (fderiv ℝ (pieceKer F K) z) z :=
  (hasFDerivAt_gaugeKer hF _ hz).differentiableAt.hasFDerivAt

theorem pieceKer_zero (F : ℝ) (K : List (Fin 3)) : pieceKer F K 0 = 0 := by
  simp [pieceKer, gaugeKer]

/-! ## Convolution operators with integrable kernels -/

section Conv

variable {G : E3 → ℂ}

/-- The real part of `G(x - y)` as a Schur kernel, majorized by `‖G‖`. -/
theorem schurRe (hGm : Measurable G) (hG : Integrable G) :
    SchurKernel (fun x y => (G (x - y)).re) (fun z => ‖G z‖) where
  meas := Complex.measurable_re.comp (hGm.comp (measurable_fst.sub measurable_snd))
  int := hG.norm
  le _ _ := Complex.abs_re_le_norm _

theorem schurIm (hGm : Measurable G) (hG : Integrable G) :
    SchurKernel (fun x y => (G (x - y)).im) (fun z => ‖G z‖) where
  meas := Complex.measurable_im.comp (hGm.comp (measurable_fst.sub measurable_snd))
  int := hG.norm
  le _ _ := Complex.abs_im_le_norm _

/-- Convolution with an integrable measurable kernel, `u ↦ ∫ G(x - y) u(y) dy`, on `L²`. -/
def convOp (hGm : Measurable G) (hG : Integrable G) : L2 →L[ℂ] L2 :=
  (schurRe hGm hG).op + Complex.I • (schurIm hGm hG).op

theorem convOp_ae (hGm : Measurable G) (hG : Integrable G) (u : L2) :
    (convOp hGm hG u : E3 → ℂ) =ᵐ[volume] fun x =>
      (∫ y, (((G (x - y)).re : ℝ) : ℂ) * u y) +
        Complex.I * ∫ y, (((G (x - y)).im : ℝ) : ℂ) * u y := by
  have e1 := (schurRe hGm hG).op_ae u
  have e2 := (schurIm hGm hG).op_ae u
  have e3 := Lp.coeFn_add ((schurRe hGm hG).op u) (Complex.I • (schurIm hGm hG).op u)
  have e4 := Lp.coeFn_smul Complex.I ((schurIm hGm hG).op u)
  have hop : convOp hGm hG u = (schurRe hGm hG).op u + Complex.I • (schurIm hGm hG).op u := rfl
  rw [hop]
  filter_upwards [e1, e2, e3, e4] with x h1 h2 h3 h4
  rw [h3, Pi.add_apply, h4, Pi.smul_apply, h1, h2, smul_eq_mul]

/-- On a Schwartz input, `convOp` is the classical integral. -/
theorem convOp_toLp_ae (hGm : Measurable G) (hG : Integrable G) (ψ : 𝓢(E3, ℂ)) :
    (convOp hGm hG (ψ.toLp 2) : E3 → ℂ) =ᵐ[volume] fun x => ∫ y, G (x - y) * ψ y := by
  have hψ := ψ.coeFn_toLp 2 (volume : Measure E3)
  have hbd : ∀ᵐ y ∂(volume : Measure E3), ‖ψ y‖ ≤ SchwartzMap.seminorm ℝ 0 0 ψ :=
    Eventually.of_forall fun y => SchwartzMap.norm_le_seminorm ℝ ψ y
  have hre : ∀ x, Integrable fun y => (((G (x - y)).re : ℝ) : ℂ) * ψ y := fun x =>
    (hG.comp_sub_left x).re.ofReal.mul_bdd ψ.continuous.aestronglyMeasurable hbd
  have him : ∀ x, Integrable fun y => (((G (x - y)).im : ℝ) : ℂ) * ψ y := fun x =>
    (hG.comp_sub_left x).im.ofReal.mul_bdd ψ.continuous.aestronglyMeasurable hbd
  filter_upwards [convOp_ae hGm hG (ψ.toLp 2)] with x h1
  rw [h1]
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

theorem fourier_convOp_toLp (hGm : Measurable G) (hG : Integrable G) (ψ : 𝓢(E3, ℂ)) :
    𝓕₂ (convOp hGm hG (ψ.toLp 2)) = fourierMult hG (𝓕₂ (ψ.toLp 2)) := by
  have hae := convOp_toLp_ae hGm hG ψ
  rw [conv_eq] at hae
  obtain ⟨f, hf⟩ : ∃ f : E3 → ℂ,
      f = (ψ : E3 → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] G := ⟨_, rfl⟩
  rw [← hf] at hae
  have hint : Integrable f := hf ▸ ψ.integrable.integrable_convolution _ hG
  have hmem : MemLp f 2 volume := MemLp.ae_eq hae (Lp.memLp _)
  have hop : convOp hGm hG (ψ.toLp 2) = hmem.toLp f := by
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

/-- **Convolution = Fourier multiplier `𝓕 G` on all of `L²`.** -/
theorem fourier_convOp (hGm : Measurable G) (hG : Integrable G) (u : L2) :
    𝓕₂ (convOp hGm hG u) = fourierMult hG (𝓕₂ u) := by
  have hd := SchwartzMap.denseRange_toLpCLM (F := ℂ) (E := E3) (p := 2)
      (μ := (volume : Measure E3)) ENNReal.ofNat_ne_top
  have key := hd.equalizer
    (g := fun u : L2 => 𝓕₂ (convOp hGm hG u)) (h := fun u : L2 => fourierMult hG (𝓕₂ u))
    ((𝓕₂).continuous.comp (convOp hGm hG).continuous)
    ((fourierMult hG).continuous.comp (𝓕₂).continuous)
    (funext fun ψ => by
      simp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]
      exact fourier_convOp_toLp hGm hG ψ)
  exact congrFun key u

theorem fourier_convOp_ae (hGm : Measurable G) (hG : Integrable G) (u : L2) :
    ((𝓕₂ (convOp hGm hG u) : L2) : E3 → ℂ) =ᵐ[volume] fun ν => 𝓕 G ν * (𝓕₂ u : L2) ν := by
  rw [fourier_convOp hGm hG]
  exact cmulOp_ae _ _ _

end Conv

/-! ## `pOp` is convolution with the piece kernel -/

theorem measurable_pieceKer {F : ℝ} (hF : 0 < F) (K : List (Fin 3)) :
    Measurable (pieceKer F K) := measurable_gaugeKer hF _

theorem integrable_pieceKer {F : ℝ} (hF : 0 < F) (K : List (Fin 3)) :
    Integrable (pieceKer F K) := integrable_gaugeKer hF _

/-- **`pOp F K` is convolution with `k_K`** (`|K| ≤ 2`), on all of `L²`. -/
theorem pOp_eq_convOp {F : ℝ} (hF : 1 ≤ F) {K : List (Fin 3)} (hK : K.length ≤ 2) (v : L2) :
    pOp F K v = convOp (measurable_pieceKer (F := F) (by linarith) K)
      (integrable_pieceKer (F := F) (by linarith) K) v := by
  have hF0 : (0 : ℝ) < F := by linarith
  apply (𝓕₂).injective
  refine Lp.ext ?_
  refine (fourier_pOp_ae hF (by omega) v).trans ((fourier_convOp_ae _ _ v).trans ?_).symm
  exact Eventually.of_forall fun ν => by simp only [fourier_pieceKer hF0 hK]


/-! ## The radial cut-off `θ_ρ` -/

theorem deriv_smoothTransition_eq_zero {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) :
    deriv Real.smoothTransition t = 0 := by
  simp only [mem_Ioo, not_and_or, not_lt] at ht
  rcases ht with ht | ht
  · refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => ?_)
    rw [Real.smoothTransition.zero_of_nonpos ht]; exact Real.smoothTransition.nonneg s
  · refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun s => ?_)
    rw [Real.smoothTransition.one_of_one_le ht]; exact Real.smoothTransition.le_one s

theorem exists_deriv_smoothTransition_le :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ t, |deriv Real.smoothTransition t| ≤ S := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · exact (hC t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _)
  · rw [deriv_smoothTransition_eq_zero ht, abs_zero]; exact le_max_right _ _

/-- A bound for the derivative of Mathlib's `Real.smoothTransition` (an absolute constant). -/
def stS : ℝ := Classical.choose exists_deriv_smoothTransition_le

theorem stS_nonneg : 0 ≤ stS := (Classical.choose_spec exists_deriv_smoothTransition_le).1

theorem abs_deriv_smoothTransition_le (t : ℝ) : |deriv Real.smoothTransition t| ≤ stS :=
  (Classical.choose_spec exists_deriv_smoothTransition_le).2 t

/-- The argument `(4|z|²/ρ² - 1)/3`: `≤ 0` for `|z| ≤ ρ/2`, `≥ 1` for `|z| ≥ ρ`. -/
def thArg (ρ : ℝ) (z : E3) : ℝ := (4 * ‖z‖ ^ 2 / ρ ^ 2 - 1) / 3

/-- The radial cut-off `θ_ρ(z) = smoothTransition((4|z|²/ρ² - 1)/3)`. -/
def theta (ρ : ℝ) (z : E3) : ℝ := Real.smoothTransition (thArg ρ z)

theorem theta_nonneg (ρ : ℝ) (z : E3) : 0 ≤ theta ρ z := Real.smoothTransition.nonneg _

theorem theta_le_one (ρ : ℝ) (z : E3) : theta ρ z ≤ 1 := Real.smoothTransition.le_one _

theorem theta_eq_zero {ρ : ℝ} (hρ : 0 < ρ) {z : E3} (hz : ‖z‖ ≤ ρ / 2) : theta ρ z = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  unfold thArg
  have h1 : ‖z‖ ^ 2 ≤ (ρ / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
  have h2 : 4 * ‖z‖ ^ 2 / ρ ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  linarith

theorem theta_eq_one {ρ : ℝ} (hρ : 0 < ρ) {z : E3} (hz : ρ ≤ ‖z‖) : theta ρ z = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  unfold thArg
  have h1 : ρ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hρ.le hz 2
  have h2 : 4 ≤ 4 * ‖z‖ ^ 2 / ρ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  linarith

/-- The derivative of `θ_ρ`. -/
def thetaD (ρ : ℝ) (z : E3) : E3 →L[ℝ] ℝ :=
  deriv Real.smoothTransition (thArg ρ z) • ((4 / (3 * ρ ^ 2) * 2) • innerSL ℝ z)

theorem hasFDerivAt_theta (ρ : ℝ) (z : E3) : HasFDerivAt (theta ρ) (thetaD ρ z) z := by
  have hn : HasFDerivAt (fun x : E3 => ‖x‖ ^ 2) (2 • innerSL ℝ z) z := by
    simpa using (hasFDerivAt_id z).norm_sq
  have ha : HasFDerivAt (thArg ρ) ((4 / (3 * ρ ^ 2) * 2) • innerSL ℝ z) z := by
    have h1 := ((hn.const_mul (4 / ρ ^ 2)).sub_const 1).const_mul (1 / 3)
    convert h1 using 1
    · funext x; simp only [thArg]; ring
    · ext v; simp [nsmul_eq_mul, innerSL_apply_apply]
      field_simp
  have hs : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (thArg ρ z))
      (thArg ρ z) :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _ |>.hasDerivAt
  exact hs.comp_hasFDerivAt z ha

theorem norm_thetaD_le {ρ : ℝ} (hρ : 0 < ρ) (z : E3) : ‖thetaD ρ z‖ ≤ 3 * stS / ρ := by
  by_cases hz : thArg ρ z ∈ Ioo (0 : ℝ) 1
  · have hr : ‖z‖ < ρ := by
      by_contra h
      push Not at h
      have := theta_eq_one hρ h
      simp only [theta] at this
      exact (Real.smoothTransition.lt_one_of_lt_one hz.2).ne this
    rw [thetaD, norm_smul, norm_smul, Real.norm_eq_abs]
    have hi : ‖innerSL ℝ z‖ = ‖z‖ := innerSL_apply_norm ℝ z
    rw [hi, Real.norm_of_nonneg (by positivity)]
    have hS := abs_deriv_smoothTransition_le (thArg ρ z)
    have hS0 := stS_nonneg
    calc |deriv Real.smoothTransition (thArg ρ z)| * (4 / (3 * ρ ^ 2) * 2 * ‖z‖)
        ≤ stS * (4 / (3 * ρ ^ 2) * 2 * ρ) := by
          gcongr
      _ = 8 * stS / (3 * ρ) := by field_simp; ring
      _ ≤ 3 * stS / ρ := by
          rw [div_le_div_iff₀ (by positivity) hρ]; nlinarith [stS_nonneg]
  · rw [thetaD, deriv_smoothTransition_eq_zero hz, zero_smul, norm_zero]
    exact div_nonneg (mul_nonneg (by norm_num) stS_nonneg) hρ.le

/-! ## The far kernel `k_K θ_ρ` -/

/-- The far part of the piece kernel, `k_K(z) θ_ρ(z)`: zero for `|z| ≤ ρ/2`, `= k_K` for
`|z| ≥ ρ`. -/
def farKer (F ρ : ℝ) (K : List (Fin 3)) (z : E3) : ℂ := (theta ρ z : ℂ) * pieceKer F K z

theorem farKer_eq_zero {F ρ : ℝ} (hρ : 0 < ρ) (K : List (Fin 3)) {z : E3} (hz : ‖z‖ ≤ ρ / 2) :
    farKer F ρ K z = 0 := by simp [farKer, theta_eq_zero hρ hz]

theorem farKer_eq {F ρ : ℝ} (hρ : 0 < ρ) (K : List (Fin 3)) {z : E3} (hz : ρ ≤ ‖z‖) :
    farKer F ρ K z = pieceKer F K z := by simp [farKer, theta_eq_one hρ hz]

/-- The derivative of the far kernel (product rule off `0`, zero near `0`). -/
def farKerD (F ρ : ℝ) (K : List (Fin 3)) (z : E3) : E3 →L[ℝ] ℂ :=
  if ‖z‖ < ρ / 2 then 0 else
    (theta ρ z : ℂ) • fderiv ℝ (pieceKer F K) z +
      pieceKer F K z • (Complex.ofRealCLM.comp (thetaD ρ z))

theorem hasFDerivAt_farKer {F ρ : ℝ} (hF : 0 < F) (hρ : 0 < ρ) (K : List (Fin 3)) (z : E3) :
    HasFDerivAt (farKer F ρ K) (farKerD F ρ K z) z := by
  by_cases hz : ‖z‖ < ρ / 2
  · simp only [farKerD, hz, ↓reduceIte]
    refine (hasFDerivAt_const (0 : ℂ) z).congr_of_eventuallyEq ?_
    have hb : Metric.ball (0 : E3) (ρ / 2) ∈ 𝓝 z :=
      Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; exact hz)
    filter_upwards [hb] with x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact farKer_eq_zero hρ K hx.le
  · simp only [farKerD, hz, ↓reduceIte]
    have hz0 : z ≠ 0 := by
      intro h; rw [h, norm_zero] at hz; exact hz (by positivity)
    have ht : HasFDerivAt (fun x => (theta ρ x : ℂ)) (Complex.ofRealCLM.comp (thetaD ρ z)) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z (hasFDerivAt_theta ρ z)
    exact ht.mul (hasFDerivAt_pieceKer hF K hz0)

theorem differentiable_farKer {F ρ : ℝ} (hF : 0 < F) (hρ : 0 < ρ) (K : List (Fin 3)) :
    Differentiable ℝ (farKer F ρ K) := fun z => (hasFDerivAt_farKer hF hρ K z).differentiableAt

theorem fderiv_farKer {F ρ : ℝ} (hF : 0 < F) (hρ : 0 < ρ) (K : List (Fin 3)) (z : E3) :
    fderiv ℝ (farKer F ρ K) z = farKerD F ρ K z := (hasFDerivAt_farKer hF hρ K z).fderiv

/-- `e^{-F r/4} r^{-p} ≤ (2/ρ)^p e^{-Fρ/16} e^{-F r/8}` for `r ≥ ρ/2`. -/
theorem decayProf_far_le {F ρ p : ℝ} (hF : 0 < F) (hρ : 0 < ρ) (hp : 0 ≤ p) {z : E3}
    (hz : ρ / 2 ≤ ‖z‖) :
    decayProf (F / 4) p z ≤ (2 / ρ) ^ p * exp (-(F * ρ / 16)) * decayProf (F / 8) 0 z := by
  have hr : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz
  unfold decayProf
  rw [neg_zero, rpow_zero, mul_one]
  have h1 : ‖z‖ ^ (-p) ≤ (2 / ρ) ^ p := by
    rw [rpow_neg hr.le, ← inv_rpow hr.le]
    refine rpow_le_rpow (by positivity) ?_ hp
    rw [inv_le_comm₀ hr (by positivity), inv_div]; exact hz
  have h2 : exp (-(F / 4) * ‖z‖) ≤ exp (-(F * ρ / 16)) * exp (-(F / 8) * ‖z‖) := by
    rw [← exp_add]; refine exp_le_exp.2 ?_; nlinarith
  calc exp (-(F / 4) * ‖z‖) * ‖z‖ ^ (-p)
      ≤ (exp (-(F * ρ / 16)) * exp (-(F / 8) * ‖z‖)) * (2 / ρ) ^ p :=
        mul_le_mul h2 h1 (rpow_nonneg hr.le _) (by positivity)
    _ = _ := by ring

theorem integrable_decayProf_zero {c : ℝ} (hc : 0 < c) : Integrable (decayProf c 0 : E3 → ℝ) :=
  (integrable_decayProf_iff hc).2 (by norm_num)

theorem integral_decayProf_zero {c : ℝ} (hc : 0 < c) :
    ∫ z : E3, decayProf c 0 z = 8 * π / c ^ 3 := by
  rw [integral_decayProf hc (by norm_num), show (0 : ℝ) - 3 = -3 by norm_num,
    show (3 : ℝ) - 0 = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_two,
    show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, rpow_intCast, zpow_neg]
  field_simp; norm_num

/-- `∫ e^{-F|z|/8} dz = 8π (8/F)³`. -/
def expMass (F : ℝ) : ℝ := 8 * π / (F / 8) ^ 3

/-- **`L¹` mass of the far kernel**: `T₀ = A (2/ρ)² e^{-Fρ/16} · 8π(8/F)³`. -/
def farT0 (F ρ : ℝ) : ℝ := pieceA F * (2 / ρ) ^ (2 : ℝ) * exp (-(F * ρ / 16)) * expMass F

/-- **`L¹` mass of the far kernel's gradient**:
`T₁ = A ((2/ρ)³ + (2/ρ)² · 3 stS/ρ) e^{-Fρ/16} · 8π(8/F)³`. -/
def farT1 (F ρ : ℝ) : ℝ :=
  pieceA F * ((2 / ρ) ^ (3 : ℝ) + (2 / ρ) ^ (2 : ℝ) * (3 * stS / ρ)) * exp (-(F * ρ / 16)) *
    expMass F

theorem norm_farKer_le {F ρ : ℝ} (hF : 0 < F) (hρ : 0 < ρ) (K : List (Fin 3)) (z : E3) :
    ‖farKer F ρ K z‖ ≤ pieceA F * (2 / ρ) ^ (2 : ℝ) * exp (-(F * ρ / 16)) *
      decayProf (F / 8) 0 z := by
  by_cases hz : ‖z‖ ≤ ρ / 2
  · rw [farKer_eq_zero hρ K hz, norm_zero]
    have := decayProf_nonneg (F / 8) 0 z
    have := pieceA_pos hF
    positivity
  · push Not at hz
    rw [farKer, norm_mul, Complex.norm_real, Real.norm_of_nonneg (theta_nonneg ρ z)]
    have h1 := norm_pieceKer_le hF K z
    have h2 := decayProf_far_le hF hρ (p := 2) (by norm_num) hz.le
    have hA := pieceA_pos hF
    calc theta ρ z * ‖pieceKer F K z‖ ≤ 1 * (pieceA F * decayProf (F / 4) 2 z) :=
          mul_le_mul (theta_le_one ρ z) h1 (norm_nonneg _) zero_le_one
      _ ≤ pieceA F * ((2 / ρ) ^ (2 : ℝ) * exp (-(F * ρ / 16)) * decayProf (F / 8) 0 z) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left h2 hA.le
      _ = _ := by ring

theorem norm_farKerD_le {F ρ : ℝ} (hF : 0 < F) (hρ : 0 < ρ) (K : List (Fin 3)) (z : E3) :
    ‖farKerD F ρ K z‖ ≤ pieceA F * ((2 / ρ) ^ (3 : ℝ) + (2 / ρ) ^ (2 : ℝ) * (3 * stS / ρ)) *
      exp (-(F * ρ / 16)) * decayProf (F / 8) 0 z := by
  have hA := pieceA_pos hF
  have hS := stS_nonneg
  have hd := decayProf_nonneg (F / 8) 0 z
  by_cases hz : ‖z‖ < ρ / 2
  · simp only [farKerD, hz, ↓reduceIte, norm_zero]
    refine mul_nonneg (mul_nonneg (mul_nonneg hA.le (add_nonneg (by positivity)
      (mul_nonneg (by positivity) (div_nonneg (mul_nonneg (by norm_num) hS) hρ.le))))
      (exp_pos _).le) hd
  · simp only [farKerD, hz, ↓reduceIte]
    push Not at hz
    have hz0 : z ≠ 0 := by
      intro h; rw [h, norm_zero] at hz; linarith
    have h1 := norm_fderiv_pieceKer_le hF K hz0
    have h0 := norm_pieceKer_le hF K z
    have e3 := decayProf_far_le hF hρ (p := 3) (by norm_num) hz
    have e2 := decayProf_far_le hF hρ (p := 2) (by norm_num) hz
    have hθ : ‖((theta ρ z : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (theta_nonneg ρ z)]; exact theta_le_one ρ z
    have hD : ‖Complex.ofRealCLM.comp (thetaD ρ z)‖ ≤ 3 * stS / ρ := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [Complex.ofRealCLM_norm, one_mul]; exact norm_thetaD_le hρ z
    calc ‖(theta ρ z : ℂ) • fderiv ℝ (pieceKer F K) z +
          pieceKer F K z • (Complex.ofRealCLM.comp (thetaD ρ z))‖
        ≤ 1 * (pieceA F * decayProf (F / 4) 3 z) +
            (pieceA F * decayProf (F / 4) 2 z) * (3 * stS / ρ) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul]; exact mul_le_mul hθ h1 (norm_nonneg _) zero_le_one
          · rw [norm_smul]
            exact mul_le_mul h0 hD (norm_nonneg _) (mul_nonneg hA.le (decayProf_nonneg _ _ _))
      _ ≤ 1 * (pieceA F * ((2 / ρ) ^ (3 : ℝ) * exp (-(F * ρ / 16)) * decayProf (F / 8) 0 z)) +
            (pieceA F * ((2 / ρ) ^ (2 : ℝ) * exp (-(F * ρ / 16)) * decayProf (F / 8) 0 z)) *
              (3 * stS / ρ) := by gcongr
      _ = _ := by ring

theorem measurable_farKer {F ρ : ℝ} (hF : 0 < F) (hρ : 0 < ρ) (K : List (Fin 3)) :
    Measurable (farKer F ρ K) := (differentiable_farKer hF hρ K).continuous.measurable

theorem integrable_farKer {F ρ : ℝ} (hF : 0 < F) (hρ : 0 < ρ) (K : List (Fin 3)) :
    Integrable (farKer F ρ K) :=
  ((integrable_decayProf_zero (by positivity : 0 < F / 8)).const_mul _).mono'
    (measurable_farKer hF hρ K).aestronglyMeasurable
    (Eventually.of_forall fun z => norm_farKer_le hF hρ K z)

theorem integrable_fderiv_farKer {F ρ : ℝ} (hF : 0 < F) (hρ : 0 < ρ) (K : List (Fin 3)) :
    Integrable (fderiv ℝ (farKer F ρ K)) :=
  ((integrable_decayProf_zero (by positivity : 0 < F / 8)).const_mul _).mono'
    (measurable_fderiv ℝ _).aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [fderiv_farKer hF hρ K]; exact norm_farKerD_le hF hρ K z)

theorem integral_decay_eq {F : ℝ} (hF : 0 < F) :
    ∫ z : E3, decayProf (F / 8) 0 z = expMass F := integral_decayProf_zero (by positivity)

theorem integral_norm_farKer_le {F ρ : ℝ} (hF : 0 < F) (hρ : 0 < ρ) (K : List (Fin 3)) :
    ∫ z, ‖farKer F ρ K z‖ ≤ farT0 F ρ := by
  have hi := (integrable_decayProf_zero (by positivity : 0 < F / 8)).const_mul
    (pieceA F * (2 / ρ) ^ (2 : ℝ) * exp (-(F * ρ / 16)))
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hi
    (Eventually.of_forall fun z => norm_farKer_le hF hρ K z)).trans_eq ?_
  rw [integral_const_mul, integral_decay_eq hF, farT0]

theorem integral_norm_fderiv_farKer_le {F ρ : ℝ} (hF : 0 < F) (hρ : 0 < ρ)
    (K : List (Fin 3)) : ∫ z, ‖fderiv ℝ (farKer F ρ K) z‖ ≤ farT1 F ρ := by
  have hi := (integrable_decayProf_zero (by positivity : 0 < F / 8)).const_mul
    (pieceA F * ((2 / ρ) ^ (3 : ℝ) + (2 / ρ) ^ (2 : ℝ) * (3 * stS / ρ)) * exp (-(F * ρ / 16)))
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hi
    (Eventually.of_forall fun z => by
      change ‖fderiv ℝ (farKer F ρ K) z‖ ≤ _
      rw [fderiv_farKer hF hρ K]; exact norm_farKerD_le hF hρ K z)).trans_eq ?_
  rw [integral_const_mul, integral_decay_eq hF, farT1]

/-- The kernel `∂_m (k_K θ_ρ)`. -/
def farKerP (F ρ : ℝ) (K : List (Fin 3)) (m : Fin 3) (z : E3) : ℂ :=
  fderiv ℝ (farKer F ρ K) z (ej m)

theorem measurable_farKerP (F ρ : ℝ) (K : List (Fin 3)) (m : Fin 3) :
    Measurable (farKerP F ρ K m) := measurable_fderiv_apply_const ℝ _ _

theorem integrable_farKerP {F ρ : ℝ} (hF : 0 < F) (hρ : 0 < ρ) (K : List (Fin 3))
    (m : Fin 3) : Integrable (farKerP F ρ K m) :=
  (integrable_fderiv_farKer hF hρ K).apply_continuousLinearMap (ej m)

theorem norm_ej (m : Fin 3) : ‖ej m‖ = 1 := by rw [ej, PiLp.norm_single, norm_one]

theorem norm_farKerP_le (F ρ : ℝ) (K : List (Fin 3)) (m : Fin 3) (z : E3) :
    ‖farKerP F ρ K m z‖ ≤ ‖fderiv ℝ (farKer F ρ K) z‖ :=
  ((fderiv ℝ (farKer F ρ K) z).le_opNorm _).trans_eq (by rw [norm_ej, mul_one])

/-- `𝓕 (∂_m k) = 2πi ν_m 𝓕 k` for the far kernel. -/
theorem fourier_farKerP {F ρ : ℝ} (hF : 0 < F) (hρ : 0 < ρ) (K : List (Fin 3)) (m : Fin 3)
    (ν : E3) :
    𝓕 (farKerP F ρ K m) ν = 2 * π * Complex.I * ((ν m : ℝ) : ℂ) * 𝓕 (farKer F ρ K) ν := by
  have hd1 := integrable_fderiv_farKer hF hρ K
  unfold farKerP
  rw [← Real.fourier_continuousLinearMap_apply hd1,
    Real.fourier_fderiv (integrable_farKer hF hρ K) (differentiable_farKer hF hρ K) hd1]
  have hi : (innerSL ℝ ν) (ej m) = ν m := by
    rw [innerSL_apply_apply]; simp [ej, EuclideanSpace.inner_single_right]
  simp [VectorFourier.fourierSMulRight_apply, hi]
  ring

/-- **The far convolution has the weak derivative `∂_m k * w`.** -/
theorem hasD_farConv {F ρ : ℝ} (hF : 0 < F) (hρ : 0 < ρ) (K : List (Fin 3)) (m : Fin 3)
    (w : L2) :
    HasD m (convOp (measurable_farKer hF hρ K) (integrable_farKer hF hρ K) w)
      (convOp (measurable_farKerP F ρ K m) (integrable_farKerP hF hρ K m) w) := by
  unfold HasD
  filter_upwards [fourier_convOp_ae (measurable_farKer hF hρ K) (integrable_farKer hF hρ K) w,
    fourier_convOp_ae (measurable_farKerP F ρ K m) (integrable_farKerP hF hρ K m) w]
    with ν h1 h2
  rw [h2, h1, fourier_farKerP hF hρ K m ν]; ring

/-! ## The cut identity: `c · pOp w = c · (farKer * w)` off the `ρ`-neighbourhood -/

/-- **Only the far kernel sees `w`.** If `w = 0` a.e. on the `ρ`-ball around every point where
`c ≠ 0`, then `c · pOp F K w = c · (k_K θ_ρ * w)`. -/
theorem mulF_pOp_eq_far {F ρ : ℝ} (hF : 1 ≤ F) (hρ : 0 < ρ) {K : List (Fin 3)}
    (hK : K.length ≤ 2) {c : E3 → ℂ} (hc : IsBdd c) {w : L2}
    (hsep : ∀ x, c x ≠ 0 → ∀ᵐ y ∂(volume : Measure E3), ‖x - y‖ < ρ → w y = 0) :
    mulF c (pOp F K w) =
      mulF c (convOp (measurable_farKer (F := F) (by linarith) hρ K)
        (integrable_farKer (F := F) (by linarith) hρ K) w) := by
  have hF0 : (0 : ℝ) < F := by linarith
  rw [pOp_eq_convOp hF hK]
  refine Lp.ext ?_
  filter_upwards [mulF_ae hc (convOp (measurable_pieceKer hF0 K) (integrable_pieceKer hF0 K) w),
    mulF_ae hc (convOp (measurable_farKer hF0 hρ K) (integrable_farKer hF0 hρ K) w),
    convOp_ae (measurable_pieceKer hF0 K) (integrable_pieceKer hF0 K) w,
    convOp_ae (measurable_farKer hF0 hρ K) (integrable_farKer hF0 hρ K) w] with x h1 h2 h3 h4
  rw [h1, h2]
  by_cases hcx : c x = 0
  · simp [hcx]
  congr 1
  rw [h3, h4]
  have key : ∀ᵐ y ∂(volume : Measure E3),
      w y = 0 ∨ farKer F ρ K (x - y) = pieceKer F K (x - y) := by
    filter_upwards [hsep x hcx] with y hy
    by_cases hxy : ‖x - y‖ < ρ
    · exact Or.inl (hy hxy)
    · push Not at hxy; exact Or.inr (farKer_eq hρ K hxy)
  have c1 : ∫ y, (((pieceKer F K (x - y)).re : ℝ) : ℂ) * w y =
      ∫ y, (((farKer F ρ K (x - y)).re : ℝ) : ℂ) * w y := by
    refine integral_congr_ae ?_
    filter_upwards [key] with y hy
    rcases hy with hy | hy
    · simp [hy]
    · rw [hy]
  have c2 : ∫ y, (((pieceKer F K (x - y)).im : ℝ) : ℂ) * w y =
      ∫ y, (((farKer F ρ K (x - y)).im : ℝ) : ℂ) * w y := by
    refine integral_congr_ae ?_
    filter_upwards [key] with y hy
    rcases hy with hy | hy
    · simp [hy]
    · rw [hy]
  rw [c1, c2]


/-! ## One common majorant for every box -/

/-- `|u|` as an element of `L²`. -/
def uabs (u : L2) : L2 := ((Lp.memLp u).norm.ofReal (K := ℂ)).toLp _

theorem uabs_ae (u : L2) : (uabs u : E3 → ℂ) =ᵐ[volume] fun x => ((‖u x‖ : ℝ) : ℂ) :=
  MemLp.coeFn_toLp _

theorem norm_uabs_le (u : L2) : ‖uabs u‖ ≤ ‖u‖ := by
  have h := Lp.norm_le_mul_norm_of_ae_le_mul (c := 1) (f := uabs u) (g := u) (by
    filter_upwards [uabs_ae u] with x hx
    rw [hx, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), one_mul])
  rwa [one_mul] at h

/-- For a.e. `x`, `y ↦ k(x - y) |u(y)|` is integrable (`k ∈ L¹`, `u ∈ L²`). -/
theorem ae_integrable_conv {k : E3 → ℝ} (hkm : Measurable k) (hk : Integrable k)
    (hk0 : ∀ z, 0 ≤ k z) (u : L2) :
    ∀ᵐ x ∂(volume : Measure E3), Integrable fun y => k (x - y) * ‖u y‖ := by
  have hu2 : Integrable fun y => ‖(u : E3 → ℂ) y‖ ^ 2 :=
    (Lp.memLp u).integrable_norm_pow (by norm_num)
  have hp := (MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D.integrable_shear hk
    hu2).1
  filter_upwards [hp.prod_right_ae] with x hx
  have hkx : Integrable fun y => k (x - y) := hk.comp_sub_left x
  refine ((hkx.add hx).div_const 2).mono'
    ((hkm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable u).norm) (Eventually.of_forall fun y => ?_)
  have h0 := hk0 (x - y)
  have hu := norm_nonneg ((u : E3 → ℂ) y)
  rw [Real.norm_of_nonneg (mul_nonneg h0 hu)]
  change k (x - y) * ‖(u : E3 → ℂ) y‖ ≤ (k (x - y) + k (x - y) * ‖(u : E3 → ℂ) y‖ ^ 2) / 2
  nlinarith [mul_nonneg h0 (sq_nonneg (‖(u : E3 → ℂ) y‖ - 1))]

/-- The Schur kernel `k(x - y)` of a nonnegative integrable profile. -/
theorem schurProf {k : E3 → ℝ} (hkm : Measurable k) (hk : Integrable k) (hk0 : ∀ z, 0 ≤ k z) :
    SchurKernel (fun x y => k (x - y)) k where
  meas := hkm.comp (measurable_fst.sub measurable_snd)
  int := hk
  le x y := by rw [abs_of_nonneg (hk0 _)]

/-- The common majorant `Y = k * |u|`. -/
def majOp {k : E3 → ℝ} (hkm : Measurable k) (hk : Integrable k) (hk0 : ∀ z, 0 ≤ k z)
    (u : L2) : L2 := (schurProf hkm hk hk0).op (uabs u)

theorem majOp_ae {k : E3 → ℝ} (hkm : Measurable k) (hk : Integrable k) (hk0 : ∀ z, 0 ≤ k z)
    (u : L2) : ∀ᵐ x ∂(volume : Measure E3),
      ‖(majOp hkm hk hk0 u : E3 → ℂ) x‖ = ∫ y, k (x - y) * ‖u y‖ := by
  filter_upwards [(schurProf hkm hk hk0).op_ae (uabs u)] with x hx
  rw [majOp, hx]
  have e : ∫ y, ((k (x - y) : ℝ) : ℂ) * (uabs u : E3 → ℂ) y =
      ((∫ y, k (x - y) * ‖u y‖ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [uabs_ae u] with y hy
    rw [hy]; push_cast; ring
  rw [e, Complex.norm_real, Real.norm_of_nonneg
    (integral_nonneg fun y => mul_nonneg (hk0 _) (norm_nonneg _))]

theorem norm_majOp_le {k : E3 → ℝ} (hkm : Measurable k) (hk : Integrable k)
    (hk0 : ∀ z, 0 ≤ k z) (u : L2) : ‖majOp hkm hk hk0 u‖ ≤ (∫ z, k z) * ‖u‖ :=
  ((schurProf hkm hk hk0).norm_op_le (uabs u)).trans
    (mul_le_mul_of_nonneg_left (norm_uabs_le u) (integral_nonneg hk0))

/-- **Pointwise majorant**: if `‖G‖ ≤ k` and `|w| ≤ B |u|`, then `|G * w| ≤ 2B (k * |u|)`. -/
theorem norm_convOp_le_maj {G : E3 → ℂ} (hGm : Measurable G) (hG : Integrable G)
    {k : E3 → ℝ} (hkm : Measurable k) (hk : Integrable k) (hk0 : ∀ z, 0 ≤ k z)
    (hGk : ∀ z, ‖G z‖ ≤ k z) {B : ℝ} {u w : L2}
    (hw : ∀ᵐ y ∂(volume : Measure E3), ‖w y‖ ≤ B * ‖u y‖) :
    ∀ᵐ x ∂(volume : Measure E3),
      ‖(convOp hGm hG w : E3 → ℂ) x‖ ≤ 2 * B * ‖(majOp hkm hk hk0 u : E3 → ℂ) x‖ := by
  filter_upwards [convOp_ae hGm hG w, majOp_ae hkm hk hk0 u, ae_integrable_conv hkm hk hk0 u]
    with x h1 h2 h3
  rw [h1, h2]
  have hI : Integrable fun y => B * (k (x - y) * ‖u y‖) := h3.const_mul B
  have part : ∀ (f : ℂ → ℝ), (∀ z, |f z| ≤ ‖z‖) →
      ‖∫ y, ((f (G (x - y)) : ℝ) : ℂ) * w y‖ ≤ B * ∫ y, k (x - y) * ‖u y‖ := by
    intro f hf
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hI ?_
    filter_upwards [hw] with y hy
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |f (G (x - y))| * ‖w y‖ ≤ k (x - y) * (B * ‖u y‖) :=
          mul_le_mul ((hf _).trans (hGk _)) hy (norm_nonneg _) (hk0 _)
      _ = B * (k (x - y) * ‖u y‖) := by ring
  have hre := part Complex.re fun z => Complex.abs_re_le_norm z
  have him := part Complex.im fun z => Complex.abs_im_le_norm z
  calc ‖(∫ y, (((G (x - y)).re : ℝ) : ℂ) * w y) +
        Complex.I * ∫ y, (((G (x - y)).im : ℝ) : ℂ) * w y‖
      ≤ ‖∫ y, (((G (x - y)).re : ℝ) : ℂ) * w y‖ +
          ‖∫ y, (((G (x - y)).im : ℝ) : ℂ) * w y‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ B * (∫ y, k (x - y) * ‖u y‖) + B * ∫ y, k (x - y) * ‖u y‖ := add_le_add hre him
    _ = _ := by ring

/-! ## Summing squares through a pointwise bound -/

theorem norm_sq_eq_integral (f : L2) : ‖f‖ ^ 2 = ∫ x, ‖(f : E3 → ℂ) x‖ ^ 2 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f
  rw [L2.inner_def] at h
  have h2 : ∫ a, (inner ℂ ((f : E3 → ℂ) a) ((f : E3 → ℂ) a)) =
      ∫ a, ((‖(f : E3 → ℂ) a‖ ^ 2 : ℝ) : ℂ) :=
    integral_congr_ae (ae_of_all _ fun a ↦ by
      simp only; rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl)
  rw [h2, integral_complex_ofReal] at h
  exact Complex.ofReal_injective (by push_cast; exact h.symm)

theorem integrable_norm_sq (f : L2) : Integrable fun x => ‖(f : E3 → ℂ) x‖ ^ 2 :=
  (Lp.memLp f).integrable_norm_pow (by norm_num)

/-- `Σ_j ‖f_j‖² ≤ ∫ g` from `Σ_j |f_j(x)|² ≤ g(x)` a.e. -/
theorem sum_norm_sq_le {ι : Type*} (S : Finset ι) (f : ι → L2) {g : E3 → ℝ}
    (hg : Integrable g) (h : ∀ᵐ x ∂(volume : Measure E3), ∑ j ∈ S, ‖(f j : E3 → ℂ) x‖ ^ 2 ≤ g x) :
    ∑ j ∈ S, ‖f j‖ ^ 2 ≤ ∫ x, g x := by
  simp only [norm_sq_eq_integral]
  rw [← integral_finsetSum _ fun j _ => integrable_norm_sq (f j)]
  exact integral_mono_ae (integrable_finsetSum _ fun j _ => integrable_norm_sq (f j)) hg
    (by filter_upwards [h] with x hx; simpa using hx)

/-! ## The weak product rule as an identity -/

set_option maxHeartbeats 400000 in
-- same construction as `weak_mul_le` (the test function `c̄ ψ`), kept as an identity
/-- **The weak product rule.** For `c` differentiable with `|c| ≤ K₀`, `‖∇c‖ ≤ K₁`, and `H` the
`∂_m`-derivative of `h ∈ L²`: `⟨∂_m ψ, c h⟩ = -⟨ψ, c H + (∂_m c) h⟩`. -/
theorem weak_mul_eq {c : E3 → ℂ} {K₀ K₁ : ℝ} (hc : Differentiable ℝ c) (hc0 : ∀ x, ‖c x‖ ≤ K₀)
    (hc1 : ∀ x, ‖fderiv ℝ c x‖ ≤ K₁) {h H : L2} (m : Fin 3) (hH : HasD m h H)
    (ψ : 𝓢(E3, ℂ)) :
    ⟪(∂_{ej m} ψ).toLp 2, mulF c h⟫ =
      -⟪ψ.toLp 2, mulF c H + mulF (fun x => fderiv ℝ c x (ej m)) h⟫ := by
  have hcd : Differentiable ℝ c := hc
  obtain ⟨cc, hcc⟩ : ∃ cc : E3 → ℂ, cc = fun x => conj (c x) := ⟨_, rfl⟩
  obtain ⟨d, hdd⟩ : ∃ d : E3 → ℂ, d = fun x => conj (fderiv ℝ c x (ej m)) := ⟨_, rfl⟩
  have hccc : Continuous cc := by rw [hcc]; exact Complex.continuous_conj.comp hcd.continuous
  have hdm : AEStronglyMeasurable (fun x => fderiv ℝ c x (ej m)) :=
    (measurable_fderiv_apply_const ℝ c (ej m)).aestronglyMeasurable
  have hdc : AEStronglyMeasurable d := by
    rw [hdd]
    exact (Complex.continuous_conj.measurable.comp
      (measurable_fderiv_apply_const ℝ c (ej m))).aestronglyMeasurable
  have hcc0 : ∀ x, ‖cc x‖ ≤ K₀ := fun x => by rw [hcc, RCLike.norm_conj]; exact hc0 x
  have hdm0 : ∀ x, ‖fderiv ℝ c x (ej m)‖ ≤ K₁ := fun x =>
    ((fderiv ℝ c x).le_opNorm _).trans (by rw [norm_ej, mul_one]; exact hc1 x)
  have hd0 : ∀ x, ‖d x‖ ≤ K₁ := fun x => by rw [hdd, RCLike.norm_conj]; exact hdm0 x
  have hK₀ : 0 ≤ K₀ := (norm_nonneg _).trans (hc0 0)
  have hK₁ : 0 ≤ K₁ := (norm_nonneg _).trans (hc1 0)
  have bc : IsBdd c := ⟨hcd.continuous.aestronglyMeasurable, K₀, hc0⟩
  have bcc : IsBdd cc := ⟨hccc.aestronglyMeasurable, K₀, hcc0⟩
  have bd : IsBdd d := ⟨hdc, K₁, hd0⟩
  have bdm : IsBdd (fun x => fderiv ℝ c x (ej m)) := ⟨hdm, K₁, hdm0⟩
  obtain ⟨f, hf⟩ : ∃ f : E3 → ℂ, f = fun x => cc x * ψ x := ⟨_, rfl⟩
  have hccd : ∀ x, HasFDerivAt cc
      ((Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.comp (fderiv ℝ c x)) x := fun x => by
    rw [hcc]; exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).comp x
      (hcd x).hasFDerivAt
  have hfd : ∀ x, HasFDerivAt f (cc x • fderiv ℝ ψ x +
      ψ x • (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.comp (fderiv ℝ c x)) x :=
    fun x => by rw [hf]; exact (hccd x).mul (ψ.differentiableAt.hasFDerivAt)
  have hdiff : Differentiable ℝ f := fun x => (hfd x).differentiableAt
  have hfder : ∀ x, fderiv ℝ f x = cc x • fderiv ℝ ψ x +
      ψ x • (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.comp (fderiv ℝ c x) :=
    fun x => (hfd x).fderiv
  have hfderc : AEStronglyMeasurable (fderiv ℝ f) :=
    (measurable_fderiv ℝ f).aestronglyMeasurable
  have hψd : ∀ x, fderiv ℝ (ψ : E3 → ℂ) x (ej m) = (∂_{ej m} ψ) x := fun x =>
    (SchwartzMap.lineDerivOp_apply_eq_fderiv _ _ _).symm
  have hgx : ∀ x, fderiv ℝ f x (ej m) = cc x * (∂_{ej m} ψ) x + d x * ψ x := by
    intro x
    rw [hfder, hdd, ← hψd]
    simp
    ring
  have hfx : ∀ x, f x = cc x * ψ x := fun x => by rw [hf]
  obtain ⟨L, hL⟩ : ∃ L : L2, L = mulF cc ((∂_{ej m} ψ).toLp 2) + mulF d (ψ.toLp 2) := ⟨_, rfl⟩
  have hgae : (fun x => fderiv ℝ f x (ej m)) =ᵐ[volume] (L : E3 → ℂ) := by
    rw [hL]
    filter_upwards [Lp.coeFn_add (mulF cc ((∂_{ej m} ψ).toLp 2)) (mulF d (ψ.toLp 2)),
      mulF_ae bcc ((∂_{ej m} ψ).toLp 2), mulF_ae bd (ψ.toLp 2),
      (∂_{ej m} ψ).coeFn_toLp 2 volume, ψ.coeFn_toLp 2 volume] with x h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, h3, h4, h5, hgx]
  have hg2 : MemLp (fun x => fderiv ℝ f x (ej m)) 2 volume := MemLp.ae_eq hgae.symm (Lp.memLp L)
  have hgL : hg2.toLp _ = L := Lp.ext (hg2.coeFn_toLp.trans hgae)
  have hfae : f =ᵐ[volume] (mulF cc (ψ.toLp 2) : E3 → ℂ) := by
    filter_upwards [mulF_ae bcc (ψ.toLp 2), ψ.coeFn_toLp 2 volume] with x h1 h2
    rw [h1, h2, hfx]
  have hf2 : MemLp f 2 volume := MemLp.ae_eq hfae.symm (Lp.memLp _)
  have hfL : hf2.toLp f = mulF cc (ψ.toLp 2) := Lp.ext (hf2.coeFn_toLp.trans hfae)
  have hf1 : Integrable f := by
    have hfm : AEStronglyMeasurable f := by
      rw [hf]; exact (hccc.mul ψ.continuous).aestronglyMeasurable
    refine (ψ.integrable.norm.const_mul K₀).mono' hfm
      (Eventually.of_forall fun x => ?_)
    rw [hfx, norm_mul]; exact mul_le_mul_of_nonneg_right (hcc0 x) (norm_nonneg _)
  have hd1 : Integrable (fderiv ℝ f) := by
    have hψi : Integrable (fderiv ℝ (ψ : E3 → ℂ)) := by
      rw [← funext (SchwartzMap.fderivCLM_apply ℝ ψ)]
      exact (SchwartzMap.fderivCLM ℝ E3 ℂ ψ).integrable
    refine ((hψi.norm.const_mul K₀).add (ψ.integrable.norm.mul_const K₁)).mono'
      hfderc (Eventually.of_forall fun x => ?_)
    rw [hfder]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hcc0 x) (norm_nonneg _)
    · rw [norm_smul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_).trans (hc1 x)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        Complex.conjCLE_apply, RCLike.norm_conj]
      exact (fderiv ℝ c x).le_opNorm v
  have hin0 := inner_toLp_deriv hf1 hf2 hdiff hd1 m hg2 hH
  have hin : ⟪L, h⟫ = -⟪mulF cc (ψ.toLp 2), H⟫ := by
    rw [← hgL, ← hfL]; exact hin0
  have e0 : ⟪mulF cc ((∂_{ej m} ψ).toLp 2), h⟫ = ⟪L, h⟫ - ⟪mulF d (ψ.toLp 2), h⟫ := by
    rw [hL, inner_add_left]; ring
  have hg : ∀ x, cc x = conj (c x) := fun x => congrFun hcc x
  have hgd : ∀ x, d x = conj (fderiv ℝ c x (ej m)) := fun x => congrFun hdd x
  rw [inner_mulF (f := c) (g := cc) bc bcc hg, e0, hin,
    ← inner_mulF (f := c) (g := cc) bc bcc hg,
    ← inner_mulF (f := fun x => fderiv ℝ c x (ej m)) (g := d) bdm bd hgd, inner_add_right]
  ring

theorem norm_weak_mul_le {c : E3 → ℂ} {K₀ K₁ : ℝ} (hc : Differentiable ℝ c)
    (hc0 : ∀ x, ‖c x‖ ≤ K₀) (hc1 : ∀ x, ‖fderiv ℝ c x‖ ≤ K₁) {h H : L2} (m : Fin 3)
    (hH : HasD m h H) (ψ : 𝓢(E3, ℂ)) :
    ‖⟪(∂_{ej m} ψ).toLp 2, mulF c h⟫‖ ≤
      ‖mulF c H + mulF (fun x => fderiv ℝ c x (ej m)) h‖ * ‖ψ.toLp 2‖ := by
  rw [weak_mul_eq hc hc0 hc1 m hH ψ, norm_neg, mul_comm]
  exact norm_inner_le_norm _ _


/-! ## 4f-B: the sum of the off-diagonal terms over the boxes -/

theorem norm_le_of_sum_sq_le {ι : Type*} {S : Finset ι} {a : ι → ℝ} {N : ℝ} (hN : 0 ≤ N)
    (ha : ∀ j, 0 ≤ a j) (h : ∑ j ∈ S, a j ^ 2 ≤ N ^ 2) {j : ι} (hj : j ∈ S) : a j ≤ N := by
  have h1 : a j ^ 2 ≤ N ^ 2 :=
    (Finset.single_le_sum (f := fun j => a j ^ 2) (fun i _ => sq_nonneg (a i)) hj).trans h
  exact (pow_le_pow_iff_left₀ (ha j) hN (by norm_num)).1 h1

set_option maxHeartbeats 800000 in
-- one proof assembles the per-box weak bounds and the two pointwise-majorant sums
/-- **4f-B, the off-diagonal sum.** Let `c_j` (`j ∈ S`, any finite family of boxes) be
differentiable outer coefficients (in 4f, `c_j = φ_j α`) with pointwise overlap bounds
`Σ_j |c_j(x)|² ≤ N₀²`, `Σ_j ‖∇c_j(x)‖² ≤ N₁²`, and let `w_j ∈ L²` (in 4f, `(1 - χ_j)(β - β_F) u`)
satisfy `|w_j| ≤ B |u|` and `w_j = 0` a.e. on the `ρ`-ball around every point where `c_j ≠ 0`.
Then for `F ≥ 1`, `|K| ≤ 2`,
`Σ_j ‖c_j · pOp F K w_j‖²_{H¹} ≤ B² (4 N₀² T₀² + 6 (N₀² T₁² + N₁² T₀²)) ‖u‖²`,
with `T₀ = farT0 F ρ`, `T₁ = farT1 F ρ`, both `≲ e^{-Fρ/16}`. -/
theorem h1_offDiag_sum {F ρ B N₀ N₁ : ℝ} (hF : 1 ≤ F) (hρ : 0 < ρ)
    (hN₀ : 0 ≤ N₀) (hN₁ : 0 ≤ N₁) {K : List (Fin 3)} (hK : K.length ≤ 2) {ι : Type*}
    (S : Finset ι) (c : ι → E3 → ℂ) (hc : ∀ j ∈ S, Differentiable ℝ (c j))
    (hc0 : ∀ x, ∑ j ∈ S, ‖c j x‖ ^ 2 ≤ N₀ ^ 2)
    (hc1 : ∀ x, ∑ j ∈ S, ‖fderiv ℝ (c j) x‖ ^ 2 ≤ N₁ ^ 2) (u : L2) (w : ι → L2)
    (hw : ∀ j ∈ S, ∀ᵐ y ∂(volume : Measure E3), ‖w j y‖ ≤ B * ‖u y‖)
    (hsep : ∀ j ∈ S, ∀ x, c j x ≠ 0 → ∀ᵐ y ∂(volume : Measure E3), ‖x - y‖ < ρ → w j y = 0) :
    (∀ j ∈ S, WInt (halfWeight 1) (𝓕₂ (mulF (c j) (pOp F K (w j))))) ∧
      ∑ j ∈ S, wSq (halfWeight 1) (𝓕₂ (mulF (c j) (pOp F K (w j)))) ≤
        B ^ 2 * (4 * N₀ ^ 2 * farT0 F ρ ^ 2 +
          6 * (N₀ ^ 2 * farT1 F ρ ^ 2 + N₁ ^ 2 * farT0 F ρ ^ 2)) * ‖u‖ ^ 2 := by
  have hF0 : (0 : ℝ) < F := by linarith
  -- the two profiles and their majorants
  set k0 : E3 → ℝ := fun z => ‖farKer F ρ K z‖ with hk0d
  set k1 : E3 → ℝ := fun z => ‖fderiv ℝ (farKer F ρ K) z‖ with hk1d
  have k0m : Measurable k0 := (measurable_farKer hF0 hρ K).norm
  have k0i : Integrable k0 := (integrable_farKer hF0 hρ K).norm
  have k0n : ∀ z, 0 ≤ k0 z := fun z => norm_nonneg _
  have k1m : Measurable k1 := (measurable_fderiv ℝ _).norm
  have k1i : Integrable k1 := (integrable_fderiv_farKer hF0 hρ K).norm
  have k1n : ∀ z, 0 ≤ k1 z := fun z => norm_nonneg _
  set Y0 := majOp k0m k0i k0n u with hY0d
  set Y1 := majOp k1m k1i k1n u with hY1d
  have hT0 : 0 ≤ farT0 F ρ := (integral_nonneg k0n).trans (integral_norm_farKer_le hF0 hρ K)
  have hT1 : 0 ≤ farT1 F ρ :=
    (integral_nonneg k1n).trans (integral_norm_fderiv_farKer_le hF0 hρ K)
  have hY0 : ‖Y0‖ ≤ farT0 F ρ * ‖u‖ := (norm_majOp_le k0m k0i k0n u).trans
    (mul_le_mul_of_nonneg_right (integral_norm_farKer_le hF0 hρ K) (norm_nonneg _))
  have hY1 : ‖Y1‖ ≤ farT1 F ρ * ‖u‖ := (norm_majOp_le k1m k1i k1n u).trans
    (mul_le_mul_of_nonneg_right (integral_norm_fderiv_farKer_le hF0 hρ K) (norm_nonneg _))
  -- the far convolutions and their derivatives
  set X : ι → L2 := fun j =>
    convOp (measurable_farKer hF0 hρ K) (integrable_farKer hF0 hρ K) (w j) with hXd
  set D : ι → Fin 3 → L2 := fun j m =>
    convOp (measurable_farKerP F ρ K m) (integrable_farKerP hF0 hρ K m) (w j) with hDd
  have hX : ∀ j ∈ S, ∀ᵐ x ∂(volume : Measure E3), ‖(X j : E3 → ℂ) x‖ ≤ 2 * B * ‖(Y0 : E3 → ℂ) x‖ :=
    fun j hj => norm_convOp_le_maj _ _ k0m k0i k0n (fun z => le_rfl) (hw j hj)
  have hD : ∀ j ∈ S, ∀ m, ∀ᵐ x ∂(volume : Measure E3),
      ‖(D j m : E3 → ℂ) x‖ ≤ 2 * B * ‖(Y1 : E3 → ℂ) x‖ :=
    fun j hj m => norm_convOp_le_maj _ _ k1m k1i k1n (norm_farKerP_le F ρ K m) (hw j hj)
  -- coefficient bounds
  have hcb : ∀ j ∈ S, ∀ x, ‖c j x‖ ≤ N₀ := fun j hj x =>
    norm_le_of_sum_sq_le (a := fun j => ‖c j x‖) hN₀ (fun _ => norm_nonneg _) (hc0 x) hj
  have hcb1 : ∀ j ∈ S, ∀ x, ‖fderiv ℝ (c j) x‖ ≤ N₁ := fun j hj x =>
    norm_le_of_sum_sq_le (a := fun j => ‖fderiv ℝ (c j) x‖) hN₁ (fun _ => norm_nonneg _)
      (hc1 x) hj
  have bc : ∀ j ∈ S, IsBdd (c j) := fun j hj =>
    ⟨(hc j hj).continuous.aestronglyMeasurable, N₀, hcb j hj⟩
  have bdc : ∀ j ∈ S, ∀ m : Fin 3, IsBdd (fun x => fderiv ℝ (c j) x (ej m)) := fun j hj m =>
    ⟨(measurable_fderiv_apply_const ℝ _ _).aestronglyMeasurable, N₁, fun x =>
      ((fderiv ℝ (c j) x).le_opNorm _).trans (by rw [norm_ej, mul_one]; exact hcb1 j hj x)⟩
  have hfX : ∀ j ∈ S, mulF (c j) (pOp F K (w j)) = mulF (c j) (X j) := fun j hj =>
    mulF_pOp_eq_far hF hρ hK (bc j hj) (hsep j hj)
  -- the derivative terms
  set g : ι → Fin 3 → L2 := fun j m =>
    mulF (c j) (D j m) + mulF (fun x => fderiv ℝ (c j) x (ej m)) (X j) with hgd
  have hper : ∀ j ∈ S, WInt (halfWeight 1) (𝓕₂ (mulF (c j) (pOp F K (w j)))) ∧
      wSq (halfWeight 1) (𝓕₂ (mulF (c j) (pOp F K (w j)))) ≤
        1 * ‖mulF (c j) (X j)‖ ^ 2 + (∑ m, ‖g j m‖ ^ 2) / 4 := by
    intro j hj
    rw [hfX j hj]
    exact wSq_le_of_weak zero_le_one _ (C := fun m => ‖g j m‖) (fun _ => norm_nonneg _)
      fun m ψ => norm_weak_mul_le (hc j hj) (hcb j hj) (hcb1 j hj) m
        (hasD_farConv hF0 hρ K m (w j)) ψ
  refine ⟨fun j hj => (hper j hj).1, ?_⟩
  -- sum A: the `L²` parts
  have hA : ∑ j ∈ S, ‖mulF (c j) (X j)‖ ^ 2 ≤ (2 * B * N₀) ^ 2 * ‖Y0‖ ^ 2 := by
    have h := sum_norm_sq_le S (fun j => mulF (c j) (X j))
      ((integrable_norm_sq Y0).const_mul ((2 * B * N₀) ^ 2)) (by
        have e1 : ∀ᵐ x ∂(volume : Measure E3), ∀ j ∈ S,
            (mulF (c j) (X j) : E3 → ℂ) x = c j x * (X j : E3 → ℂ) x ∧
              ‖(X j : E3 → ℂ) x‖ ≤ 2 * B * ‖(Y0 : E3 → ℂ) x‖ :=
          (eventually_all_finset S).2 fun j hj =>
            (mulF_ae (bc j hj) (X j)).and (hX j hj)
        filter_upwards [e1] with x hx
        calc ∑ j ∈ S, ‖(mulF (c j) (X j) : E3 → ℂ) x‖ ^ 2
            ≤ ∑ j ∈ S, ‖c j x‖ ^ 2 * (2 * B * ‖(Y0 : E3 → ℂ) x‖) ^ 2 := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [(hx j hj).1, norm_mul, mul_pow]
              gcongr; exact (hx j hj).2
          _ = (∑ j ∈ S, ‖c j x‖ ^ 2) * (2 * B * ‖(Y0 : E3 → ℂ) x‖) ^ 2 := by
              rw [Finset.sum_mul]
          _ ≤ N₀ ^ 2 * (2 * B * ‖(Y0 : E3 → ℂ) x‖) ^ 2 := by gcongr; exact hc0 x
          _ = (2 * B * N₀) ^ 2 * ‖(Y0 : E3 → ℂ) x‖ ^ 2 := by ring)
    refine h.trans_eq ?_
    rw [integral_const_mul, ← norm_sq_eq_integral]
  -- sum B: the derivative parts, for each direction
  have hBm : ∀ m : Fin 3, ∑ j ∈ S, ‖g j m‖ ^ 2 ≤
      8 * B ^ 2 * (N₀ ^ 2 * ‖Y1‖ ^ 2 + N₁ ^ 2 * ‖Y0‖ ^ 2) := by
    intro m
    have hint : Integrable fun x => 8 * B ^ 2 * (N₀ ^ 2 * ‖(Y1 : E3 → ℂ) x‖ ^ 2 +
        N₁ ^ 2 * ‖(Y0 : E3 → ℂ) x‖ ^ 2) :=
      (((integrable_norm_sq Y1).const_mul _).add ((integrable_norm_sq Y0).const_mul _)).const_mul _
    have h := sum_norm_sq_le S (fun j => g j m) hint (by
        have e1 : ∀ᵐ x ∂(volume : Measure E3), ∀ j ∈ S,
            ((g j m : E3 → ℂ) x = c j x * (D j m : E3 → ℂ) x +
              fderiv ℝ (c j) x (ej m) * (X j : E3 → ℂ) x) ∧
              ‖(X j : E3 → ℂ) x‖ ≤ 2 * B * ‖(Y0 : E3 → ℂ) x‖ ∧
              ‖(D j m : E3 → ℂ) x‖ ≤ 2 * B * ‖(Y1 : E3 → ℂ) x‖ := by
          refine (eventually_all_finset S).2 fun j hj => ?_
          filter_upwards [Lp.coeFn_add (mulF (c j) (D j m))
              (mulF (fun x => fderiv ℝ (c j) x (ej m)) (X j)),
            mulF_ae (bc j hj) (D j m), mulF_ae (bdc j hj m) (X j), hX j hj, hD j hj m]
            with x h1 h2 h3 h4 h5
          refine ⟨?_, h4, h5⟩
          simp only [hgd]
          rw [h1, Pi.add_apply, h2, h3]
        filter_upwards [e1] with x hx
        set y0 := ‖(Y0 : E3 → ℂ) x‖
        set y1 := ‖(Y1 : E3 → ℂ) x‖
        have term : ∀ j ∈ S, ‖(g j m : E3 → ℂ) x‖ ^ 2 ≤
            8 * B ^ 2 * (‖c j x‖ ^ 2 * y1 ^ 2 + ‖fderiv ℝ (c j) x‖ ^ 2 * y0 ^ 2) := by
          intro j hj
          obtain ⟨e, hxj, hdj⟩ := hx j hj
          have hd : ‖fderiv ℝ (c j) x (ej m)‖ ≤ ‖fderiv ℝ (c j) x‖ :=
            ((fderiv ℝ (c j) x).le_opNorm _).trans_eq (by rw [norm_ej, mul_one])
          have hn : ‖(g j m : E3 → ℂ) x‖ ≤
              ‖c j x‖ * (2 * B * y1) + ‖fderiv ℝ (c j) x‖ * (2 * B * y0) := by
            rw [e]
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_mul]; exact mul_le_mul_of_nonneg_left hdj (norm_nonneg _)
            · rw [norm_mul]
              exact mul_le_mul hd hxj (norm_nonneg _) (norm_nonneg _)
          have h0 : 0 ≤ ‖(g j m : E3 → ℂ) x‖ := norm_nonneg _
          have a1 := norm_nonneg (c j x)
          have a2 := norm_nonneg (fderiv ℝ (c j) x)
          have hy0 : 0 ≤ y0 := norm_nonneg _
          have hy1 : 0 ≤ y1 := norm_nonneg _
          calc ‖(g j m : E3 → ℂ) x‖ ^ 2
              ≤ (‖c j x‖ * (2 * B * y1) + ‖fderiv ℝ (c j) x‖ * (2 * B * y0)) ^ 2 :=
                pow_le_pow_left₀ h0 hn 2
            _ ≤ _ := by
                nlinarith [sq_nonneg (‖c j x‖ * (2 * B * y1) - ‖fderiv ℝ (c j) x‖ * (2 * B * y0))]
        calc ∑ j ∈ S, ‖(g j m : E3 → ℂ) x‖ ^ 2
            ≤ ∑ j ∈ S, 8 * B ^ 2 * (‖c j x‖ ^ 2 * y1 ^ 2 + ‖fderiv ℝ (c j) x‖ ^ 2 * y0 ^ 2) :=
              Finset.sum_le_sum term
          _ = 8 * B ^ 2 * ((∑ j ∈ S, ‖c j x‖ ^ 2) * y1 ^ 2 +
                (∑ j ∈ S, ‖fderiv ℝ (c j) x‖ ^ 2) * y0 ^ 2) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
          _ ≤ 8 * B ^ 2 * (N₀ ^ 2 * y1 ^ 2 + N₁ ^ 2 * y0 ^ 2) := by
              gcongr
              · exact hc0 x
              · exact hc1 x)
    refine h.trans_eq ?_
    rw [integral_const_mul, integral_add ((integrable_norm_sq Y1).const_mul _)
      ((integrable_norm_sq Y0).const_mul _), integral_const_mul, integral_const_mul,
      ← norm_sq_eq_integral, ← norm_sq_eq_integral]
  -- assemble
  have hY0s : ‖Y0‖ ^ 2 ≤ (farT0 F ρ * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hY0 2
  have hY1s : ‖Y1‖ ^ 2 ≤ (farT1 F ρ * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hY1 2
  have hsumB : ∑ j ∈ S, (∑ m, ‖g j m‖ ^ 2) / 4 ≤
      3 * (8 * B ^ 2 * (N₀ ^ 2 * ‖Y1‖ ^ 2 + N₁ ^ 2 * ‖Y0‖ ^ 2)) / 4 := by
    rw [← Finset.sum_div, Finset.sum_comm]
    gcongr
    calc ∑ m : Fin 3, ∑ j ∈ S, ‖g j m‖ ^ 2
        ≤ ∑ _m : Fin 3, 8 * B ^ 2 * (N₀ ^ 2 * ‖Y1‖ ^ 2 + N₁ ^ 2 * ‖Y0‖ ^ 2) :=
          Finset.sum_le_sum fun m _ => hBm m
      _ = _ := by simp
  calc ∑ j ∈ S, wSq (halfWeight 1) (𝓕₂ (mulF (c j) (pOp F K (w j))))
      ≤ ∑ j ∈ S, (1 * ‖mulF (c j) (X j)‖ ^ 2 + (∑ m, ‖g j m‖ ^ 2) / 4) :=
        Finset.sum_le_sum fun j hj => (hper j hj).2
    _ = ∑ j ∈ S, ‖mulF (c j) (X j)‖ ^ 2 + ∑ j ∈ S, (∑ m, ‖g j m‖ ^ 2) / 4 := by
        rw [Finset.sum_add_distrib]; simp only [one_mul]
    _ ≤ (2 * B * N₀) ^ 2 * ‖Y0‖ ^ 2 +
          3 * (8 * B ^ 2 * (N₀ ^ 2 * ‖Y1‖ ^ 2 + N₁ ^ 2 * ‖Y0‖ ^ 2)) / 4 := add_le_add hA hsumB
    _ ≤ (2 * B * N₀) ^ 2 * (farT0 F ρ * ‖u‖) ^ 2 +
          3 * (8 * B ^ 2 * (N₀ ^ 2 * (farT1 F ρ * ‖u‖) ^ 2 +
            N₁ ^ 2 * (farT0 F ρ * ‖u‖) ^ 2)) / 4 := by gcongr
    _ = _ := by ring


/-! ## The off-diagonal term of the true gauge operator, summed over the boxes -/

/-- `‖Σ_t X_t‖²_{H¹} ≤ #T · Σ_t ‖X_t‖²_{H¹}`. -/
theorem wSq_sum_le {τ : Type*} (T : Finset τ) (X : τ → L2)
    (hX : ∀ t ∈ T, WInt (halfWeight 1) (𝓕₂ (X t))) :
    WInt (halfWeight 1) (𝓕₂ (∑ t ∈ T, X t)) ∧
      wSq (halfWeight 1) (𝓕₂ (∑ t ∈ T, X t)) ≤
        T.card * ∑ t ∈ T, wSq (halfWeight 1) (𝓕₂ (X t)) := by
  have hpt : ∀ᵐ ν ∂(volume : Measure E3),
      halfWeight 1 ν ^ 2 * ‖(𝓕₂ (∑ t ∈ T, X t) : E3 → ℂ) ν‖ ^ 2 ≤
        T.card * ∑ t ∈ T, halfWeight 1 ν ^ 2 * ‖(𝓕₂ (X t) : E3 → ℂ) ν‖ ^ 2 := by
    rw [map_sum]
    filter_upwards [Lp.coeFn_finsetSum T fun t => 𝓕₂ (X t)] with ν e
    rw [e, Finset.sum_apply]
    have t1 := norm_sum_le T fun t => (𝓕₂ (X t) : E3 → ℂ) ν
    have t2 : ‖∑ t ∈ T, (𝓕₂ (X t) : E3 → ℂ) ν‖ ^ 2 ≤
        T.card * ∑ t ∈ T, ‖(𝓕₂ (X t) : E3 → ℂ) ν‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) t1 2).trans (sq_sum_le_card_mul_sum_sq)
    have hw : 0 ≤ halfWeight 1 ν ^ 2 := sq_nonneg _
    rw [← Finset.mul_sum, mul_left_comm]
    exact mul_le_mul_of_nonneg_left t2 hw
  have hI : Integrable fun ν => (T.card : ℝ) *
      ∑ t ∈ T, halfWeight 1 ν ^ 2 * ‖(𝓕₂ (X t) : E3 → ℂ) ν‖ ^ 2 :=
    (integrable_finsetSum T hX).const_mul _
  have hm : AEStronglyMeasurable fun ν =>
      halfWeight 1 ν ^ 2 * ‖(𝓕₂ (∑ t ∈ T, X t) : E3 → ℂ) ν‖ ^ 2 :=
    (((measurable_halfWeight 1).pow_const 2).aestronglyMeasurable).mul
      ((Lp.aestronglyMeasurable _).norm.pow 2)
  have hInt : WInt (halfWeight 1) (𝓕₂ (∑ t ∈ T, X t)) :=
    hI.mono' hm (by
      filter_upwards [hpt] with ν h
      rw [Real.norm_of_nonneg (by positivity)]; exact h)
  refine ⟨hInt, ?_⟩
  unfold wSq
  refine (integral_mono_ae hInt hI hpt).trans_eq ?_
  rw [integral_const_mul, integral_finsetSum T hX]

theorem wSq_univ_le {τ : Type*} [Fintype τ] (X : τ → L2)
    (hX : ∀ t, WInt (halfWeight 1) (𝓕₂ (X t))) :
    WInt (halfWeight 1) (𝓕₂ (∑ t, X t)) ∧
      wSq (halfWeight 1) (𝓕₂ (∑ t, X t)) ≤ Fintype.card τ * ∑ t, wSq (halfWeight 1) (𝓕₂ (X t)) :=
  wSq_sum_le Finset.univ X fun t _ => hX t

theorem wSq_nonneg' (g : L2) : 0 ≤ wSq (halfWeight 1) g :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- A fourfold sum over `(l, o, k, o')`, with `‖·‖²_{H¹} ≤ 288 Σ ‖term‖²_{H¹}`. -/
theorem wSq_sum4_le (Z : Fin 3 → Option (Fin 3) → Fin 6 → Option (Fin 3) → L2)
    (hZ : ∀ l o k o', WInt (halfWeight 1) (𝓕₂ (Z l o k o'))) :
    WInt (halfWeight 1) (𝓕₂ (∑ l, ∑ o, ∑ k, ∑ o', Z l o k o')) ∧
      wSq (halfWeight 1) (𝓕₂ (∑ l, ∑ o, ∑ k, ∑ o', Z l o k o')) ≤
        288 * ∑ l, ∑ o, ∑ k, ∑ o', wSq (halfWeight 1) (𝓕₂ (Z l o k o')) := by
  have h4 : ∀ l o k, WInt (halfWeight 1) (𝓕₂ (∑ o', Z l o k o')) ∧
      wSq (halfWeight 1) (𝓕₂ (∑ o', Z l o k o')) ≤
        4 * ∑ o', wSq (halfWeight 1) (𝓕₂ (Z l o k o')) := fun l o k => by
    have h := wSq_univ_le (Z l o k) (hZ l o k)
    refine ⟨h.1, h.2.trans_eq ?_⟩
    simp only [Fintype.card_option, Fintype.card_fin]; norm_num
  have h3 : ∀ l o, WInt (halfWeight 1) (𝓕₂ (∑ k, ∑ o', Z l o k o')) ∧
      wSq (halfWeight 1) (𝓕₂ (∑ k, ∑ o', Z l o k o')) ≤
        24 * ∑ k, ∑ o', wSq (halfWeight 1) (𝓕₂ (Z l o k o')) := fun l o => by
    have h := wSq_univ_le (fun k => ∑ o', Z l o k o') fun k => (h4 l o k).1
    refine ⟨h.1, h.2.trans ?_⟩
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    calc (6 : ℝ) * ∑ k, wSq (halfWeight 1) (𝓕₂ (∑ o', Z l o k o'))
        ≤ 6 * ∑ k, 4 * ∑ o', wSq (halfWeight 1) (𝓕₂ (Z l o k o')) := by
          gcongr with k; exact (h4 l o k).2
      _ = _ := by rw [← Finset.mul_sum]; ring
  have h2 : ∀ l, WInt (halfWeight 1) (𝓕₂ (∑ o, ∑ k, ∑ o', Z l o k o')) ∧
      wSq (halfWeight 1) (𝓕₂ (∑ o, ∑ k, ∑ o', Z l o k o')) ≤
        96 * ∑ o, ∑ k, ∑ o', wSq (halfWeight 1) (𝓕₂ (Z l o k o')) := fun l => by
    have h := wSq_univ_le (fun o => ∑ k, ∑ o', Z l o k o') fun o => (h3 l o).1
    refine ⟨h.1, h.2.trans ?_⟩
    simp only [Fintype.card_option, Fintype.card_fin]
    calc ((3 + 1 : ℕ) : ℝ) * ∑ o, wSq (halfWeight 1) (𝓕₂ (∑ k, ∑ o', Z l o k o'))
        ≤ ((3 + 1 : ℕ) : ℝ) * ∑ o, 24 * ∑ k, ∑ o', wSq (halfWeight 1) (𝓕₂ (Z l o k o')) := by
          gcongr with o; exact (h3 l o).2
      _ = _ := by rw [← Finset.mul_sum]; push_cast; ring
  have h := wSq_univ_le (fun l => ∑ o, ∑ k, ∑ o', Z l o k o') fun l => (h2 l).1
  refine ⟨h.1, h.2.trans ?_⟩
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  calc (3 : ℝ) * ∑ l, wSq (halfWeight 1) (𝓕₂ (∑ o, ∑ k, ∑ o', Z l o k o'))
      ≤ 3 * ∑ l, 96 * ∑ o, ∑ k, ∑ o', wSq (halfWeight 1) (𝓕₂ (Z l o k o')) := by
        gcongr with l; exact (h2 l).2
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem trueOp_eq_sum4 (F : ℝ) (α : Option (Fin 3) → Fin 6 → Fin 3 → E3 → ℂ)
    (β : Option (Fin 3) → Fin 3 → Fin 6 → E3 → ℂ) (u : Fin 6 → L2) (i : Fin 6) :
    trueOp F α β u i = ∑ l, ∑ o, ∑ k, ∑ o',
      mulF (α o i l) (pOp F (o.toList ++ o'.toList) (mulF (β o' l k) (u k))) := by
  simp only [trueOp, wv, map_sum]

/-- One row of `trueOp`: `‖·‖²_{H¹} ≤ 288 Σ ‖term‖²_{H¹}`. -/
theorem wSq_trueOp_le {F : ℝ} (α : Option (Fin 3) → Fin 6 → Fin 3 → E3 → ℂ)
    (β : Option (Fin 3) → Fin 3 → Fin 6 → E3 → ℂ) (u : Fin 6 → L2) (i : Fin 6)
    (hZ : ∀ l o k o', WInt (halfWeight 1) (𝓕₂ (mulF (α o i l)
      (pOp F (o.toList ++ o'.toList) (mulF (β o' l k) (u k)))))) :
    WInt (halfWeight 1) (𝓕₂ (trueOp F α β u i)) ∧
      wSq (halfWeight 1) (𝓕₂ (trueOp F α β u i)) ≤
        288 * ∑ l, ∑ o, ∑ k, ∑ o', wSq (halfWeight 1) (𝓕₂ (mulF (α o i l)
          (pOp F (o.toList ++ o'.toList) (mulF (β o' l k) (u k))))) := by
  rw [trueOp_eq_sum4]
  exact wSq_sum4_le (fun l o k o' =>
    mulF (α o i l) (pOp F (o.toList ++ o'.toList) (mulF (β o' l k) (u k)))) hZ

set_option maxHeartbeats 400000 in
-- the per-term bound of `h1_offDiag_sum` is applied to each of the 288 terms of a row
/-- **4f-B for the true gauge operator.** In box `j`, the off-diagonal gauge term is
`φ_j A(α, (1 - χ_j)(β - β_F)) u`, i.e. `trueOp F (α j) (β j) u` with outer coefficients
`α j = φ_j α` and far inner coefficients `β j = (1 - χ_j)(β - β_F)`, `|β j| ≤ B`, vanishing on the
`ρ`-neighbourhood of `{α j ≠ 0}`. With the overlap bounds `Σ_j |α j o i l|² ≤ N₀²`,
`Σ_j ‖∇ α j o i l‖² ≤ N₁²`, for `F ≥ 1`:
`Σ_j Σ_i ‖(A_j u)_i‖²_{H¹} ≤ 288² B² (4 N₀² T₀² + 6 (N₀² T₁² + N₁² T₀²)) Σ_k ‖u_k‖²`. -/
theorem h1_offDiag_trueOp_sum {F ρ B N₀ N₁ : ℝ} (hF : 1 ≤ F) (hρ : 0 < ρ) (hN₀ : 0 ≤ N₀)
    (hN₁ : 0 ≤ N₁) {ι : Type*} (S : Finset ι)
    (α : ι → Option (Fin 3) → Fin 6 → Fin 3 → E3 → ℂ)
    (β : ι → Option (Fin 3) → Fin 3 → Fin 6 → E3 → ℂ)
    (hα : ∀ j ∈ S, ∀ o i l, Differentiable ℝ (α j o i l))
    (hα0 : ∀ o i l x, ∑ j ∈ S, ‖α j o i l x‖ ^ 2 ≤ N₀ ^ 2)
    (hα1 : ∀ o i l x, ∑ j ∈ S, ‖fderiv ℝ (α j o i l) x‖ ^ 2 ≤ N₁ ^ 2)
    (hβm : ∀ j ∈ S, ∀ o l k, AEStronglyMeasurable (β j o l k))
    (hβ : ∀ j ∈ S, ∀ o l k y, ‖β j o l k y‖ ≤ B)
    (hsep : ∀ j ∈ S, ∀ o i l x, α j o i l x ≠ 0 → ∀ y, ‖x - y‖ < ρ → ∀ o' l' k, β j o' l' k y = 0)
    (u : Fin 6 → L2) :
    (∀ j ∈ S, ∀ i, WInt (halfWeight 1) (𝓕₂ (trueOp F (α j) (β j) u i))) ∧
      ∑ j ∈ S, ∑ i, wSq (halfWeight 1) (𝓕₂ (trueOp F (α j) (β j) u i)) ≤
        288 ^ 2 * (B ^ 2 * (4 * N₀ ^ 2 * farT0 F ρ ^ 2 +
          6 * (N₀ ^ 2 * farT1 F ρ ^ 2 + N₁ ^ 2 * farT0 F ρ ^ 2))) * ∑ k, ‖u k‖ ^ 2 := by
  set Q := B ^ 2 * (4 * N₀ ^ 2 * farT0 F ρ ^ 2 +
    6 * (N₀ ^ 2 * farT1 F ρ ^ 2 + N₁ ^ 2 * farT0 F ρ ^ 2)) with hQ
  have hlen : ∀ o o' : Option (Fin 3), (o.toList ++ o'.toList).length ≤ 2 := fun o o' => by
    rcases o with _ | _ <;> rcases o' with _ | _ <;> simp
  -- the per-term sums over boxes
  have term : ∀ i l o k o',
      (∀ j ∈ S, WInt (halfWeight 1) (𝓕₂ (mulF (α j o i l)
        (pOp F (o.toList ++ o'.toList) (mulF (β j o' l k) (u k)))))) ∧
      ∑ j ∈ S, wSq (halfWeight 1) (𝓕₂ (mulF (α j o i l)
        (pOp F (o.toList ++ o'.toList) (mulF (β j o' l k) (u k))))) ≤ Q * ‖u k‖ ^ 2 := by
    intro i l o k o'
    have bb : ∀ j ∈ S, IsBdd (β j o' l k) := fun j hj => ⟨hβm j hj o' l k, B, hβ j hj o' l k⟩
    refine h1_offDiag_sum hF hρ hN₀ hN₁ (hlen o o') S (fun j => α j o i l)
      (fun j hj => hα j hj o i l) (hα0 o i l) (hα1 o i l) (u k)
      (fun j => mulF (β j o' l k) (u k)) (fun j hj => ?_) (fun j hj x hx => ?_)
    · filter_upwards [mulF_ae (bb j hj) (u k)] with y hy
      rw [hy, norm_mul]
      exact mul_le_mul_of_nonneg_right (hβ j hj o' l k y) (norm_nonneg _)
    · filter_upwards [mulF_ae (bb j hj) (u k)] with y hy hxy
      rw [hy, hsep j hj o i l x hx y hxy o' l k, zero_mul]
  refine ⟨fun j hj i => (wSq_trueOp_le (α j) (β j) u i fun l o k o' =>
    (term i l o k o').1 j hj).1, ?_⟩
  calc ∑ j ∈ S, ∑ i, wSq (halfWeight 1) (𝓕₂ (trueOp F (α j) (β j) u i))
      ≤ ∑ j ∈ S, ∑ i, 288 * ∑ l, ∑ o, ∑ k, ∑ o', wSq (halfWeight 1) (𝓕₂ (mulF (α j o i l)
          (pOp F (o.toList ++ o'.toList) (mulF (β j o' l k) (u k))))) :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun i _ =>
          (wSq_trueOp_le (α j) (β j) u i fun l o k o' => (term i l o k o').1 j hj).2
    _ = 288 * ∑ i, ∑ l, ∑ o, ∑ k, ∑ o', ∑ j ∈ S, wSq (halfWeight 1) (𝓕₂ (mulF (α j o i l)
          (pOp F (o.toList ++ o'.toList) (mulF (β j o' l k) (u k))))) := by
        simp only [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
    _ ≤ 288 * ∑ i : Fin 6, ∑ l : Fin 3, ∑ o : Option (Fin 3), ∑ k, ∑ o' : Option (Fin 3),
          Q * ‖u k‖ ^ 2 := by
        gcongr with i _ l _ o _ k _ o' _
        exact (term i l o k o').2
    _ = 288 ^ 2 * Q * ∑ k, ‖u k‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
        push_cast; ring

end MathlibExt.Analysis.Scattering.GaugeOffDiag3D
