/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12FTKernel3D
public import MathlibExt.Analysis.Scattering.W12PointMassTrace3D
public import MathlibExt.Analysis.Scattering.W12WindowMajorant3D
public import MathlibExt.Analysis.Scattering.W12LowPiecesHS3D
public import MathlibExt.Analysis.Scattering.W12SourceColumns3D
import Mathlib

/-!
# The window bound for the response to `div G̃_T + φ` (RC1, PT4e part b)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, proof of `lem:step7c-w12` (lines 1132-1134): "The
response to `div G̃_T + φ` has mean square Hilbert–Schmidt norm `O_φ(T^{2-n})` by Lemma 2.5,
since its input is uniformly bounded in `Ḣ⁻¹`."

`W12WindowLemma3D.window_free` needs an integrable source `s`; `div G̃_T` is only the divergence
of an `L²` field. Here the window lemma is run on the transform directly: the response kernel is
`fSym G φ (ξ)` with `ξ = κ(θ) + κ'(θ') = k(θ) − k(−θ')` and
`fSym G φ ξ = -i Σₘ ξₘ Ĝₘ(ξ) + φ̂(ξ)` (`W12FTKernel3D`), and by Cauchy–Schwarz
`‖ξ‖⁻² |fSym G φ ξ|² ≤ 2 Σₘ |Ĝₘ(ξ)|² + 2 ‖ξ‖⁻² |φ̂(ξ)|²`, which Plancherel
(`W12LowPiecesHS3D.lintegral_fourier_sq`) turns into `(2π)³ ‖G‖₂²`.

Contents.

* Section 1, kernel operators on `Weights`: an operator with a continuous bounded kernel
  `⟪k, A g⟫ = ∫θ' ∫θ conj(k θ') K(θ', θ) g(θ)` has columns (`isColRep_of_kernel`), hence
  `BesselBound A (∫⁻∫⁻ ‖K‖²)` (`besselBound_of_kernel`); kernels subtract (`kernelRep_sub`).
* Section 2, the symbol: continuity and bounds of `fSym`.
* Section 3, `window_fSym`: `𝔸_T 𝔼_a ‖K‖²_{𝔖₂} ≤ 3/(4πT) ∫ ‖ξ‖⁻² |fSym G φ ξ|²`, and
  `lintegral_fSym_le`: that integral is `≤ 2 (2π)³ Σₘ ∫ |Gₘ|² + 2 ∫ ‖ξ‖⁻² |φ̂|²`.
* Section 4, the split `Q_T = Q_A + Q_B` with `Q_B` the response to `W_T − φ` alone:
  `kernelRep_QA` (`Q_A` has kernel `fSym G̃_T φ`), `besselBound_QA` (part b, per frame),
  `window_QA` (part b, averaged, with a `T`-uniform constant `cGTil`).

Status: see the end of the file.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12FTWindow3D

open MeasureTheory Filter Set Metric Real Topology
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D (unitE)
open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12FreeKernel3D
open MathlibExt.Analysis.Scattering.W12FreeQRankOne3D
open MathlibExt.Analysis.Scattering.W12SourceColumns3D
open MathlibExt.Analysis.Scattering.W12WindowLemma3D
open MathlibExt.Analysis.Scattering.W12WindowMajorant3D
open MathlibExt.Analysis.Scattering.W12FTKernel3D
open MathlibExt.Analysis.InnerProductSpace.HSRankBound
open MathlibExt.Analysis.Scattering.W12PairingOps3D
open MathlibExt.Analysis.Scattering.W12FreeKernelSymbol3D
open MathlibExt.Analysis.Scattering.W12PointMassTrace3D
open MathlibExt.Analysis.Scattering.W12RotationRecover3D
open MathlibExt.Analysis.Scattering.W12MollifiedFamily3D
open MathlibExt.Analysis.Scattering.WeakGradZeroR3
open MathlibExt.Analysis.Scattering.W12TraceIdentity3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: operators with a continuous bounded kernel -/

section Kernel

/-- `A` has kernel `K`: `⟪k, A g⟫ = ∫θ' ∫θ conj(k θ') K(θ', θ) g(θ)`. -/
def KernelRep (A : Weights →L[ℂ] Weights) (K : ℝ → ℝ → ℂ) : Prop :=
  ∀ k g : Weights, ⟪k, A g⟫_ℂ =
    ∫ θ', ∫ θ, conj (k θ') * K θ' θ * g θ ∂circleMeasure ∂circleMeasure

variable {K K' : ℝ → ℝ → ℂ}

/-- The integrand on the product circle. -/
def kerInt (K : ℝ → ℝ → ℂ) (k g : Weights) (p : ℝ × ℝ) : ℂ := conj (k p.1) * K p.1 p.2 * g p.2

theorem integrable_kerInt (hK : Continuous fun p : ℝ × ℝ => K p.1 p.2) {C : ℝ}
    (hKC : ∀ θ' θ, ‖K θ' θ‖ ≤ C) (k g : Weights) :
    Integrable (kerInt K k g) (circleMeasure.prod circleMeasure) := by
  have hb : Integrable (fun p : ℝ × ℝ => C * (‖k p.1‖ * ‖g p.2‖))
      (circleMeasure.prod circleMeasure) :=
    ((integrable_of_L2 k).norm.mul_prod (integrable_of_L2 g).norm).const_mul C
  refine hb.mono' ?_ (Eventually.of_forall fun p => ?_)
  · exact ((Complex.continuous_conj.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable k).comp_fst).mul hK.aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable g).comp_snd
  · simp only [kerInt, norm_mul, Complex.norm_conj]
    have := hKC p.1 p.2
    have h0 : 0 ≤ ‖k p.1‖ := norm_nonneg _
    have h1 : 0 ≤ ‖g p.2‖ := norm_nonneg _
    nlinarith [mul_nonneg h0 h1]

theorem iter_eq_prod (hK : Continuous fun p : ℝ × ℝ => K p.1 p.2) {C : ℝ}
    (hKC : ∀ θ' θ, ‖K θ' θ‖ ≤ C) (k g : Weights) :
    ∫ θ', ∫ θ, conj (k θ') * K θ' θ * g θ ∂circleMeasure ∂circleMeasure =
      ∫ p, kerInt K k g p ∂(circleMeasure.prod circleMeasure) :=
  (integral_prod _ (integrable_kerInt hK hKC k g)).symm

/-- Kernels subtract. -/
theorem kernelRep_sub {A A' : Weights →L[ℂ] Weights} (hA : KernelRep A K) (hA' : KernelRep A' K')
    (hK : Continuous fun p : ℝ × ℝ => K p.1 p.2) {C : ℝ} (hKC : ∀ θ' θ, ‖K θ' θ‖ ≤ C)
    (hK' : Continuous fun p : ℝ × ℝ => K' p.1 p.2) {C' : ℝ} (hKC' : ∀ θ' θ, ‖K' θ' θ‖ ≤ C') :
    KernelRep (A - A') (fun θ' θ => K θ' θ - K' θ' θ) := by
  intro k g
  have hD : Continuous fun p : ℝ × ℝ => K p.1 p.2 - K' p.1 p.2 := hK.sub hK'
  have hDC : ∀ θ' θ, ‖K θ' θ - K' θ' θ‖ ≤ C + C' := fun θ' θ =>
    (norm_sub_le _ _).trans (add_le_add (hKC θ' θ) (hKC' θ' θ))
  rw [sub_apply, inner_sub_right, hA, hA', iter_eq_prod hK hKC,
    iter_eq_prod hK' hKC', iter_eq_prod (K := fun θ' θ => K θ' θ - K' θ' θ) hD hDC,
    ← integral_sub (integrable_kerInt hK hKC k g) (integrable_kerInt hK' hKC' k g)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [kerInt]; ring

/-- The column `θ ↦ K(·, θ)` of a kernel. -/
def kerCol (K : ℝ → ℝ → ℂ) (θ : ℝ) : Weights := toW fun θ' => K θ' θ

theorem continuous_slice (hK : Continuous fun p : ℝ × ℝ => K p.1 p.2) (θ : ℝ) :
    Continuous fun θ' => K θ' θ :=
  hK.comp (f := fun θ' => (θ', θ)) (by fun_prop)

theorem inner_kerCol (hK : Continuous fun p : ℝ × ℝ => K p.1 p.2) {C : ℝ}
    (hKC : ∀ θ' θ, ‖K θ' θ‖ ≤ C) (w : Weights) (θ : ℝ) :
    ⟪w, kerCol K θ⟫_ℂ = ∫ θ', conj (w θ') * K θ' θ ∂circleMeasure := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toW (continuous_slice hK θ) (fun θ' => hKC θ' θ)] with θ' h
  rw [kerCol, h, RCLike.inner_apply, mul_comm]

theorem isColRep_of_kernel {A : Weights →L[ℂ] Weights} (hA : KernelRep A K)
    (hK : Continuous fun p : ℝ × ℝ => K p.1 p.2) {C : ℝ} (hKC : ∀ θ' θ, ‖K θ' θ‖ ≤ C) :
    IsColRep A (kerCol K) := by
  refine ⟨fun w => ?_, ⟨C, fun θ => norm_toW_le (continuous_slice hK θ) (fun θ' => hKC θ' θ)⟩,
    fun w g => ?_⟩
  · simp_rw [inner_kerCol hK hKC w]
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => conj (w p.2) * K p.2 p.1)
        (circleMeasure.prod circleMeasure) :=
      (Complex.continuous_conj.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable w).comp_snd).mul
        (hK.comp continuous_swap).aestronglyMeasurable
    exact hm.integral_prod_right'
  · rw [hA, iter_eq_prod hK hKC, integral_prod_symm _ (integrable_kerInt hK hKC w g)]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp only [kerInt]
    rw [inner_kerCol hK hKC w θ, ← integral_mul_const]

theorem enorm_toW_sq {f : ℝ → ℂ} (hf : Continuous f) {M : ℝ} (hM : ∀ θ, ‖f θ‖ ≤ M) :
    ‖toW f‖ₑ ^ 2 = ∫⁻ θ, ‖f θ‖ₑ ^ 2 ∂circleMeasure := by
  rw [Lp.eNorm_def, eLpNorm_congr_ae (coeFn_toW hf hM)]
  have := eLpNorm_nnreal_pow_eq_lintegral (μ := circleMeasure) (p := 2) (by norm_num)
    hf.aestronglyMeasurable
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat] at this
  simpa [ENNReal.rpow_two] using this

/-- **Bessel bound of a kernel operator**: `∑ ‖A vⱼ‖² ≤ ∫θ' ∫θ ‖K(θ', θ)‖²`. -/
theorem besselBound_of_kernel {A : Weights →L[ℂ] Weights} (hA : KernelRep A K)
    (hK : Continuous fun p : ℝ × ℝ => K p.1 p.2) {C : ℝ} (hKC : ∀ θ' θ, ‖K θ' θ‖ ≤ C) :
    BesselBound A (∫⁻ θ', ∫⁻ θ, ‖K θ' θ‖ₑ ^ 2 ∂circleMeasure ∂circleMeasure).toReal := by
  have h := besselBound_of_colRep (isColRep_of_kernel hA hK hKC)
  have e : ∫⁻ θ, ‖kerCol K θ‖ₑ ^ 2 ∂circleMeasure =
      ∫⁻ θ', ∫⁻ θ, ‖K θ' θ‖ₑ ^ 2 ∂circleMeasure ∂circleMeasure := by
    simp_rw [kerCol, enorm_toW_sq (continuous_slice hK _) (fun θ' => hKC θ' _)]
    exact lintegral_lintegral_swap ((hK.comp continuous_swap).eNorm.measurable.pow_const 2).aemeasurable
  rwa [e] at h

/-- The double integral of a bounded kernel is finite. -/
theorem lintegral_kernel_lt_top {C : ℝ} (hKC : ∀ θ' θ, ‖K θ' θ‖ ≤ C) :
    ∫⁻ θ', ∫⁻ θ, ‖K θ' θ‖ₑ ^ 2 ∂circleMeasure ∂circleMeasure < ⊤ := by
  have hb : ∀ θ' θ, ‖K θ' θ‖ₑ ^ 2 ≤ ENNReal.ofReal (C ^ 2) := fun θ' θ => by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hKC θ' θ) 2)
  calc ∫⁻ θ', ∫⁻ θ, ‖K θ' θ‖ₑ ^ 2 ∂circleMeasure ∂circleMeasure
      ≤ ∫⁻ _θ', ∫⁻ _θ, ENNReal.ofReal (C ^ 2) ∂circleMeasure ∂circleMeasure :=
        lintegral_mono fun θ' => lintegral_mono fun θ => hb θ' θ
    _ < ⊤ := by simp

end Kernel

/-! ## Section 2: the symbol `fSym` -/

section Symbol

variable {G : Fin 3 → R3 → ℂ} {W : R3 → ℂ}

theorem pairFT_eq_planeFT (s : R3 → ℂ) : pairFT s = planeFT s := rfl

theorem continuous_pairFT {s : R3 → ℂ} (hs : Integrable s) : Continuous (pairFT s) :=
  continuous_planeFT hs

theorem norm_pairFT_le (s : R3 → ℂ) (ξ : R3) : ‖pairFT s ξ‖ ≤ ∫ x, ‖s x‖ := by
  unfold pairFT
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem continuous_fSym (hG : ∀ m, Integrable (G m)) (hW : Integrable W) :
    Continuous (fSym G W) := by
  unfold fSym
  have hc : ∀ m : Fin 3, Continuous fun ξ : R3 => ((ξ m : ℝ) : ℂ) := fun m =>
    Complex.continuous_ofReal.comp (continuous_apply m |>.comp (PiLp.continuous_ofLp 2 _))
  exact (continuous_const.mul (continuous_finsetSum _ fun m _ =>
    (hc m).mul (continuous_pairFT (hG m)))).add (continuous_pairFT hW)

theorem norm_fSym_le (G : Fin 3 → R3 → ℂ) (W : R3 → ℂ) (ξ : R3) :
    ‖fSym G W ξ‖ ≤ ‖ξ‖ * (∑ m, ∫ x, ‖G m x‖) + ∫ x, ‖W x‖ := by
  unfold fSym
  have h1 : ‖-Complex.I * ∑ m, ((ξ m : ℝ) : ℂ) * pairFT (G m) ξ‖ ≤
      ‖ξ‖ * (∑ m, ∫ x, ‖G m x‖) := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (by simpa using PiLp.norm_apply_le ξ m) (norm_pairFT_le _ ξ)
      (norm_nonneg _) (norm_nonneg _)
  have h2 := norm_pairFT_le W ξ
  have h3 : ‖-Complex.I * ∑ m, ((ξ m : ℝ) : ℂ) * pairFT (G m) ξ + pairFT W ξ‖ ≤
      ‖-Complex.I * ∑ m, ((ξ m : ℝ) : ℂ) * pairFT (G m) ξ‖ + ‖pairFT W ξ‖ := norm_add_le _ _
  linarith

/-- The response kernel of `div G + W` in frame `(F, e₃)` at frequency `τ`:
`K(θ', θ) = fSym G W (κ(θ) + κ'(θ'))`. -/
def kerF (G : Fin 3 → R3 → ℂ) (W : R3 → ℂ) (τ : ℝ) (F : HabFrame) (e3 : R3) (θ' θ : ℝ) : ℂ :=
  fSym G W (circleFreq τ F e3 θ + circleFreq τ F.neg e3 θ')

theorem continuous_kerF (hG : ∀ m, Integrable (G m)) (hW : Integrable W) (τ : ℝ) (F : HabFrame)
    (e3 : R3) : Continuous fun p : ℝ × ℝ => kerF G W τ F e3 p.1 p.2 := by
  unfold kerF
  exact (continuous_fSym hG hW).comp
    (((continuous_circleFreq τ F e3).comp continuous_snd).add
      ((continuous_circleFreq τ F.neg e3).comp continuous_fst))

theorem norm_kerF_le (τ : ℝ) (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1) (θ' θ : ℝ) :
    ‖kerF G W τ F e3 θ' θ‖ ≤ 6 * |τ| * (∑ m, ∫ x, ‖G m x‖) + ∫ x, ‖W x‖ := by
  refine (norm_fSym_le G W _).trans ?_
  have hS : 0 ≤ ∑ m, ∫ x, ‖G m x‖ := Finset.sum_nonneg fun m _ => integral_nonneg fun x => norm_nonneg _
  have hξ : ‖circleFreq τ F e3 θ + circleFreq τ F.neg e3 θ'‖ ≤ 6 * |τ| := by
    refine (norm_add_le _ _).trans ?_
    linarith [W12RealiseSol3D.norm_circleFreq_le τ F he3 θ,
      W12RealiseSol3D.norm_circleFreq_le τ F.neg he3 θ']
  gcongr

end Symbol

/-! ## Section 3: the window bound for `fSym` kernels -/

section Window

variable {G : Fin 3 → R3 → ℂ} {W : R3 → ℂ}

/-- The second frame's circle is the reflected first one: `κ'(θ') = -κ(2π - θ')`. -/
theorem circleFreq_neg_frame (τ : ℝ) (F : HabFrame) (e3 : R3) (θ' : ℝ) :
    circleFreq τ F.neg e3 θ' = -circleFreq τ F e3 (2 * π - θ') := by
  unfold circleFreq
  rw [Real.cos_two_pi_sub, Real.sin_two_pi_sub]
  simp only [HabFrame.neg]
  module

/-- **Window lemma for `fSym` kernels** (consumer form, any frame `F` and unit `e₃ ⊥ e₂`):
`𝔸_T 𝔼_a ‖K‖²_{𝔖₂} ≤ 3/(4πT) ∫ ‖ξ‖⁻² |fSym G W ξ|² dξ`. -/
theorem window_fSym (hG : ∀ m, Integrable (G m)) (hW : Integrable W) {T : ℝ} (hT : 0 < T)
    (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1) (h23 : ⟪F.e2, e3⟫_ℝ = 0) :
    avgT T (fun τ => dirAvg (fun F' e' => hsKer (kerF G W) τ F' e') F e3) ≤
      ENNReal.ofReal (3 / (4 * π * T)) *
        ∫⁻ ξ, (ENNReal.ofReal (‖ξ‖ ^ 2))⁻¹ * ‖fSym G W ξ‖ₑ ^ 2 := by
  set H : R3 → ℝ≥0∞ := fun ξ => ‖fSym G W ξ‖ₑ ^ 2 with hH
  have hHm : Measurable H := ((continuous_fSym hG hW).eNorm.measurable).pow_const 2
  have hred : ∀ τ, (fun F' e' => hsKer (kerF G W) τ F' e') = hsCirc H τ := by
    intro τ
    funext F' e'
    unfold hsKer hsCirc kerF
    simp_rw [circleFreq_neg_frame, ← sub_eq_add_neg]
    exact lintegral_circleMeasure_reflect (fun θ' => ∫⁻ θ, H
      (circleFreq τ F' e' θ - circleFreq τ F' e' θ') ∂circleMeasure)
  simp_rw [hred]
  exact window_abstract hHm hT F he3 h23

theorem enorm_add_sq_le (a b : ℂ) : ‖a + b‖ₑ ^ 2 ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := by
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := norm_add_le a b
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg (a + b), norm_nonneg a, norm_nonneg b]

/-- Cauchy–Schwarz for the divergence part: `‖ξ‖⁻² |Σₘ ξₘ zₘ|² ≤ Σₘ |zₘ|²`. -/
theorem inv_mul_enorm_div_le (ξ : R3) (z : Fin 3 → ℂ) :
    (ENNReal.ofReal (‖ξ‖ ^ 2))⁻¹ * ‖-Complex.I * ∑ m, ((ξ m : ℝ) : ℂ) * z m‖ₑ ^ 2 ≤
      ∑ m, ‖z m‖ₑ ^ 2 := by
  have hcs : ‖-Complex.I * ∑ m, ((ξ m : ℝ) : ℂ) * z m‖ ^ 2 ≤ ‖ξ‖ ^ 2 * ∑ m, ‖z m‖ ^ 2 := by
    have h1 : ‖-Complex.I * ∑ m, ((ξ m : ℝ) : ℂ) * z m‖ ≤ ∑ m, |ξ m| * ‖z m‖ := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun m => |ξ m|) (fun m => ‖z m‖)
    have h3 : ∑ m, |ξ m| ^ 2 = ‖ξ‖ ^ 2 := by
      rw [norm_sq_eq_sum_coord]; simp [sq_abs]
    rw [h3] at h2
    have h0 : 0 ≤ ∑ m, |ξ m| * ‖z m‖ := Finset.sum_nonneg fun m _ => by positivity
    nlinarith [norm_nonneg (-Complex.I * ∑ m, ((ξ m : ℝ) : ℂ) * z m)]
  by_cases hξ : ξ = 0
  · subst hξ
    simp
  · have hpos : 0 < ‖ξ‖ ^ 2 := by positivity
    rw [ENNReal.ofReal_inv_of_pos hpos |>.symm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    have : ∑ m, ‖z m‖ₑ ^ 2 = ENNReal.ofReal (∑ m, ‖z m‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun m _ => by positivity]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [this]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_le_iff₀ hpos]
    exact hcs

/-- **Plancherel for `planeFT`**: `∫ |ŝ|² = (2π)³ ∫ |s|²` for `s ∈ L¹ ∩ L²`. -/
theorem lintegral_pairFT_sq {s : R3 → ℂ} (h1 : Integrable s) (h2 : MemLp s 2 volume) :
    ∫⁻ ξ, ‖pairFT s ξ‖ₑ ^ 2 = ENNReal.ofReal ((2 * π) ^ 3) * ∫⁻ x, ‖s x‖ₑ ^ 2 := by
  have hc : Continuous (FourierTransformInv.fourierInv s) :=
    W12LowPiecesHS3D.continuous_fourierInv_of_integrable h1
  have e1 : (fun ξ => ‖pairFT s ξ‖ₑ ^ 2) =
      fun ξ => (fun y => ‖FourierTransformInv.fourierInv s y‖ₑ ^ 2) ((2 * π)⁻¹ • ξ) := by
    funext ξ; rw [pairFT_eq_planeFT, planeFT_eq_fourierInv]
  rw [e1, W12LowPiecesHS3D.lintegral_comp_smul_eq (hc.eNorm.measurable.pow_const 2)]
  congr 1
  have e2 : (fun y => ‖FourierTransformInv.fourierInv s y‖ₑ ^ 2) =
      fun y => (fun w => ‖FourierTransform.fourier s w‖ₑ ^ 2) (-y) := by
    funext y; rw [Real.fourierInv_eq_fourier_neg]
  have hneg := (Measure.measurePreserving_neg (volume : Measure R3)).lintegral_comp_emb
    (MeasurableEquiv.neg R3).measurableEmbedding (fun w => ‖FourierTransform.fourier s w‖ₑ ^ 2)
  rw [e2]
  refine (hneg.trans ?_)
  exact W12LowPiecesHS3D.lintegral_fourier_sq h1 h2

/-- **The bracket**: `∫ ‖ξ‖⁻² |fSym G W ξ|² ≤ 2 (2π)³ Σₘ ∫ |Gₘ|² + 2 ∫ ‖ξ‖⁻² |Ŵ|²`. -/
theorem lintegral_fSym_le (hG : ∀ m, Integrable (G m)) (hG2 : ∀ m, MemLp (G m) 2 volume) :
    ∫⁻ ξ, (ENNReal.ofReal (‖ξ‖ ^ 2))⁻¹ * ‖fSym G W ξ‖ₑ ^ 2 ≤
      2 * (ENNReal.ofReal ((2 * π) ^ 3) * ∑ m, ∫⁻ x, ‖G m x‖ₑ ^ 2) + 2 * hdotNegOneSq W := by
  have hpt : ∀ ξ : R3, (ENNReal.ofReal (‖ξ‖ ^ 2))⁻¹ * ‖fSym G W ξ‖ₑ ^ 2 ≤
      2 * ∑ m, ‖pairFT (G m) ξ‖ₑ ^ 2 +
        2 * ((ENNReal.ofReal (‖ξ‖ ^ 2))⁻¹ * ‖pairFT W ξ‖ₑ ^ 2) := by
    intro ξ
    calc (ENNReal.ofReal (‖ξ‖ ^ 2))⁻¹ * ‖fSym G W ξ‖ₑ ^ 2
        ≤ (ENNReal.ofReal (‖ξ‖ ^ 2))⁻¹ *
            (2 * ‖-Complex.I * ∑ m, ((ξ m : ℝ) : ℂ) * pairFT (G m) ξ‖ₑ ^ 2 +
              2 * ‖pairFT W ξ‖ₑ ^ 2) := by
          unfold fSym; gcongr; exact enorm_add_sq_le _ _
      _ = 2 * ((ENNReal.ofReal (‖ξ‖ ^ 2))⁻¹ *
            ‖-Complex.I * ∑ m, ((ξ m : ℝ) : ℂ) * pairFT (G m) ξ‖ₑ ^ 2) +
          2 * ((ENNReal.ofReal (‖ξ‖ ^ 2))⁻¹ * ‖pairFT W ξ‖ₑ ^ 2) := by ring
      _ ≤ _ := by gcongr; exact inv_mul_enorm_div_le ξ _
  have hm : ∀ m, Measurable fun ξ => ‖pairFT (G m) ξ‖ₑ ^ 2 := fun m =>
    ((continuous_pairFT (hG m)).eNorm.measurable).pow_const 2
  have hsum : ∑ m, ∫⁻ ξ, ‖pairFT (G m) ξ‖ₑ ^ 2 =
      ENNReal.ofReal ((2 * π) ^ 3) * ∑ m, ∫⁻ x, ‖G m x‖ₑ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => lintegral_pairFT_sq (hG m) (hG2 m)
  have hA : ∫⁻ ξ, 2 * ∑ m, ‖pairFT (G m) ξ‖ₑ ^ 2 = 2 * ∑ m, ∫⁻ ξ, ‖pairFT (G m) ξ‖ₑ ^ 2 := by
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun m _ => hm m),
      lintegral_finsetSum _ fun m _ => hm m]
  have hB : ∫⁻ ξ, 2 * ((ENNReal.ofReal (‖ξ‖ ^ 2))⁻¹ * ‖pairFT W ξ‖ₑ ^ 2) =
      2 * hdotNegOneSq W := by
    rw [lintegral_const_mul' _ _ (by norm_num)]
    rfl
  calc ∫⁻ ξ, (ENNReal.ofReal (‖ξ‖ ^ 2))⁻¹ * ‖fSym G W ξ‖ₑ ^ 2
      ≤ ∫⁻ ξ, (2 * ∑ m, ‖pairFT (G m) ξ‖ₑ ^ 2 +
          2 * ((ENNReal.ofReal (‖ξ‖ ^ 2))⁻¹ * ‖pairFT W ξ‖ₑ ^ 2)) := lintegral_mono hpt
    _ = (∫⁻ ξ, 2 * ∑ m, ‖pairFT (G m) ξ‖ₑ ^ 2) +
          ∫⁻ ξ, 2 * ((ENNReal.ofReal (‖ξ‖ ^ 2))⁻¹ * ‖pairFT W ξ‖ₑ ^ 2) :=
        lintegral_add_left ((Finset.measurable_sum _ fun m _ => hm m).const_mul 2) _
    _ = _ := by rw [hA, hB, hsum]


/-- **`L¹ ∩ L²` is in `Ḣ⁻¹(ℝ³)`**: `∫ ‖ξ‖⁻² |ŝ(ξ)|² < ∞` (near `0` by `|ŝ| ≤ ‖s‖₁` and
`‖ξ‖⁻² ∈ L¹_loc(ℝ³)`, away from `0` by Plancherel). -/
theorem hdotNegOneSq_lt_top {s : R3 → ℂ} (h1 : Integrable s) (h2 : MemLp s 2 volume) :
    hdotNegOneSq s < ⊤ := by
  set f : R3 → ℝ≥0∞ := fun ξ => (ENNReal.ofReal (‖ξ‖ ^ 2))⁻¹ * ‖planeFT s ξ‖ₑ ^ 2 with hf
  set M : ℝ := ∫ x, ‖s x‖
  have hball : ∫⁻ ξ in Metric.ball (0 : R3) 1, f ξ < ⊤ := by
    have hg : IntegrableOn (fun ξ : R3 => (‖ξ‖ ^ 2)⁻¹) (Metric.ball 0 1) volume := by
      refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2) (by simp) (by simp; norm_num)
        (Eventually.of_forall fun ξ => ?_) (by fun_prop)
      rw [one_mul, Real.rpow_neg (norm_nonneg _), Real.rpow_two, norm_inv, norm_pow, norm_norm]
    have hfin := hg.hasFiniteIntegral
    unfold HasFiniteIntegral at hfin
    have hle : ∀ᵐ ξ ∂(volume.restrict (Metric.ball (0 : R3) 1)),
        f ξ ≤ ENNReal.ofReal (M ^ 2) * ‖(‖ξ‖ ^ 2)⁻¹‖ₑ := by
      have h0 : ∀ᵐ ξ ∂(volume : Measure R3), ξ ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
      filter_upwards [ae_restrict_of_ae h0] with ξ hξ
      have hpos : 0 < ‖ξ‖ ^ 2 := by positivity
      rw [hf, ← ofReal_norm, norm_inv, norm_pow, norm_norm, ENNReal.ofReal_inv_of_pos hpos,
        mul_comm]
      show (ENNReal.ofReal (‖ξ‖ ^ 2))⁻¹ * ‖planeFT s ξ‖ₑ ^ 2 ≤ _
      gcongr
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (norm_pairFT_le s ξ) 2)
    calc ∫⁻ ξ in Metric.ball (0 : R3) 1, f ξ
        ≤ ∫⁻ ξ in Metric.ball (0 : R3) 1, ENNReal.ofReal (M ^ 2) * ‖(‖ξ‖ ^ 2)⁻¹‖ₑ :=
          lintegral_mono_ae hle
      _ = ENNReal.ofReal (M ^ 2) * ∫⁻ ξ in Metric.ball (0 : R3) 1, ‖(‖ξ‖ ^ 2)⁻¹‖ₑ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  have hout : ∫⁻ ξ in (Metric.ball (0 : R3) 1)ᶜ, f ξ < ⊤ := by
    have hle : ∀ ξ ∈ (Metric.ball (0 : R3) 1)ᶜ, f ξ ≤ ‖pairFT s ξ‖ₑ ^ 2 := by
      intro ξ hξ
      have h1' : 1 ≤ ‖ξ‖ := by simpa using hξ
      have : (ENNReal.ofReal (‖ξ‖ ^ 2))⁻¹ ≤ 1 := by
        rw [ENNReal.inv_le_one, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by nlinarith)
      calc f ξ ≤ 1 * ‖planeFT s ξ‖ₑ ^ 2 := by
            show (ENNReal.ofReal (‖ξ‖ ^ 2))⁻¹ * ‖planeFT s ξ‖ₑ ^ 2 ≤ _; gcongr
        _ = _ := by rw [one_mul]; rfl
    calc ∫⁻ ξ in (Metric.ball (0 : R3) 1)ᶜ, f ξ
        ≤ ∫⁻ ξ in (Metric.ball (0 : R3) 1)ᶜ, ‖pairFT s ξ‖ₑ ^ 2 :=
          setLIntegral_mono' measurableSet_ball.compl hle
      _ ≤ ∫⁻ ξ, ‖pairFT s ξ‖ₑ ^ 2 := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal ((2 * π) ^ 3) * ∫⁻ x, ‖s x‖ₑ ^ 2 := lintegral_pairFT_sq h1 h2
      _ < ⊤ := by
        refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
        have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num)
          h2.eLpNorm_lt_top
        simpa [ENNReal.rpow_two] using this
  rw [hdotNegOneSq, ← lintegral_add_compl _ measurableSet_ball]
  exact ENNReal.add_lt_top.2 ⟨hball, hout⟩

end Window


/-! ## Section 4: the split `Q_T = Q_A + Q_B` and the window bound for `Q_A` -/

section Split

theorem kernelRep_congr {A : Weights →L[ℂ] Weights} {K K' : ℝ → ℝ → ℂ} (hA : KernelRep A K)
    (h : ∀ θ' θ, K θ' θ = K' θ' θ) : KernelRep A K' := by
  have : K = K' := funext fun θ' => funext fun θ => h θ' θ
  exact this ▸ hA

theorem pairFT_zero (ξ : R3) : pairFT (fun _ => (0 : ℂ)) ξ = 0 := by
  simp [pairFT]

theorem pairFT_zeroLp (ξ : R3) :
    pairFT (fun x => (0 : Lp ℂ ∞ (volume : Measure R3)) x) ξ = 0 := by
  rw [pairFT_congr_ae ae_zeroLp, pairFT_zero]

variable {η : R3 → ℂ} (hη : Continuous η) (hηc : HasCompactSupport η)

/-- The point-mass potential `V_B = W_T - φ = (V_{1,T} - V_{2,T}) - φ`. -/
def vB (T : ℝ) (h₁ h₂ : R3 → ℝ) (φ : Lp ℂ ∞ (volume : Measure R3)) :
    Lp ℂ ∞ (volume : Measure R3) :=
  molV T (expW h₁) h₁ - molV T (expW h₂) h₂ - φ

/-- `Q_B = Q_{W_T - φ}`, the response to the potential `W_T - φ` alone. -/
def QB (T τ : ℝ) (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1) (h₁ h₂ : R3 → ℝ)
    (φ : Lp ℂ ∞ (volume : Measure R3)) : Weights →L[ℂ] Weights :=
  freeQ (τ := τ) F hη hηc he3 0 (vB T h₁ h₂ φ) (fun _ => 0)

/-- `Q_A = Q_T - Q_B`, the response to `div G̃_T + φ`. -/
def QA (T τ : ℝ) (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1) (h₁ h₂ : R3 → ℝ)
    (φ : Lp ℂ ∞ (volume : Measure R3)) : Weights →L[ℂ] Weights :=
  QT hη hηc h₁ h₂ T τ F he3 - QB hη hηc T τ F he3 h₁ h₂ φ

theorem qT_eq_qA_add_qB (T τ : ℝ) (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1) (h₁ h₂ : R3 → ℝ)
    (φ : Lp ℂ ∞ (volume : Measure R3)) :
    QT hη hηc h₁ h₂ T τ F he3 = QA hη hηc T τ F he3 h₁ h₂ φ + QB hη hηc T τ F he3 h₁ h₂ φ := by
  simp [QA]

theorem ae_vB (T : ℝ) (h₁ h₂ : R3 → ℝ) (φ : Lp ℂ ∞ (volume : Measure R3)) :
    (fun x => vB T h₁ h₂ φ x) =ᵐ[volume] fun x => wT T h₁ h₂ x - φ x := by
  filter_upwards [Lp.coeFn_sub (molV T (expW h₁) h₁ - molV T (expW h₂) h₂) φ,
    Lp.coeFn_sub (molV T (expW h₁) h₁) (molV T (expW h₂) h₂)] with x e1 e2
  simp only [vB, wT]
  rw [e1, Pi.sub_apply, e2, Pi.sub_apply]

variable {h₁ h₂ : R3 → ℝ} {a₁ a₂ : R3 → R3} {B R : ℝ}
  (hh₁ : MemLp h₁ 2 volume) (hB₁ : ∀ x, |h₁ x| ≤ B) (hR₁ : ∀ y, R < ‖y‖ → h₁ y = 0)
  (hw₁ : HasWeakGrad h₁ a₁) (ha₁ : MemLp a₁ 2 volume)
  (hh₂ : MemLp h₂ 2 volume) (hB₂ : ∀ x, |h₂ x| ≤ B) (hR₂ : ∀ y, R < ‖y‖ → h₂ y = 0)
  (hw₂ : HasWeakGrad h₂ a₂) (ha₂ : MemLp a₂ 2 volume)
  {τ : ℝ} (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1)
  (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0)
  (hη1 : ∀ x, ‖x‖ ≤ R + 1 → conj (η x) * η x = 1)
  {φ : Lp ℂ ∞ (volume : Measure R3)} (hφ : Integrable (fun x => φ x))
  (hηφ : ∀ᵐ x ∂(volume : Measure R3), conj (η x) * η x = 1 ∨ φ x = 0)

include hh₁ hB₁ hR₁ hh₂ hB₂ hR₂ in
theorem integrable_wT (T : ℝ) : Integrable (wT T h₁ h₂) :=
  (integrable_molV T hh₁ hB₁ hR₁).sub (integrable_molV T hh₂ hB₂ hR₂)

include hh₁ hB₁ hR₁ hh₂ hB₂ hR₂ hφ in
theorem integrable_vB (T : ℝ) : Integrable (fun x => vB T h₁ h₂ φ x) :=
  (((integrable_molV T hh₁ hB₁ hR₁).sub (integrable_molV T hh₂ hB₂ hR₂)).sub hφ).congr
    (ae_vB T h₁ h₂ φ).symm

include hh₁ hB₁ hR₁ hh₂ hB₂ hR₂ hη1 hηφ in
theorem hηr_vB (T : ℝ) :
    ∀ᵐ x ∂(volume : Measure R3), conj (η x) * η x = 1 ∨ vB T h₁ h₂ φ x = 0 := by
  filter_upwards [molCoef_hηr T hh₁ hB₁ hR₁ hη1, molCoef_hηr T hh₂ hB₂ hR₂ hη1, hηφ,
    ae_vB T h₁ h₂ φ] with x e1 e2 e3 e4
  rcases e1 with e1 | e1
  · exact Or.inl e1
  rcases e2 with e2 | e2
  · exact Or.inl e2
  rcases e3 with e3 | e3
  · exact Or.inl e3
  refine Or.inr ?_
  rw [e4, wT, e1.2.1, e2.2.1, e3]; simp

include hh₁ hB₁ hR₁ hw₁ ha₁ he3 h13 h23 hη1 in
/-- One medium's response has kernel `kerF (a_T ∇h) V_T`. -/
theorem kernelRep_freeQ_mol (T : ℝ) :
    KernelRep (freeQ (τ := τ) F hη hηc he3 (molR T (expW h₁) h₁) (molV T (expW h₁) h₁)
        (molG T (expW h₁) h₁))
      (kerF (gA T h₁ a₁) (fun x => molV T (expW h₁) h₁ x) τ F e3) := by
  intro k g
  rw [inner_freeQ_kernel F hη hηc he3 _ _ _ (molCoef_hηr T hh₁ hB₁ hR₁ hη1)
    (integrable_molR T hh₁ hB₁ hR₁) (integrable_molV T hh₁ hB₁ hR₁)
    (integrable_molG T hh₁ hB₁ hR₁)]
  simp_rw [freeKerQ_mol_eq hh₁ hB₁ hR₁ hw₁ ha₁ F he3 h13 h23]
  rfl

include hh₁ hB₁ hR₁ hh₂ hB₂ hR₂ hη1 hφ hηφ he3 h13 h23 in
/-- `Q_B` has kernel `kerF 0 V_B`. -/
theorem kernelRep_QB (T : ℝ) :
    KernelRep (QB hη hηc T τ F he3 h₁ h₂ φ)
      (kerF (fun _ _ => 0) (fun x => vB T h₁ h₂ φ x) τ F e3) := by
  intro k g
  rw [QB, inner_freeQ_kernel F hη hηc he3 _ _ _
    (hηr_pot (vB T h₁ h₂ φ) (hηr_vB hh₁ hB₁ hR₁ hh₂ hB₂ hR₂ hη1 hηφ T)) integrable_zeroLp
    (integrable_vB hh₁ hB₁ hR₁ hh₂ hB₂ hR₂ hφ T) (fun _ => integrable_zeroLp)]
  simp_rw [freeKerQ_symbol F he3 h13 h23, pairFT_zeroLp]
  simp [kerF, fSym, pairFT_zero]

include hh₁ hB₁ hR₁ hw₁ ha₁ in
theorem continuous_kerF_mol (T τ : ℝ) (F : HabFrame) (e3 : R3) :
    Continuous fun p : ℝ × ℝ =>
      kerF (gA T h₁ a₁) (fun x => molV T (expW h₁) h₁ x) τ F e3 p.1 p.2 :=
  continuous_kerF (integrable_gA hh₁ hB₁ hR₁ hw₁ ha₁ T) (integrable_molV T hh₁ hB₁ hR₁) τ F e3

include hh₁ hB₁ hR₁ hw₁ ha₁ hh₂ hB₂ hR₂ hw₂ ha₂ he3 h13 h23 hη1 hφ hηφ in
/-- **`Q_A` has kernel `kerF G̃_T φ`**, the transform of `div G̃_T + φ`. -/
theorem kernelRep_QA (T : ℝ) :
    KernelRep (QA hη hηc T τ F he3 h₁ h₂ φ) (kerF (gTil T h₁ a₁ h₂ a₂) (fun x => φ x) τ F e3) := by
  have i1 := integrable_gA hh₁ hB₁ hR₁ hw₁ ha₁ T
  have i2 := integrable_gA hh₂ hB₂ hR₂ hw₂ ha₂ T
  have v1 := integrable_molV T hh₁ hB₁ hR₁
  have v2 := integrable_molV T hh₂ hB₂ hR₂
  have vb := integrable_vB hh₁ hB₁ hR₁ hh₂ hB₂ hR₂ hφ T
  have z : ∀ m : Fin 3, Integrable (fun _ : R3 => (0 : ℂ)) := fun _ => integrable_zero _ _ _
  have k1 := kernelRep_freeQ_mol (τ := τ) hη hηc hh₁ hB₁ hR₁ hw₁ ha₁ F he3 h13 h23 hη1 T
  have k2 := kernelRep_freeQ_mol (τ := τ) hη hηc hh₂ hB₂ hR₂ hw₂ ha₂ F he3 h13 h23 hη1 T
  have k12 := kernelRep_sub k1 k2 (continuous_kerF i1 v1 τ F e3) (norm_kerF_le τ F he3)
    (continuous_kerF i2 v2 τ F e3) (norm_kerF_le τ F he3)
  have kb := kernelRep_QB (τ := τ) hη hηc hh₁ hB₁ hR₁ hh₂ hB₂ hR₂ F he3 h13 h23 hη1 hφ hηφ T
  have kA := kernelRep_sub k12 kb
    ((continuous_kerF i1 v1 τ F e3).sub (continuous_kerF i2 v2 τ F e3))
    (fun θ' θ => (norm_sub_le _ _).trans
      (add_le_add (norm_kerF_le τ F he3 θ' θ) (norm_kerF_le τ F he3 θ' θ)))
    (continuous_kerF z vb τ F e3) (norm_kerF_le τ F he3)
  refine kernelRep_congr kA fun θ' θ => ?_
  have hG : ∀ m ξ, pairFT (gTil T h₁ a₁ h₂ a₂ m) ξ =
      pairFT (gA T h₁ a₁ m) ξ - pairFT (gA T h₂ a₂ m) ξ := fun m ξ => pairFT_sub (i1 m) (i2 m) ξ
  have hV : ∀ ξ, pairFT (fun x => vB T h₁ h₂ φ x) ξ = pairFT (fun x => molV T (expW h₁) h₁ x) ξ -
      pairFT (fun x => molV T (expW h₂) h₂ x) ξ - pairFT (fun x => φ x) ξ := by
    intro ξ
    rw [pairFT_congr_ae (ae_vB T h₁ h₂ φ), pairFT_sub (integrable_wT hh₁ hB₁ hR₁ hh₂ hB₂ hR₂ T) hφ,
      show pairFT (wT T h₁ h₂) ξ = _ from pairFT_sub v1 v2 ξ]
  simp only [kerF, fSym, hG, hV, pairFT_zero, mul_zero, Finset.sum_const_zero, mul_sub,
    Finset.sum_sub_distrib]
  ring

/-! ### The Hilbert–Schmidt (Bessel) bound and the window bound for `Q_A` -/

include hh₁ hB₁ hR₁ hw₁ ha₁ hh₂ hB₂ hR₂ hw₂ ha₂ he3 h13 h23 hη1 hφ hηφ in
/-- **Bessel bound of `Q_A`** by its Hilbert–Schmidt kernel norm, finite per frame. -/
theorem besselBound_QA (T : ℝ) :
    BesselBound (QA hη hηc T τ F he3 h₁ h₂ φ)
        (hsKer (kerF (gTil T h₁ a₁ h₂ a₂) (fun x => φ x)) τ F e3).toReal ∧
      hsKer (kerF (gTil T h₁ a₁ h₂ a₂) (fun x => φ x)) τ F e3 < ⊤ := by
  have iG : ∀ m, Integrable (gTil T h₁ a₁ h₂ a₂ m) := fun m =>
    (integrable_gA hh₁ hB₁ hR₁ hw₁ ha₁ T m).sub (integrable_gA hh₂ hB₂ hR₂ hw₂ ha₂ T m)
  exact ⟨besselBound_of_kernel
      (kernelRep_QA hη hηc hh₁ hB₁ hR₁ hw₁ ha₁ hh₂ hB₂ hR₂ hw₂ ha₂ F he3 h13 h23 hη1 hφ hηφ T)
      (continuous_kerF iG hφ τ F e3) (norm_kerF_le τ F he3),
    lintegral_kernel_lt_top (norm_kerF_le τ F he3)⟩

end Split

/-! ## Section 5: the `T`-uniform `L²` bound on `G̃_T` and the consumer-form window bound -/

section Uniform

variable {h₁ h₂ : R3 → ℝ} {a₁ a₂ : R3 → R3} {B R : ℝ}
  (hh₁ : MemLp h₁ 2 volume) (hB₁ : ∀ x, |h₁ x| ≤ B) (hR₁ : ∀ y, R < ‖y‖ → h₁ y = 0)
  (hw₁ : HasWeakGrad h₁ a₁) (ha₁ : MemLp a₁ 2 volume)
  (hh₂ : MemLp h₂ 2 volume) (hB₂ : ∀ x, |h₂ x| ≤ B) (hR₂ : ∀ y, R < ‖y‖ → h₂ y = 0)
  (hw₂ : HasWeakGrad h₂ a₂) (ha₂ : MemLp a₂ 2 volume)

theorem norm_unitE' (m : Fin 3) : ‖unitE m‖ = 1 := by
  simp [unitE]

include hB₁ in
theorem norm_gA_le (T : ℝ) (m : Fin 3) (x : R3) :
    ‖gA T h₁ a₁ m x‖ ≤ Real.exp (4 * B) * ‖a₁ x‖ := by
  have h1 := abs_two_aT_le hB₁ T x
  have hpos : 0 < aT T h₁ x := Real.exp_pos _
  have h2 : |inner ℝ (a₁ x) (unitE m)| ≤ ‖a₁ x‖ := by
    simpa [norm_unitE'] using abs_real_inner_le_norm (a₁ x) (unitE m)
  rw [gA, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hpos] at h1
  exact mul_le_mul (by linarith) h2 (abs_nonneg _) (Real.exp_pos _).le

include hh₁ hB₁ hR₁ hw₁ ha₁ in
theorem memLp_gA (T : ℝ) (m : Fin 3) : MemLp (gA T h₁ a₁ m) 2 volume :=
  (ha₁.const_smul (Real.exp (4 * B))).of_le
    (integrable_gA hh₁ hB₁ hR₁ hw₁ ha₁ T m).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact norm_gA_le hB₁ T m x)

include hh₁ hB₁ hR₁ hw₁ ha₁ hh₂ hB₂ hR₂ hw₂ ha₂ in
theorem memLp_gTil (T : ℝ) (m : Fin 3) : MemLp (gTil T h₁ a₁ h₂ a₂ m) 2 volume :=
  (memLp_gA hh₁ hB₁ hR₁ hw₁ ha₁ T m).sub (memLp_gA hh₂ hB₂ hR₂ hw₂ ha₂ T m)

include hB₁ hB₂ in
theorem enorm_gTil_sq_le (T : ℝ) (m : Fin 3) (x : R3) :
    ‖gTil T h₁ a₁ h₂ a₂ m x‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * Real.exp (8 * B)) * (‖a₁ x‖ₑ ^ 2 + ‖a₂ x‖ₑ ^ 2) := by
  have g1 := norm_gA_le hB₁ (a₁ := a₁) T m x
  have g2 := norm_gA_le hB₂ (a₁ := a₂) T m x
  have hs : ‖gTil T h₁ a₁ h₂ a₂ m x‖ ≤ ‖gA T h₁ a₁ m x‖ + ‖gA T h₂ a₂ m x‖ := norm_sub_le _ _
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e8 : Real.exp (8 * B) = Real.exp (4 * B) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  have hE := Real.exp_pos (4 * B)
  have n1 := norm_nonneg (gA T h₁ a₁ m x)
  have n2 := norm_nonneg (gA T h₂ a₂ m x)
  have n0 := norm_nonneg (gTil T h₁ a₁ h₂ a₂ m x)
  rw [e8]
  nlinarith [sq_nonneg (‖gA T h₁ a₁ m x‖ - ‖gA T h₂ a₂ m x‖),
    mul_le_mul g1 g1 n1 (by positivity), mul_le_mul g2 g2 n2 (by positivity)]

include hB₁ hB₂ ha₁ in
/-- **`T`-uniform bound on the divergence part**: for every `T`,
`Σₘ ∫ |G̃_{T,m}|² ≤ 6 e^{8B} (∫ |∇h₁|² + ∫ |∇h₂|²)`. -/
theorem lintegral_gTil_le (T : ℝ) :
    ∑ m, ∫⁻ x, ‖gTil T h₁ a₁ h₂ a₂ m x‖ₑ ^ 2 ≤
      ENNReal.ofReal (6 * Real.exp (8 * B)) * ((∫⁻ x, ‖a₁ x‖ₑ ^ 2) + ∫⁻ x, ‖a₂ x‖ₑ ^ 2) := by
  have hm : ∀ m : Fin 3, ∫⁻ x, ‖gTil T h₁ a₁ h₂ a₂ m x‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * Real.exp (8 * B)) * ((∫⁻ x, ‖a₁ x‖ₑ ^ 2) + ∫⁻ x, ‖a₂ x‖ₑ ^ 2) := by
    intro m
    refine (lintegral_mono fun x => enorm_gTil_sq_le hB₁ hB₂ T m x).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    exact le_of_eq (lintegral_add_left' (ha₁.aestronglyMeasurable.eNorm.pow_const 2) _)
  refine (Finset.sum_le_sum fun m _ => hm m).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  congr 1
  rw [show (6 : ℝ) * Real.exp (8 * B) = 3 * (2 * Real.exp (8 * B)) by ring,
    ENNReal.ofReal_mul (by norm_num)]
  norm_num

include ha₁ ha₂ in
theorem lintegral_a_lt_top : (∫⁻ x, ‖a₁ x‖ₑ ^ 2) + ∫⁻ x, ‖a₂ x‖ₑ ^ 2 < ⊤ := by
  have e : ∀ {a : R3 → R3}, MemLp a 2 volume → ∫⁻ x, ‖a x‖ₑ ^ 2 < ⊤ := fun {a} ha => by
    have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num)
      ha.eLpNorm_lt_top
    simpa [ENNReal.rpow_two] using this
  exact ENNReal.add_lt_top.2 ⟨e ha₁, e ha₂⟩

variable {η : R3 → ℂ} (hη : Continuous η) (hηc : HasCompactSupport η)
  (hη1 : ∀ x, ‖x‖ ≤ R + 1 → conj (η x) * η x = 1)
  {φ : Lp ℂ ∞ (volume : Measure R3)} (hφ : Integrable (fun x => φ x))
  (hφ2 : MemLp (fun x => φ x) 2 volume)

include hh₁ hB₁ hR₁ hw₁ ha₁ hh₂ hB₂ hR₂ hw₂ ha₂ hφ in
/-- **PT4e (b), consumer form.** For any frame `F` and unit `e₃ ⊥ e₂`, `T > 0` and a fixed
`φ`, the averaged Hilbert–Schmidt norm of the kernel of `Q_A` (the response to
`div G̃_T + φ`) is `≤ 3/(4πT) · (2 (2π)³ Σₘ ‖G̃_{T,m}‖₂² + 2 ‖φ‖²_{Ḣ⁻¹})`. -/
theorem window_QA {T : ℝ} (hT : 0 < T) (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1)
    (h23 : ⟪F.e2, e3⟫_ℝ = 0) :
    avgT T (fun τ => dirAvg (fun F' e' =>
        hsKer (kerF (gTil T h₁ a₁ h₂ a₂) (fun x => φ x)) τ F' e') F e3) ≤
      ENNReal.ofReal (3 / (4 * π * T)) *
        (2 * (ENNReal.ofReal ((2 * π) ^ 3) * ∑ m, ∫⁻ x, ‖gTil T h₁ a₁ h₂ a₂ m x‖ₑ ^ 2) +
          2 * hdotNegOneSq (fun x => φ x)) := by
  have iG : ∀ m, Integrable (gTil T h₁ a₁ h₂ a₂ m) := fun m =>
    (integrable_gA hh₁ hB₁ hR₁ hw₁ ha₁ T m).sub (integrable_gA hh₂ hB₂ hR₂ hw₂ ha₂ T m)
  refine (window_fSym iG hφ hT F he3 h23).trans ?_
  gcongr
  exact lintegral_fSym_le iG (memLp_gTil hh₁ hB₁ hR₁ hw₁ ha₁ hh₂ hB₂ hR₂ hw₂ ha₂ T)

include hh₁ hB₁ hR₁ hw₁ ha₁ hh₂ hB₂ hR₂ hw₂ ha₂ hφ in
/-- **PT4e (b), `T`-uniform form**: `𝔸_T 𝔼_a ‖K_{Q_A}‖²_{𝔖₂} ≤ C/T` with
`C = 3/(4π) · (12 (2π)³ e^{8B} (‖∇h₁‖₂² + ‖∇h₂‖₂²) + 2 ‖φ‖²_{Ḣ⁻¹})`, independent of `T`. -/
theorem window_QA_uniform {T : ℝ} (hT : 0 < T) (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1)
    (h23 : ⟪F.e2, e3⟫_ℝ = 0) :
    avgT T (fun τ => dirAvg (fun F' e' =>
        hsKer (kerF (gTil T h₁ a₁ h₂ a₂) (fun x => φ x)) τ F' e') F e3) ≤
      ENNReal.ofReal (3 / (4 * π * T)) *
        (2 * (ENNReal.ofReal ((2 * π) ^ 3) * (ENNReal.ofReal (6 * Real.exp (8 * B)) *
          ((∫⁻ x, ‖a₁ x‖ₑ ^ 2) + ∫⁻ x, ‖a₂ x‖ₑ ^ 2))) + 2 * hdotNegOneSq (fun x => φ x)) := by
  refine (window_QA hh₁ hB₁ hR₁ hw₁ ha₁ hh₂ hB₂ hR₂ hw₂ ha₂ hφ hT F he3 h23).trans ?_
  gcongr
  exact lintegral_gTil_le hB₁ ha₁ hB₂ T

end Uniform

end MathlibExt.Analysis.Scattering.W12FTWindow3D
