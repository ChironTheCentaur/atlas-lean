/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D
public import MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Krupchyk–Uhlmann rung M3, part 3a: the real-scale mollifier and the Cauchy-transform phase

Krupchyk–Uhlmann (arXiv:1206.4727, §4) build CGO solutions `e^{x·ζ}(e^{Φ♯} + r)` for bounded
magnetic potentials with a phase `Φ♯` solving `ζ·∇Φ♯ + i ζ·A♯ = 0`, where `A♯ = A ⋆ ρ_ε` is a
mollification at a real scale `ε` (later `ε = s^{-σ}`). This file supplies both ingredients.
It is published, standard material; this is a formalization, not new mathematics.

## Mollifier (`mollR`)
`ρ_ε` is the normalised `ContDiffBump` with `rIn = ε/2`, `rOut = ε`; then `ρ_ε(x) = ε⁻³ ρ₁(x/ε)`
(`mollK_eq_scale`), `∂(f ⋆ ρ_ε) = f ⋆ ∂ρ_ε` (`pd_conv`), so
`‖∂^α f♯‖∞ ≤ ‖f‖∞ ε^{-|α|} ‖∂^α ρ₁‖_{L¹}`
(`exists_norm_pd_mollR_le`), and `f♯ → f` in `L^p` as `ε → 0⁺` (`tendsto_eLpNorm_mollR_sub`, the
real-scale version of the `L^p` mollifier lemma copied from AH97a into
`BoundedMagneticCalderonIdentity3D`).

## Phase (`cauchyPhase`)
For `ζ₀ = e₁ + i e₂` with `e₁, e₂` orthonormal (`IsUnitCR`) and `g` smooth with compact support,
`Φ(x) = (2π)⁻¹ ∫_ℂ g(x - w₁e₁ - w₂e₂)/w dw`. Differentiation under the integral (`1/|w|` is
integrable on discs) gives `∂Φ = Φ[∂g]` and smoothness; the `∂̄`-equation `ζ₀·∇Φ = g`
(`dbar_cauchyPhase`) is the Cauchy–Pompeiu formula `∫_ℂ (∂₁h + i∂₂h)/w = -2π h(0)`
(`integral_dbar_div`), proved in polar coordinates: `r (∂₁h + i∂₂h)/w = ∂_r H + (i/r) ∂_θ H`.
The sup bound depends only on the support radius (`exists_norm_cauchyPhase_le`), hence is
uniform in `ε`. `kuPhase_spec` packages everything for the CGO assembly.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Convolution Pointwise

local notation "Lc" => ContinuousLinearMap.lsmul ℝ ℂ

namespace MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D

open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D
  (eLpNorm_lconv_le pd_eq_zero_of_notMem_tsupport)
open MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract (IsCRZeta)

/-! ## 1. Real-scale mollifier -/

/-- Bump with `rIn = ε/2`, `rOut = ε` for `0 < ε` (junk radius `1` otherwise). -/
def bumpR (ε : ℝ) : ContDiffBump (0 : R3) :=
  if h : 0 < ε then ⟨ε / 2, ε, by positivity, by linarith⟩
  else ⟨1 / 2, 1, by norm_num, by norm_num⟩

theorem bumpR_rIn {ε : ℝ} (h : 0 < ε) : (bumpR ε).rIn = ε / 2 := by simp [bumpR, h]

theorem bumpR_rOut {ε : ℝ} (h : 0 < ε) : (bumpR ε).rOut = ε := by simp [bumpR, h]

/-- Normalised kernel `ρ_ε`, complex-valued. -/
def mollK (ε : ℝ) (x : R3) : ℂ := ((bumpR ε).normed volume x : ℂ)

/-- `f♯ = f ⋆ ρ_ε`. -/
def mollR (ε : ℝ) (f : R3 → ℂ) : R3 → ℂ := f ⋆[Lc, volume] mollK ε

theorem contDiff_mollK (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (mollK ε) :=
  Complex.ofRealCLM.contDiff.comp (bumpR ε).contDiff_normed

theorem hasCompactSupport_mollK (ε : ℝ) : HasCompactSupport (mollK ε) :=
  (bumpR ε).hasCompactSupport_normed.comp_left Complex.ofReal_zero

theorem mollK_eq_zero {ε : ℝ} (hε : 0 < ε) {y : R3} (hy : ε ≤ ‖y‖) : mollK ε y = 0 := by
  have : y ∉ Function.support ((bumpR ε).normed volume) := by
    rw [(bumpR ε).support_normed_eq, bumpR_rOut hε]; simpa using hy
  simp [mollK, Function.notMem_support.1 this]

theorem contDiff_mollR (ε : ℝ) {f : R3 → ℂ} (hf : LocallyIntegrable f volume) :
    ContDiff ℝ (⊤ : ℕ∞) (mollR ε f) :=
  (hasCompactSupport_mollK ε).contDiff_convolution_right Lc hf (contDiff_mollK ε)

theorem mollR_eq_zero {ε R : ℝ} (hε : 0 < ε) {f : R3 → ℂ}
    (hf : ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) R → f x = 0) {x : R3} (hx : R + ε < ‖x‖) :
    mollR ε f x = 0 := by
  rw [mollR, convolution_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hf] with t ht
  by_cases htR : t ∈ closedBall (0 : R3) R
  · have h1 : ε ≤ ‖x - t‖ := by
      have := norm_sub_norm_le x t
      rw [mem_closedBall_zero_iff] at htR; linarith
    simp [mollK_eq_zero hε h1]
  · simp [ht htR]

theorem hasCompactSupport_mollR {ε R : ℝ} (hε : 0 < ε) {f : R3 → ℂ}
    (hf : ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) R → f x = 0) : HasCompactSupport (mollR ε f) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : R3) (R + ε)) fun x hx =>
    mollR_eq_zero hε hf (by simpa using hx)

/-- `‖(f ⋆ h)(x)‖ ≤ a ∫ ‖h‖` for `‖f‖ ≤ a`, `h` continuous with compact support. -/
theorem norm_conv_le {f h : R3 → ℂ} {a : ℝ} (ha : ∀ x, ‖f x‖ ≤ a) (hc : Continuous h)
    (hs : HasCompactSupport h) (x : R3) :
    ‖(f ⋆[Lc, volume] h) x‖ ≤ a * ∫ y, ‖h y‖ := by
  have hint : Integrable (fun t => ‖h (x - t)‖) volume :=
    ((hc.integrable_of_hasCompactSupport hs).comp_sub_left x).norm
  rw [convolution_def]
  calc ‖∫ t, Lc (f t) (h (x - t))‖ ≤ ∫ t, a * ‖h (x - t)‖ := by
        refine norm_integral_le_of_norm_le (hint.const_mul a) (Eventually.of_forall fun t => ?_)
        rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right (ha t) (norm_nonneg _)
    _ = a * ∫ y, ‖h y‖ := by
        rw [integral_const_mul, integral_sub_left_eq_self (fun y => ‖h y‖) volume x]

theorem integral_norm_mollK (ε : ℝ) : ∫ y, ‖mollK ε y‖ = 1 := by
  have : (fun y => ‖mollK ε y‖) = (bumpR ε).normed volume := by
    funext y; simp [mollK, Complex.norm_real, abs_of_nonneg ((bumpR ε).nonneg_normed y)]
  rw [this, (bumpR ε).integral_normed]

theorem norm_mollR_le (ε : ℝ) {f : R3 → ℂ} {a : ℝ} (_hf : LocallyIntegrable f volume)
    (ha : ∀ x, ‖f x‖ ≤ a) (x : R3) : ‖mollR ε f x‖ ≤ a := by
  have := norm_conv_le ha (contDiff_mollK ε).continuous (hasCompactSupport_mollK ε) x
  rwa [integral_norm_mollK, mul_one] at this

/-- `∂ⱼ (f ⋆ K) = f ⋆ ∂ⱼ K` for `K` smooth with compact support. -/
theorem pd_conv {f : R3 → ℂ} (hf : LocallyIntegrable f volume) {K : R3 → ℂ}
    (hK : ContDiff ℝ (⊤ : ℕ∞) K) (hKc : HasCompactSupport K) (j : Fin 3) :
    pd j (f ⋆[Lc, volume] K) = f ⋆[Lc, volume] pd j K := by
  funext x
  rw [pd, (hKc.hasFDerivAt_convolution_right Lc hf (hK.of_le (by simp)) x).fderiv,
    convolution_precompR_apply Lc hf (hKc.fderiv ℝ) (hK.continuous_fderiv (by simp)) x]
  rfl

theorem contDiff_pd {φ : R3 → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (j : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (pd j φ) :=
  (hφ.fderiv_right (by simp)).clm_apply contDiff_const

theorem hasCompactSupport_pd' {φ : R3 → ℂ} (hφ : HasCompactSupport φ) (j : Fin 3) :
    HasCompactSupport (pd j φ) :=
  hφ.fderiv_apply (𝕜 := ℝ) _

/-- Scaling of partial derivatives. -/
theorem pd_scale {φ : R3 → ℂ} (hφ : Differentiable ℝ φ) (c : ℂ) (ε : ℝ) (j : Fin 3) :
    pd j (fun y => c * φ (ε⁻¹ • y)) = fun y => (c * ε⁻¹) * pd j φ (ε⁻¹ • y) := by
  funext y
  have h := ((hφ (ε⁻¹ • y)).hasFDerivAt.comp y
    ((hasFDerivAt_id y).const_smul ε⁻¹)).const_mul c
  rw [pd, show (fun y => c * φ (ε⁻¹ • y)) = (fun y => c * (φ ∘ HSMul.hSMul ε⁻¹) y) from rfl,
    h.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.map_smul, smul_eq_mul, pd]
  rw [Complex.real_smul]; ring

theorem integral_norm_scale (c : ℂ) {ε : ℝ} (hε : 0 < ε) (h : R3 → ℂ) :
    ∫ y, ‖c * h (ε⁻¹ • y)‖ = ‖c‖ * ε ^ 3 * ∫ y, ‖h y‖ := by
  have := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure R3) (fun y => ‖c * h y‖) hε.le
  rw [this, finrank_euclideanSpace_fin, smul_eq_mul]
  simp_rw [norm_mul]; rw [integral_const_mul]; ring

theorem bumpR_scale {ε : ℝ} (hε : 0 < ε) (y : R3) : bumpR ε y = bumpR 1 (ε⁻¹ • y) := by
  rw [ContDiffBump.apply, ContDiffBump.apply, bumpR_rIn hε, bumpR_rOut hε,
    bumpR_rIn one_pos, bumpR_rOut one_pos, sub_zero, sub_zero, smul_smul]
  have h1 : ε / (ε / 2) = 1 / (1 / 2) := by field_simp
  have h2 : (ε / 2)⁻¹ = (1 / 2)⁻¹ * ε⁻¹ := by field_simp
  rw [h1, h2]

theorem mollK_eq_scale {ε : ℝ} (hε : 0 < ε) :
    mollK ε = fun y => ((ε ^ 3)⁻¹ : ℂ) * mollK 1 (ε⁻¹ • y) := by
  funext y
  have hint : ∫ x, bumpR ε x = ε ^ 3 * ∫ x, bumpR 1 x := by
    simp_rw [bumpR_scale hε]
    rw [Measure.integral_comp_inv_smul_of_nonneg (volume : Measure R3) (fun x => bumpR 1 x) hε.le,
      finrank_euclideanSpace_fin, smul_eq_mul]
  simp only [mollK, ContDiffBump.normed_def, hint, bumpR_scale hε y]
  push_cast
  have : (∫ x, (bumpR 1) x) ≠ 0 := (bumpR 1).integral_pos.ne'
  field_simp

/-- **Derivative bounds for the mollifier**, one constant for all scales. -/
theorem exists_norm_pd_mollR_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ (f : R3 → ℂ) (a : ℝ), LocallyIntegrable f volume →
      (∀ x, ‖f x‖ ≤ a) → ∀ (x : R3) (j k : Fin 3),
        ‖pd j (mollR ε f) x‖ ≤ C * ε⁻¹ * a ∧ ‖pd j (pd k (mollR ε f)) x‖ ≤ C * ε⁻¹ ^ 2 * a := by
  set K := mollK 1
  have hK := contDiff_mollK 1
  have hKc := hasCompactSupport_mollK 1
  set I1 : Fin 3 → ℝ := fun j => ∫ y, ‖pd j K y‖
  set I2 : Fin 3 → Fin 3 → ℝ := fun j k => ∫ y, ‖pd j (pd k K) y‖
  have hI1 : ∀ j, 0 ≤ I1 j := fun j => integral_nonneg fun _ => norm_nonneg _
  have hI2 : ∀ j k, 0 ≤ I2 j k := fun j k => integral_nonneg fun _ => norm_nonneg _
  refine ⟨∑ j, I1 j + ∑ j, ∑ k, I2 j k, by positivity, fun ε hε f a hf ha x j k => ?_⟩
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha 0)
  have hd1 : Differentiable ℝ K := hK.differentiable (by simp)
  have hd2 : Differentiable ℝ (pd k K) := (contDiff_pd hK k).differentiable (by simp)
  have hKε := mollK_eq_scale hε
  have hpk : pd k (mollK ε) = fun y => (((ε ^ 3)⁻¹ : ℂ) * ε⁻¹) * pd k K (ε⁻¹ • y) := by
    rw [hKε]; exact pd_scale hd1 _ ε k
  have hpj : pd j (mollK ε) = fun y => (((ε ^ 3)⁻¹ : ℂ) * ε⁻¹) * pd j K (ε⁻¹ • y) := by
    rw [hKε]; exact pd_scale hd1 _ ε j
  have hpjk : pd j (pd k (mollK ε)) =
      fun y => ((((ε ^ 3)⁻¹ : ℂ) * ε⁻¹) * ε⁻¹) * pd j (pd k K) (ε⁻¹ • y) := by
    rw [hpk]; exact pd_scale hd2 _ ε j
  have hmK := contDiff_mollK ε
  have hmKc := hasCompactSupport_mollK ε
  have hc1 : ‖(((ε ^ 3)⁻¹ : ℂ) * ε⁻¹)‖ * ε ^ 3 = ε⁻¹ := by
    simp only [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hε]; field_simp
  have hc2 : ‖((((ε ^ 3)⁻¹ : ℂ) * ε⁻¹) * ε⁻¹)‖ * ε ^ 3 = ε⁻¹ ^ 2 := by
    simp only [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hε]; field_simp
  constructor
  · rw [mollR, pd_conv hf hmK hmKc j]
    refine (norm_conv_le ha (contDiff_pd hmK j).continuous (hasCompactSupport_pd' hmKc j)
      x).trans ?_
    rw [hpj, integral_norm_scale _ hε, hc1]
    have : I1 j ≤ ∑ j, I1 j + ∑ j, ∑ k, I2 j k :=
      (Finset.single_le_sum (fun i _ => hI1 i) (Finset.mem_univ j)).trans
        (le_add_of_nonneg_right (by positivity))
    have hε' : 0 ≤ ε⁻¹ := by positivity
    calc a * (ε⁻¹ * I1 j) ≤ a * (ε⁻¹ * (∑ j, I1 j + ∑ j, ∑ k, I2 j k)) := by gcongr
      _ = _ := by ring
  · rw [mollR, pd_conv hf hmK hmKc k,
      pd_conv hf (contDiff_pd hmK k) (hasCompactSupport_pd' hmKc k) j]
    refine (norm_conv_le ha (contDiff_pd (contDiff_pd hmK k) j).continuous
      (hasCompactSupport_pd' (hasCompactSupport_pd' hmKc k) j) x).trans ?_
    rw [hpjk, integral_norm_scale _ hε, hc2]
    have h1 : I2 j k ≤ ∑ k, I2 j k :=
      Finset.single_le_sum (fun i _ => hI2 j i) (Finset.mem_univ k)
    have h2 : ∑ k, I2 j k ≤ ∑ j, ∑ k, I2 j k :=
      Finset.single_le_sum (f := fun j => ∑ k, I2 j k)
        (fun i _ => Finset.sum_nonneg fun k _ => hI2 i k) (Finset.mem_univ j)
    have : I2 j k ≤ ∑ j, I1 j + ∑ j, ∑ k, I2 j k :=
      h1.trans (h2.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => hI1 i)))
    have hε' : 0 ≤ ε⁻¹ ^ 2 := by positivity
    calc a * (ε⁻¹ ^ 2 * I2 j k) ≤ a * (ε⁻¹ ^ 2 * (∑ j, I1 j + ∑ j, ∑ k, I2 j k)) := by gcongr
      _ = _ := by ring

/-! ### `L^p` convergence as `ε → 0⁺` (real-scale copy of the AH97a mollifier lemma) -/

theorem mollR_eq_real (ε : ℝ) (f : R3 → ℂ) (x : R3) :
    mollR ε f x = ((bumpR ε).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x := by
  rw [mollR, convolution_eq_swap, convolution_def]
  congr 1; funext t
  simp [mollK, ContinuousLinearMap.lsmul_apply, Complex.real_smul, mul_comm]

theorem continuous_mollR (ε : ℝ) {f : R3 → ℂ} (hf : LocallyIntegrable f volume) :
    Continuous (mollR ε f) :=
  (hasCompactSupport_mollK ε).continuous_convolution_right Lc hf (contDiff_mollK ε).continuous

theorem lintegral_enorm_bumpR (ε : ℝ) : ∫⁻ t, ‖(bumpR ε).normed volume t‖ₑ = 1 := by
  have h := (bumpR ε).integral_normed (μ := volume)
  have h2 := ofReal_integral_eq_lintegral_ofReal ((bumpR ε).integrable_normed (μ := volume))
    (Eventually.of_forall (bumpR ε).nonneg_normed)
  rw [h] at h2
  simp only [ENNReal.ofReal_one] at h2
  rw [h2]
  congr 1; funext t
  exact (Real.eNorm_of_nonneg ((bumpR ε).nonneg_normed t))

theorem enorm_mollR_le (ε : ℝ) (f : R3 → ℂ) (x : R3) :
    ‖mollR ε f x‖ₑ ≤ ∫⁻ t, ‖(bumpR ε).normed volume t‖ₑ * ‖f (x - t)‖ₑ := by
  rw [mollR_eq_real, convolution_def]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t => ?_)
  rw [ContinuousLinearMap.lsmul_apply, eNorm_smul]

theorem eLpNorm_mollR_le (ε : ℝ) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {f : R3 → ℂ}
    (hf : MemLp f p volume) :
    eLpNorm (mollR ε f) p volume ≤ eLpNorm f p volume := by
  have h := eLpNorm_lconv_le hp1 hp (k := fun t => ‖(bumpR ε).normed volume t‖ₑ)
    ((bumpR ε).continuous_normed.measurable.eNorm) hf.aestronglyMeasurable
  rw [lintegral_enorm_bumpR, one_mul] at h
  have hm : AEStronglyMeasurable (mollR ε f) volume :=
    (continuous_mollR ε (hf.locallyIntegrable hp1)).aestronglyMeasurable
  refine le_trans (eLpNorm_mono_eNorm hm fun x => ?_) h
  rw [eNorm_eq_self]
  exact enorm_mollR_le ε f x

theorem mollR_sub {f c : R3 → ℂ} (hf : LocallyIntegrable f volume)
    (hc : LocallyIntegrable c volume) (ε : ℝ) :
    mollR ε f - mollR ε c = mollR ε (f - c) := by
  funext x
  have h1 := (hasCompactSupport_mollK ε).convolutionExists_right Lc (hf.sub hc)
    (contDiff_mollK ε).continuous x
  have h2 := (hasCompactSupport_mollK ε).convolutionExists_right Lc hc
    (contDiff_mollK ε).continuous x
  have := h1.add_distrib h2
  simp only [sub_add_cancel] at this
  simp only [Pi.sub_apply, mollR, this, add_sub_cancel_right]

theorem tendsto_rOut_bumpR : Tendsto (fun ε => (bumpR ε).rOut) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h : (fun ε : ℝ => ε) =ᶠ[𝓝[>] (0 : ℝ)] fun ε => (bumpR ε).rOut := by
    filter_upwards [self_mem_nhdsWithin] with ε hε using (bumpR_rOut hε).symm
  exact (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' h

theorem tendsto_eLpNorm_mollR_sub_of_continuous {c : R3 → ℂ} (hc : Continuous c)
    (hcs : HasCompactSupport c) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) :
    Tendsto (fun ε => eLpNorm (mollR ε c - c) p volume) (𝓝[>] 0) (𝓝 0) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp1).ne'
  set r := p.toReal with hr
  have hr0 : 0 < r := ENNReal.toReal_pos hp0 hp
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hcs
  set K := tsupport c + closedBall (0 : R3) 1
  have hK : IsCompact K := hcs.isCompact.add (isCompact_closedBall (0 : R3) 1)
  have hloc : LocallyIntegrable c volume := hc.locallyIntegrable
  have hmeas : ∀ ε, AEStronglyMeasurable (mollR ε c - c) volume := fun ε =>
    ((continuous_mollR ε hloc).sub hc).aestronglyMeasurable
  simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hmeas _)]
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds one_pos)] with ε h1 h2
    exact ⟨h1, h2⟩
  have hbd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x, ‖(mollR ε c - c) x‖ₑ ^ r ≤
      K.indicator (fun _ => ENNReal.ofReal (2 * C) ^ r) x := by
    filter_upwards [hsmall] with ε ⟨hε0, hε1⟩
    intro x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      gcongr
      rw [Pi.sub_apply, ← ofReal_norm, ← dist_eq_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mollR_eq_real]
      refine ContDiffBump.dist_normed_convolution_le hc.aestronglyMeasurable fun y _ => ?_
      exact (dist_le_norm_add_norm _ _).trans (by linarith [hC y, hC x])
    · have hc0 : c x = 0 := by
        by_contra h
        exact hx ⟨x, subset_tsupport c h, 0, Metric.mem_closedBall_self zero_le_one, add_zero x⟩
      have hm0 : mollR ε c x = 0 := by
        rw [mollR, convolution_def]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
        by_cases ht : t ∈ tsupport c
        · have h1 : ε ≤ ‖x - t‖ := by
            by_contra hlt
            replace hlt := lt_of_not_ge hlt
            refine hx ⟨t, ht, x - t, ?_, add_sub_cancel t x⟩
            rw [mem_closedBall_zero_iff]; linarith
          simp [mollK_eq_zero hε0 h1]
        · simp [image_eq_zero_of_notMem_tsupport ht]
      rw [indicator_of_notMem hx, Pi.sub_apply, hm0, hc0]
      simp [hr0]
  have hlim : Tendsto (fun ε => ∫⁻ x, ‖(mollR ε c - c) x‖ₑ ^ r) (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_lintegral_filter_of_dominated_convergence (μ := volume)
      (F := fun ε x => ‖(mollR ε c - c) x‖ₑ ^ r) (f := fun _ => 0)
      (K.indicator (fun _ => ENNReal.ofReal (2 * C) ^ r))
      (Eventually.of_forall fun ε =>
        (((continuous_mollR ε hloc).sub hc).measurable.eNorm.pow_const r))
      (hbd.mono fun ε h => Eventually.of_forall h) ?_ ?_
    · simpa using this
    · rw [lintegral_indicator_const hK.measurableSet]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hr0.le ENNReal.ofReal_ne_top)
        hK.measure_lt_top.ne
    · refine Eventually.of_forall fun x => ?_
      have h0 : Tendsto (fun ε => mollR ε c x) (𝓝[>] 0) (𝓝 (c x)) := by
        have := ContDiffBump.convolution_tendsto_right_of_continuous (G := R3) (E' := ℂ)
          (μ := volume) tendsto_rOut_bumpR hc x
        simpa only [← mollR_eq_real] using this
      have h1 : Tendsto (fun ε => (mollR ε c - c) x) (𝓝[>] 0) (𝓝 0) := by
        have := h0.sub_const (c x)
        simpa using this
      have h2 := (ENNReal.continuous_rpow_const (y := r)).tendsto 0
      rw [ENNReal.zero_rpow_of_pos hr0] at h2
      exact h2.comp (by simpa using h1.eNorm)
  have h3 := (ENNReal.continuous_rpow_const (y := 1 / r)).tendsto 0
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at h3
  exact h3.comp hlim

/-- **Real-scale mollifiers converge in `L^p`**, `1 ≤ p < ∞`. -/
theorem tendsto_eLpNorm_mollR_sub {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {f : R3 → ℂ}
    (hf : MemLp f p volume) :
    Tendsto (fun ε => eLpNorm (mollR ε f - f) p volume) (𝓝[>] 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨η, hη0, hηpos, hηε⟩ := ENNReal.lt_iff_exists_real_btwn.1
    (ENNReal.div_pos hε.ne' (by simp) : (0 : ℝ≥0∞) < ε / 3)
  have hη : 0 < η := ENNReal.ofReal_pos.1 hηpos
  obtain ⟨c, hcs, hcd, hfc⟩ := hf.exist_eLpNorm_sub_le hp hp1 hη
  have hcc : Continuous c := hcd.continuous
  have hcm : MemLp c p volume := hcc.memLp_of_hasCompactSupport hcs
  have hloc := hf.locallyIntegrable hp1
  have hcloc := hcm.locallyIntegrable hp1
  filter_upwards [(ENNReal.tendsto_nhds_zero.1
    (tendsto_eLpNorm_mollR_sub_of_continuous hcc hcs hp1 hp)) _ hηpos] with n hn
  have hsplit : mollR n f - f = mollR n (f - c) + (mollR n c - c) + (c - f) := by
    rw [← mollR_sub hloc hcloc]; abel
  have hfcm : MemLp (f - c) p volume := hf.sub hcm
  rw [hsplit]
  calc eLpNorm (mollR n (f - c) + (mollR n c - c) + (c - f)) p volume
      ≤ eLpNorm (mollR n (f - c)) p volume + eLpNorm (mollR n c - c) p volume +
          eLpNorm (c - f) p volume := by
        refine (eLpNorm_add_le hp1).trans ?_
        gcongr
        exact eLpNorm_add_le hp1
    _ ≤ ENNReal.ofReal η + ENNReal.ofReal η + ENNReal.ofReal η := by
        gcongr
        · exact (eLpNorm_mollR_le n hp1 hp hfcm).trans hfc
        · rw [eLpNorm_sub_comm]; exact hfc
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by gcongr
    _ = ε := ENNReal.add_thirds ε

/-- Bounded compactly supported potentials are in `L²`. -/
theorem memLp_two_of_isBddMagPot {R : ℝ} {f : R3 → ℂ} (hf : IsBddMagPot R f) :
    MemLp f 2 volume := by
  have h1 : f =ᵐ[volume] (closedBall (0 : R3) R).indicator f := by
    filter_upwards [hf.2] with x hx
    by_cases h : x ∈ closedBall (0 : R3) R
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hx h]
  have h2 : MemLp ((closedBall (0 : R3) R).indicator f) 2 volume := by
    have : IsFiniteMeasure (volume.restrict (closedBall (0 : R3) R)) :=
      isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
    have := (hf.1.restrict (closedBall (0 : R3) R)).mono_exponent (p := 2) le_top
    exact (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).2 this
  exact (memLp_congr_ae h1).2 h2

/-! ## 2. Cauchy-transform phase -/

/-- `Re ζ₀`, `Im ζ₀` orthonormal in `ℝ³`. -/
def IsUnitCR (ζ0 : Fin 3 → ℂ) : Prop :=
  ∑ j, (ζ0 j).re ^ 2 = 1 ∧ ∑ j, (ζ0 j).im ^ 2 = 1 ∧ ∑ j, (ζ0 j).re * (ζ0 j).im = 0

/-- `Re ζ₀ ∈ ℝ³`. -/
def reVec (ζ0 : Fin 3 → ℂ) : R3 := WithLp.toLp 2 fun j => (ζ0 j).re

/-- `Im ζ₀ ∈ ℝ³`. -/
def imVec (ζ0 : Fin 3 → ℂ) : R3 := WithLp.toLp 2 fun j => (ζ0 j).im

/-- `w ↦ (Re w) Re ζ₀ + (Im w) Im ζ₀` as a real-linear map. -/
def planeL (ζ0 : Fin 3 → ℂ) : ℂ →L[ℝ] R3 :=
  Complex.reCLM.smulRight (reVec ζ0) + Complex.imCLM.smulRight (imVec ζ0)

/-- `w ↦ (Re w) Re ζ₀ + (Im w) Im ζ₀`, the plane of `ζ₀` parametrised by `ℂ`. -/
def planeMap (ζ0 : Fin 3 → ℂ) (w : ℂ) : R3 := planeL ζ0 w

/-- `Φ(x) = (2π)⁻¹ ∫_ℂ g(x - planeMap ζ₀ w) / w dw`; solves `ζ₀·∇Φ = g`. -/
def cauchyPhase (ζ0 : Fin 3 → ℂ) (g : R3 → ℂ) (x : R3) : ℂ :=
  (2 * Real.pi)⁻¹ * ∫ w : ℂ, g (x - planeMap ζ0 w) / w

theorem planeMap_apply (ζ0 : Fin 3 → ℂ) (w : ℂ) :
    planeMap ζ0 w = w.re • reVec ζ0 + w.im • imVec ζ0 := by
  simp [planeMap, planeL]

theorem cauchyPhase_eq (ζ0 : Fin 3 → ℂ) (g : R3 → ℂ) :
    cauchyPhase ζ0 g = fun x => (2 * Real.pi)⁻¹ * ∫ w : ℂ, w⁻¹ * g (x - planeMap ζ0 w) := by
  funext x; simp only [cauchyPhase, div_eq_inv_mul]

/-- The projection `y ↦ ⟪y, Re ζ₀⟫ + i ⟪y, Im ζ₀⟫`. -/
def projC (ζ0 : Fin 3 → ℂ) (y : R3) : ℂ := ⟨inner ℝ y (reVec ζ0), inner ℝ y (imVec ζ0)⟩

section Unit

variable {ζ0 : Fin 3 → ℂ}

theorem inner_reVec_reVec (hζ : IsUnitCR ζ0) : inner ℝ (reVec ζ0) (reVec ζ0) = 1 := by
  rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simpa [reVec] using hζ.1

theorem inner_imVec_imVec (hζ : IsUnitCR ζ0) : inner ℝ (imVec ζ0) (imVec ζ0) = 1 := by
  rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simpa [imVec] using hζ.2.1

theorem inner_imVec_reVec (hζ : IsUnitCR ζ0) : inner ℝ (imVec ζ0) (reVec ζ0) = 0 := by
  simpa [reVec, imVec, PiLp.inner_apply] using hζ.2.2

theorem inner_reVec_imVec (hζ : IsUnitCR ζ0) : inner ℝ (reVec ζ0) (imVec ζ0) = 0 := by
  rw [real_inner_comm]; exact inner_imVec_reVec hζ

theorem norm_reVec (hζ : IsUnitCR ζ0) : ‖reVec ζ0‖ = 1 := by
  have := inner_reVec_reVec hζ
  rw [real_inner_self_eq_norm_sq] at this
  nlinarith [norm_nonneg (reVec ζ0)]

theorem norm_imVec (hζ : IsUnitCR ζ0) : ‖imVec ζ0‖ = 1 := by
  have := inner_imVec_imVec hζ
  rw [real_inner_self_eq_norm_sq] at this
  nlinarith [norm_nonneg (imVec ζ0)]

theorem projC_planeMap (hζ : IsUnitCR ζ0) (w : ℂ) : projC ζ0 (planeMap ζ0 w) = w := by
  apply Complex.ext <;>
  simp [projC, planeMap_apply, inner_add_left, inner_smul_left, inner_imVec_reVec hζ,
    inner_reVec_imVec hζ, norm_reVec hζ, norm_imVec hζ]

theorem projC_sub (y z : R3) : projC ζ0 (y - z) = projC ζ0 y - projC ζ0 z := by
  apply Complex.ext <;> simp [projC, inner_sub_left]

theorem norm_projC_le (hζ : IsUnitCR ζ0) (y : R3) : ‖projC ζ0 y‖ ≤ 2 * ‖y‖ := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := abs_real_inner_le_norm y (reVec ζ0)
  have h2 := abs_real_inner_le_norm y (imVec ζ0)
  rw [norm_reVec hζ] at h1; rw [norm_imVec hζ] at h2
  simp only [projC]; linarith

/-- Points of the plane near `x` lie in a disc around `projC x`, and in a disc around `0`. -/
theorem norm_le_of_near (hζ : IsUnitCR ζ0) {x : R3} {w : ℂ} {ρ : ℝ}
    (h : ‖x - planeMap ζ0 w‖ ≤ ρ) :
    ‖w - projC ζ0 x‖ ≤ 2 * ρ ∧ ‖w‖ ≤ 2 * ‖x‖ + 2 * ρ := by
  have hw : w = projC ζ0 x - projC ζ0 (x - planeMap ζ0 w) := by
    rw [projC_sub, projC_planeMap hζ]; ring
  have h1 := norm_projC_le hζ (x - planeMap ζ0 w)
  have h2 := norm_projC_le hζ x
  constructor
  · rw [hw, sub_sub_cancel_left, norm_neg]; linarith
  · rw [hw]; exact (norm_sub_le _ _).trans (by linarith)

end Unit

/-- `‖w‖⁻¹` is integrable on discs in `ℂ`. -/
theorem integrableOn_inv_norm (r : ℝ) :
    IntegrableOn (fun w : ℂ => ‖w‖⁻¹) (closedBall 0 r) volume := by
  have h := integrableOn_ball_of_norm_le_rpow (μ := (volume : Measure ℂ)) (F := ℝ)
    (f := fun w : ℂ => ‖w‖⁻¹) (C := 1) (α := 1) (r := r + 1)
    (by rw [Complex.finrank_real_complex]; norm_num)
    (by rw [Complex.finrank_real_complex]; norm_num)
    (Eventually.of_forall fun w => by simp [Real.rpow_neg_one])
    (continuous_norm.measurable.inv.aestronglyMeasurable)
  exact h.mono_set (closedBall_subset_ball (by linarith))

theorem aestronglyMeasurable_kernel (ζ0 : Fin 3 → ℂ) {k : R3 → ℂ} (hk : Continuous k) (x : R3) :
    AEStronglyMeasurable (fun w : ℂ => w⁻¹ * k (x - planeMap ζ0 w)) volume :=
  (measurable_inv.mul (hk.comp (continuous_const.sub (planeL ζ0).continuous)).measurable
    ).aestronglyMeasurable

theorem norm_kernel_le {ζ0 : Fin 3 → ℂ} (hζ : IsUnitCR ζ0) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {k : R3 → E} {ρ M : ℝ}
    (hkρ : ∀ z, ρ < ‖z‖ → k z = 0) (hM : ∀ z, ‖k z‖ ≤ M) {x : R3} {r : ℝ}
    (hr : 2 * ‖x‖ + 2 * ρ ≤ r) (w : ℂ) :
    ‖w⁻¹ • k (x - planeMap ζ0 w)‖ ≤ M * (closedBall (0 : ℂ) r).indicator (fun w => ‖w‖⁻¹) w := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  by_cases h : ‖x - planeMap ζ0 w‖ ≤ ρ
  · have hw : w ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall_zero_iff]; exact (norm_le_of_near hζ h).2.trans hr
    rw [indicator_of_mem hw, norm_smul, norm_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _) (inv_nonneg.2 (norm_nonneg _))
  · rw [hkρ _ (lt_of_not_ge h), smul_zero, norm_zero]
    exact mul_nonneg hM0 (indicator_nonneg (fun _ _ => inv_nonneg.2 (norm_nonneg _)) _)

theorem integrable_bound (M r : ℝ) :
    Integrable (fun w : ℂ => M * (closedBall (0 : ℂ) r).indicator (fun w => ‖w‖⁻¹) w) volume :=
  ((integrableOn_inv_norm r).integrable_indicator measurableSet_closedBall).const_mul M

theorem integrable_kernel {ζ0 : Fin 3 → ℂ} (hζ : IsUnitCR ζ0) {k : R3 → ℂ} {ρ M : ℝ}
    (hk : Continuous k) (hkρ : ∀ z, ρ < ‖z‖ → k z = 0) (hM : ∀ z, ‖k z‖ ≤ M) (x : R3) :
    Integrable (fun w : ℂ => w⁻¹ * k (x - planeMap ζ0 w)) volume :=
  (integrable_bound M (2 * ‖x‖ + 2 * ρ)).mono' (aestronglyMeasurable_kernel ζ0 hk x)
    (Eventually.of_forall fun w => by
      simpa [smul_eq_mul] using norm_kernel_le hζ hkρ hM le_rfl w)

/-- **Sup bound**, depending only on the support radius. -/
theorem exists_norm_cauchyPhase_le (ρ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ0 : Fin 3 → ℂ, IsUnitCR ζ0 → ∀ (g : R3 → ℂ) (M : ℝ), Continuous g →
      (∀ x, ρ < ‖x‖ → g x = 0) → (∀ x, ‖g x‖ ≤ M) → ∀ x, ‖cauchyPhase ζ0 g x‖ ≤ C * M := by
  set r := 2 * max ρ 0 + 1 with hr
  have hr0 : 0 < r := by positivity
  set I0 := ∫ w : ℂ, (closedBall (0 : ℂ) r).indicator (fun w => ‖w‖⁻¹) w
  set V := (volume : Measure ℂ).real (closedBall (0 : ℂ) r)
  have hI0 : 0 ≤ I0 := integral_nonneg fun w =>
    indicator_nonneg (fun _ _ => inv_nonneg.2 (norm_nonneg _)) _
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨(2 * Real.pi)⁻¹ * (I0 + r⁻¹ * V), by positivity, fun ζ0 hζ g M hg hgρ hM x => ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set c := projC ζ0 x
  set b : ℂ → ℝ := fun w => M * ((closedBall (0 : ℂ) r).indicator (fun w => ‖w‖⁻¹) w +
    r⁻¹ * (closedBall c r).indicator 1 w)
  have hb : Integrable b volume := by
    refine ((integrableOn_inv_norm r).integrable_indicator measurableSet_closedBall).add ?_
      |>.const_mul M
    exact ((integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)).const_mul _
  have hpt : ∀ w, ‖w⁻¹ * g (x - planeMap ζ0 w)‖ ≤ b w := by
    intro w
    have hn1 : 0 ≤ (closedBall (0 : ℂ) r).indicator (fun w => ‖w‖⁻¹) w :=
      indicator_nonneg (fun _ _ => inv_nonneg.2 (norm_nonneg _)) _
    have hn2 : 0 ≤ r⁻¹ * (closedBall c r).indicator 1 w :=
      mul_nonneg (inv_nonneg.2 hr0.le) (indicator_nonneg (fun _ _ => zero_le_one) _)
    by_cases h : ‖x - planeMap ζ0 w‖ ≤ ρ
    · have h2 := (norm_le_of_near hζ h).1
      have hwc : w ∈ closedBall c r := by
        rw [mem_closedBall, dist_eq_norm]
        have : 2 * ρ ≤ r := by rw [hr]; have := le_max_left ρ 0; linarith
        linarith
      rw [norm_mul, norm_inv]
      by_cases hw : ‖w‖ ≤ r
      · have hw' : w ∈ closedBall (0 : ℂ) r := mem_closedBall_zero_iff.2 hw
        calc ‖w‖⁻¹ * ‖g _‖ ≤ ‖w‖⁻¹ * M :=
              mul_le_mul_of_nonneg_left (hM _) (inv_nonneg.2 (norm_nonneg _))
          _ ≤ b w := by
              simp only [b, indicator_of_mem hw']
              nlinarith
      · have hlt : r < ‖w‖ := lt_of_not_ge hw
        calc ‖w‖⁻¹ * ‖g _‖ ≤ r⁻¹ * M := by
              refine mul_le_mul (inv_anti₀ hr0 hlt.le) (hM _) (norm_nonneg _)
                (inv_nonneg.2 hr0.le)
          _ ≤ b w := by
              simp only [b, indicator_of_mem hwc, Pi.one_apply, mul_one]
              nlinarith
    · rw [hgρ _ (lt_of_not_ge h), mul_zero, norm_zero]
      exact mul_nonneg hM0 (add_nonneg hn1 hn2)
  have hbint : ∫ w, b w = M * (I0 + r⁻¹ * V) := by
    have h1 : Integrable (fun w : ℂ => (closedBall (0 : ℂ) r).indicator (fun w => ‖w‖⁻¹) w)
        volume := (integrableOn_inv_norm r).integrable_indicator measurableSet_closedBall
    have h2 : Integrable (fun w : ℂ => r⁻¹ * (closedBall c r).indicator 1 w) volume :=
      ((integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const measure_closedBall_lt_top.ne)).const_mul _
    simp only [b]
    rw [integral_const_mul, integral_add h1 h2, integral_const_mul,
      integral_indicator_one measurableSet_closedBall]
    congr 3
    simp only [V, Measure.real, Measure.addHaar_closedBall_center]
  rw [cauchyPhase_eq]
  simp only
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)]
  calc (2 * Real.pi)⁻¹ * ‖∫ w : ℂ, w⁻¹ * g (x - planeMap ζ0 w)‖
      ≤ (2 * Real.pi)⁻¹ * ∫ w, b w := by
        gcongr; exact norm_integral_le_of_norm_le hb (Eventually.of_forall hpt)
    _ = _ := by rw [hbint]; ring

/-! ### Differentiation under the integral -/

/-- A compactly supported function vanishes, with its derivative, off some ball. -/
theorem exists_radius {g : R3 → ℂ} (hgc : HasCompactSupport g) :
    ∃ ρ : ℝ, (∀ z, ρ < ‖z‖ → g z = 0) ∧ ∀ z, ρ < ‖z‖ → fderiv ℝ g z = 0 := by
  obtain ⟨ρ, hρ⟩ := hgc.isCompact.isBounded.subset_closedBall 0
  have hz : ∀ z : R3, ρ < ‖z‖ → z ∉ tsupport g := fun z hz h => by
    have := hρ h; rw [mem_closedBall_zero_iff] at this; linarith
  exact ⟨ρ, fun z h => image_eq_zero_of_notMem_tsupport (hz z h),
    fun z h => Function.notMem_support.1 fun h' => hz z h (support_fderiv_subset ℝ h')⟩

theorem hasFDerivAt_cauchyInt {ζ0 : Fin 3 → ℂ} (hζ : IsUnitCR ζ0) {g : R3 → ℂ}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (x0 : R3) :
    HasFDerivAt (fun x => ∫ w : ℂ, w⁻¹ * g (x - planeMap ζ0 w))
      (∫ w : ℂ, w⁻¹ • fderiv ℝ g (x0 - planeMap ζ0 w)) x0 ∧
    Integrable (fun w : ℂ => w⁻¹ • fderiv ℝ g (x0 - planeMap ζ0 w)) volume := by
  obtain ⟨ρ, hρ0, hρ1⟩ := exists_radius hgc
  have hcf : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  obtain ⟨M0, hM0⟩ := hg.continuous.bounded_above_of_compact_support hgc
  obtain ⟨M1, hM1⟩ := hcf.bounded_above_of_compact_support (hgc.fderiv ℝ)
  set r := 2 * (‖x0‖ + 1) + 2 * ρ
  have hbound : ∀ w : ℂ, ∀ x ∈ ball x0 1,
      ‖w⁻¹ • fderiv ℝ g (x - planeMap ζ0 w)‖ ≤
        M1 * (closedBall (0 : ℂ) r).indicator (fun w => ‖w‖⁻¹) w := by
    intro w x hx
    have hx' : ‖x‖ ≤ ‖x0‖ + 1 := by
      have := norm_le_norm_add_norm_sub' x x0
      rw [mem_ball, dist_eq_norm] at hx; linarith
    exact norm_kernel_le hζ hρ1 hM1 (by linarith) w
  have hmeas' : AEStronglyMeasurable (fun w : ℂ => w⁻¹ • fderiv ℝ g (x0 - planeMap ζ0 w)) volume :=
    measurable_inv.aestronglyMeasurable.smul
      (hcf.comp (continuous_const.sub (planeL ζ0).continuous)).aestronglyMeasurable
  have hint' : Integrable (fun w : ℂ => w⁻¹ • fderiv ℝ g (x0 - planeMap ζ0 w)) volume :=
    (integrable_bound M1 r).mono' hmeas'
      (Eventually.of_forall fun w => hbound w x0 (mem_ball_self one_pos))
  refine ⟨?_, hint'⟩
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x0 one_pos)
    (Eventually.of_forall fun x => aestronglyMeasurable_kernel ζ0 hg.continuous x)
    (integrable_kernel hζ hg.continuous hρ0 hM0 x0) hmeas'
    (Eventually.of_forall hbound) (integrable_bound M1 r) (Eventually.of_forall fun w x _ => ?_)
  have h1 : HasFDerivAt (fun x => x - planeMap ζ0 w) (ContinuousLinearMap.id ℝ R3) x :=
    (hasFDerivAt_id x).sub_const _
  have h2 := ((hg.differentiable (by simp) (x - planeMap ζ0 w)).hasFDerivAt.comp x h1).const_mul
    w⁻¹
  simpa using h2

theorem fderiv_cauchyPhase_apply {ζ0 : Fin 3 → ℂ} (hζ : IsUnitCR ζ0) {g : R3 → ℂ}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (x y : R3) :
    HasFDerivAt (cauchyPhase ζ0 g) (fderiv ℝ (cauchyPhase ζ0 g) x) x ∧
    fderiv ℝ (cauchyPhase ζ0 g) x y = cauchyPhase ζ0 (fun z => fderiv ℝ g z y) x := by
  obtain ⟨h, hint⟩ := hasFDerivAt_cauchyInt hζ hg hgc x
  have h' := h.const_mul ((2 * Real.pi)⁻¹ : ℂ)
  have hΦ : HasFDerivAt (cauchyPhase ζ0 g)
      (((2 * Real.pi)⁻¹ : ℂ) • ∫ w : ℂ, w⁻¹ • fderiv ℝ g (x - planeMap ζ0 w)) x := by
    rw [cauchyPhase_eq]; push_cast; exact h'
  refine ⟨hΦ.differentiableAt.hasFDerivAt, ?_⟩
  rw [hΦ.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [ContinuousLinearMap.integral_apply hint, cauchyPhase_eq]
  push_cast
  simp

theorem contDiff_dir {g : R3 → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (y : R3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ g z y) :=
  (hg.fderiv_right (by simp)).clm_apply contDiff_const

theorem contDiff_cauchyPhase {ζ0 : Fin 3 → ℂ} (hζ : IsUnitCR ζ0) {g : R3 → ℂ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g) :
    ContDiff ℝ (⊤ : ℕ∞) (cauchyPhase ζ0 g) := by
  have key : ∀ n : ℕ, ∀ g : R3 → ℂ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      ContDiff ℝ n (cauchyPhase ζ0 g) := by
    intro n
    induction n with
    | zero =>
      intro g hg hgc
      refine contDiff_zero.2 (continuous_iff_continuousAt.2 fun x => ?_)
      exact (fderiv_cauchyPhase_apply hζ (hg.of_le (by simp)) hgc x 0).1.continuousAt
    | succ n ih =>
      intro g hg hgc
      have : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
      rw [this, contDiff_succ_iff_fderiv_apply]
      refine ⟨fun x =>
        (fderiv_cauchyPhase_apply hζ (hg.of_le (by simp)) hgc x 0).1.differentiableAt,
        fun h => absurd h (by simp), fun y => ?_⟩
      have heq : (fun x => fderiv ℝ (cauchyPhase ζ0 g) x y) =
          cauchyPhase ζ0 (fun z => fderiv ℝ g z y) := by
        funext x; exact (fderiv_cauchyPhase_apply hζ (hg.of_le (by simp)) hgc x y).2
      rw [heq]
      exact ih _ (contDiff_dir hg y) (hgc.fderiv_apply (𝕜 := ℝ) y)
  exact contDiff_infty.2 fun n => key n g hg hgc

theorem pd_cauchyPhase {ζ0 : Fin 3 → ℂ} (hζ : IsUnitCR ζ0) {g : R3 → ℂ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g) (j : Fin 3) :
    pd j (cauchyPhase ζ0 g) = cauchyPhase ζ0 (pd j g) := by
  funext x
  exact (fderiv_cauchyPhase_apply hζ (hg.of_le (by simp)) hgc x _).2

/-! ### The Cauchy–Pompeiu formula in polar coordinates -/

/-- The unit vector `e^{iθ}`. -/
def uθ (θ : ℝ) : ℂ := Real.cos θ + Real.sin θ * Complex.I

theorem continuous_uθ : Continuous uθ := by unfold uθ; fun_prop

theorem fderiv_apply_real_comb {h : ℂ → ℂ} (w : ℂ) (a b : ℝ) :
    fderiv ℝ h w ((a : ℂ) + b * Complex.I) =
      a * fderiv ℝ h w 1 + b * fderiv ℝ h w Complex.I := by
  have : ((a : ℂ) + b * Complex.I) = a • (1 : ℂ) + b • Complex.I := by
    simp [Complex.real_smul]
  rw [this, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

theorem polarCoord_symm_eq (p : ℝ × ℝ) : Complex.polarCoord.symm p = p.1 * uθ p.2 := by
  simp [uθ]

theorem hasDerivAt_radial {h : ℂ → ℂ} (hh : Differentiable ℝ h) (θ r : ℝ) :
    HasDerivAt (fun r : ℝ => h (r * uθ θ))
      (Real.cos θ * fderiv ℝ h (r * uθ θ) 1 + Real.sin θ * fderiv ℝ h (r * uθ θ) Complex.I) r := by
  have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) * uθ θ) (uθ θ) r := by
    simpa using ((hasDerivAt_id r).ofReal_comp).mul_const (uθ θ)
  have := (hh (r * uθ θ)).hasFDerivAt.comp_hasDerivAt r h1
  exact this.congr_deriv (by rw [uθ, fderiv_apply_real_comb])

theorem hasDerivAt_angular {h : ℂ → ℂ} (hh : Differentiable ℝ h) (r θ : ℝ) :
    HasDerivAt (fun θ : ℝ => h (r * uθ θ))
      (r * (-Real.sin θ * fderiv ℝ h (r * uθ θ) 1 + Real.cos θ * fderiv ℝ h (r * uθ θ) Complex.I))
      θ := by
  have hc : HasDerivAt (fun θ : ℝ => (Real.cos θ : ℂ)) (-Real.sin θ : ℝ) θ :=
    (Real.hasDerivAt_cos θ).ofReal_comp
  have hs : HasDerivAt (fun θ : ℝ => (Real.sin θ : ℂ)) (Real.cos θ : ℝ) θ :=
    (Real.hasDerivAt_sin θ).ofReal_comp
  have h1 : HasDerivAt (fun θ : ℝ => (r : ℂ) * uθ θ)
      ((r : ℂ) * (((-Real.sin θ : ℝ) : ℂ) + (Real.cos θ : ℝ) * Complex.I)) θ := by
    unfold uθ; exact (hc.add (hs.mul_const Complex.I)).const_mul (r : ℂ)
  have := (hh (r * uθ θ)).hasFDerivAt.comp_hasDerivAt θ h1
  refine this.congr_deriv ?_
  rw [show (r : ℂ) * (((-Real.sin θ : ℝ) : ℂ) + (Real.cos θ : ℝ) * Complex.I) =
      ((r * -Real.sin θ : ℝ) : ℂ) + ((r * Real.cos θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    fderiv_apply_real_comb]
  push_cast; ring

/-- **Cauchy–Pompeiu**: `∫_ℂ (∂₁h + i ∂₂h)/w = -2π h(0)` for `h ∈ C¹_c(ℂ)`. -/
theorem integral_dbar_div {h : ℂ → ℂ} (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) :
    ∫ w : ℂ, w⁻¹ * (fderiv ℝ h w 1 + Complex.I * fderiv ℝ h w Complex.I) =
      -(2 * Real.pi) * h 0 := by
  have hd : Differentiable ℝ h := hh.differentiable (by simp)
  have hcf : Continuous (fderiv ℝ h) := hh.continuous_fderiv (by simp)
  obtain ⟨R0, hR0⟩ := hc.isCompact.isBounded.subset_closedBall 0
  set R1 := max R0 0 + 1
  have hR1 : 0 < R1 := by positivity
  have hout : ∀ w : ℂ, R1 ≤ ‖w‖ → h w = 0 ∧ fderiv ℝ h w = 0 := by
    intro w hw
    have hz : w ∉ tsupport h := fun hm => by
      have := hR0 hm; rw [mem_closedBall_zero_iff] at this
      have := le_max_left R0 0; linarith
    exact ⟨image_eq_zero_of_notMem_tsupport hz,
      Function.notMem_support.1 fun h' => hz (support_fderiv_subset ℝ h')⟩
  have hnu : ∀ θ, ‖uθ θ‖ = 1 := fun θ => by
    rw [uθ, Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.norm_cos_add_sin_mul_I θ
  have hnorm : ∀ r θ : ℝ, 0 ≤ r → ‖(r : ℂ) * uθ θ‖ = r := fun r θ hr => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, hnu, mul_one]
  set d1 : ℂ → ℂ := fun w => fderiv ℝ h w 1 with hd1def
  set d2 : ℂ → ℂ := fun w => fderiv ℝ h w Complex.I with hd2def
  have hd1 : Continuous d1 := hcf.clm_apply continuous_const
  have hd2 : Continuous d2 := hcf.clm_apply continuous_const
  have hP : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) * uθ p.2 :=
    (Complex.continuous_ofReal.comp continuous_fst).mul (continuous_uθ.comp continuous_snd)
  have hcos : Continuous fun p : ℝ × ℝ => (Real.cos p.2 : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)
  have hsin : Continuous fun p : ℝ × ℝ => (Real.sin p.2 : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)
  set A : ℝ × ℝ → ℂ := fun p =>
    Real.cos p.2 * d1 (p.1 * uθ p.2) + Real.sin p.2 * d2 (p.1 * uθ p.2) with hAdef
  set B : ℝ × ℝ → ℂ := fun p =>
    -Real.sin p.2 * d1 (p.1 * uθ p.2) + Real.cos p.2 * d2 (p.1 * uθ p.2) with hBdef
  have hA : Continuous A := (hcos.mul (hd1.comp hP)).add (hsin.mul (hd2.comp hP))
  have hB : Continuous B := (hsin.neg.mul (hd1.comp hP)).add (hcos.mul (hd2.comp hP))
  have hAB0 : ∀ p : ℝ × ℝ, R1 ≤ p.1 → A p = 0 ∧ B p = 0 := by
    intro p hp
    have h0 := (hout _ (by rw [hnorm p.1 p.2 (by linarith)]; exact hp)).2
    simp [A, B, d1, d2, h0]
  have hT : MeasurableSet polarCoord.target := by
    rw [polarCoord_target]; exact measurableSet_Ioi.prod measurableSet_Ioo
  have hS : IsCompact (Icc 0 R1 ×ˢ Icc (-Real.pi) Real.pi) := isCompact_Icc.prod isCompact_Icc
  have hdiff : ∀ p ∈ polarCoord.target \ (Icc 0 R1 ×ˢ Icc (-Real.pi) Real.pi), R1 ≤ p.1 := by
    intro p hp
    rw [polarCoord_target] at hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    by_contra hlt
    exact h3 ⟨⟨le_of_lt h1, (lt_of_not_ge hlt).le⟩, ⟨h2.1.le, h2.2.le⟩⟩
  have hAint : IntegrableOn A polarCoord.target :=
    (hA.continuousOn.integrableOn_compact hS).of_forall_sdiff_eq_zero hT
      fun p hp => (hAB0 p (hdiff p hp)).1
  have hBint : IntegrableOn B polarCoord.target :=
    (hB.continuousOn.integrableOn_compact hS).of_forall_sdiff_eq_zero hT
      fun p hp => (hAB0 p (hdiff p hp)).2
  have hinv : ∀ θ : ℝ, (uθ θ)⁻¹ = Real.cos θ - Real.sin θ * Complex.I := fun θ => by
    refine inv_eq_of_mul_eq_one_right ?_
    have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    unfold uθ
    linear_combination hcs - (Real.sin θ : ℂ) ^ 2 * Complex.I_sq
  have key : ∀ p ∈ polarCoord.target,
      p.1 • ((Complex.polarCoord.symm p)⁻¹ *
        (fderiv ℝ h (Complex.polarCoord.symm p) 1 +
          Complex.I * fderiv ℝ h (Complex.polarCoord.symm p) Complex.I)) =
        A p + Complex.I * B p := by
    intro p hp
    rw [polarCoord_target] at hp
    have hp0 : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hp.1)
    rw [polarCoord_symm_eq, Complex.real_smul, mul_inv, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ hp0, one_mul, hinv]
    simp only [A, B, d1, d2]
    linear_combination (-(Real.sin p.2 : ℂ) * fderiv ℝ h (p.1 * uθ p.2) Complex.I) * Complex.I_sq
  have hmeas : (volume : Measure (ℝ × ℝ)).restrict polarCoord.target =
      (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
    rw [polarCoord_target, Measure.volume_eq_prod, Measure.prod_restrict]
  have hAint' : Integrable A ((volume.restrict (Ioi (0 : ℝ))).prod
      (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rw [← hmeas]; exact hAint
  have hBint' : Integrable B ((volume.restrict (Ioi (0 : ℝ))).prod
      (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rw [← hmeas]; exact hBint
  -- radial part
  have hAval : ∫ p in polarCoord.target, A p = -(2 * Real.pi) * h 0 := by
    rw [hmeas, integral_prod_symm A hAint']
    have inner : ∀ θ : ℝ, ∫ r in Ioi (0 : ℝ), A (r, θ) = -h 0 := by
      intro θ
      have hcont : Continuous fun r : ℝ => h (r * uθ θ) :=
        hd.continuous.comp (Complex.continuous_ofReal.mul continuous_const)
      have hAθ : Continuous fun r : ℝ => A (r, θ) := hA.comp (continuous_id.prodMk continuous_const)
      have hi : IntegrableOn (fun r : ℝ => A (r, θ)) (Ioi 0) :=
        (hAθ.continuousOn.integrableOn_compact (isCompact_Icc (a := 0) (b := R1)))
          |>.of_forall_sdiff_eq_zero
          measurableSet_Ioi fun r hr => (hAB0 (r, θ) (by
            by_contra hlt; exact hr.2 ⟨le_of_lt hr.1, (lt_of_not_ge hlt).le⟩)).1
      have hlim : Tendsto (fun r : ℝ => h (r * uθ θ)) atTop (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop R1] with r hr
        exact ((hout _ (by rw [hnorm r θ (by linarith)]; exact hr)).1).symm
      have := integral_Ioi_of_hasDerivAt_of_tendsto (f := fun r : ℝ => h (r * uθ θ))
        (f' := fun r => A (r, θ)) hcont.continuousWithinAt
        (fun r _ => hasDerivAt_radial hd θ r) hi hlim
      rw [this]; simp
    simp_rw [inner]
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]),
      Complex.real_smul]
    push_cast; ring
  -- angular part
  have hBval : ∫ p in polarCoord.target, B p = 0 := by
    rw [hmeas, integral_prod B hBint']
    have inner : ∀ r ∈ Ioi (0 : ℝ), ∫ θ in Ioo (-Real.pi) Real.pi, B (r, θ) = 0 := by
      intro r hr
      have hBr : Continuous fun θ : ℝ => (r : ℂ) * B (r, θ) :=
        continuous_const.mul (hB.comp (continuous_const.prodMk continuous_id))
      have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun θ : ℝ => h (r * uθ θ)) (f' := fun θ => (r : ℂ) * B (r, θ))
        (a := -Real.pi) (b := Real.pi) (fun θ _ => hasDerivAt_angular hd r θ)
        (hBr.intervalIntegrable _ _)
      have hu : uθ Real.pi = uθ (-Real.pi) := by simp [uθ]
      rw [hu, sub_self, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        integral_Ioc_eq_integral_Ioo, integral_const_mul] at hF
      exact (mul_eq_zero.1 hF).resolve_left (Complex.ofReal_ne_zero.2 (ne_of_gt hr))
    rw [setIntegral_congr_fun measurableSet_Ioi inner, integral_zero]
  rw [← Complex.integral_comp_polarCoord_symm, setIntegral_congr_fun hT key,
    integral_add hAint (hBint.const_mul Complex.I), integral_const_mul, hAval, hBval]
  ring

/-! ### The `∂̄`-equation -/

theorem sum_mul_apply_eq (ζ0 : Fin 3 → ℂ) (L : R3 →L[ℝ] ℂ) :
    ∑ j, ζ0 j * L (EuclideanSpace.single j 1) = L (reVec ζ0) + Complex.I * L (imVec ζ0) := by
  have hre : reVec ζ0 = ∑ j, (ζ0 j).re • EuclideanSpace.single j (1 : ℝ) := by
    ext i; simp [reVec, Pi.single_apply]
  have him : imVec ζ0 = ∑ j, (ζ0 j).im • EuclideanSpace.single j (1 : ℝ) := by
    ext i; simp [imVec, Pi.single_apply]
  rw [hre, him, map_sum, map_sum]
  simp only [map_smul, Complex.real_smul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [← Complex.re_add_im (ζ0 j)]
  ring

theorem hasCompactSupport_slice {ζ0 : Fin 3 → ℂ} (hζ : IsUnitCR ζ0) {g : R3 → ℂ} {ρ : ℝ}
    (hρ : ∀ z, ρ < ‖z‖ → g z = 0) (x : R3) :
    HasCompactSupport (fun w : ℂ => g (x - planeMap ζ0 w)) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (2 * ‖x‖ + 2 * ρ)) fun w hw => by
    by_contra hne
    refine hw (mem_closedBall_zero_iff.2 (norm_le_of_near hζ (le_of_not_gt fun hlt => ?_)).2)
    exact hne (hρ _ hlt)

/-- **The `∂̄`-equation** `∑ⱼ ζ₀ⱼ ∂ⱼ Φ = g`. -/
theorem dbar_cauchyPhase {ζ0 : Fin 3 → ℂ} (hζ : IsUnitCR ζ0) {g : R3 → ℂ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g) (x : R3) :
    ∑ j, ζ0 j * pd j (cauchyPhase ζ0 g) x = g x := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
  simp only [pd]
  rw [sum_mul_apply_eq, (fderiv_cauchyPhase_apply hζ hg1 hgc x _).2,
    (fderiv_cauchyPhase_apply hζ hg1 hgc x _).2]
  simp only [cauchyPhase_eq]
  obtain ⟨ρ, hρ0, hρ1⟩ := exists_radius hgc
  have hcf : Continuous (fderiv ℝ g) := hg1.continuous_fderiv (by simp)
  obtain ⟨M1, hM1⟩ := hcf.bounded_above_of_compact_support (hgc.fderiv ℝ)
  have hk : ∀ y : R3, Integrable (fun w : ℂ => w⁻¹ * fderiv ℝ g (x - planeMap ζ0 w) y) volume :=
    fun y => integrable_kernel hζ (hcf.clm_apply continuous_const) (ρ := ρ) (M := M1 * ‖y‖)
      (fun z hz => by simp [hρ1 z hz])
      (fun z => (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hM1 z) (norm_nonneg _))) x
  set hfun : ℂ → ℂ := fun w => g (x - planeMap ζ0 w) with hfundef
  have hderiv : ∀ w v, fderiv ℝ hfun w v = -fderiv ℝ g (x - planeMap ζ0 w) (planeL ζ0 v) := by
    intro w v
    have h1 : HasFDerivAt (fun w => x - planeL ζ0 w) (0 - planeL ζ0) w :=
      (hasFDerivAt_const x w).sub (planeL ζ0).hasFDerivAt
    have h2 := (hg1.differentiable (by simp) (x - planeMap ζ0 w)).hasFDerivAt.comp w h1
    rw [show hfun = g ∘ fun w => x - planeL ζ0 w from rfl, h2.fderiv]
    simp [planeMap]
  have hfun1 : ContDiff ℝ 1 hfun := hg1.comp (contDiff_const.sub (planeL ζ0).contDiff)
  have hP := integral_dbar_div hfun1 (hasCompactSupport_slice hζ hρ0 x)
  have hcomb : (∫ w : ℂ, w⁻¹ * fderiv ℝ g (x - planeMap ζ0 w) (reVec ζ0)) +
      Complex.I * ∫ w : ℂ, w⁻¹ * fderiv ℝ g (x - planeMap ζ0 w) (imVec ζ0) =
      2 * Real.pi * g x := by
    rw [← integral_const_mul, ← integral_add (hk _) ((hk _).const_mul _)]
    have : (fun w : ℂ => w⁻¹ * fderiv ℝ g (x - planeMap ζ0 w) (reVec ζ0) +
        Complex.I * (w⁻¹ * fderiv ℝ g (x - planeMap ζ0 w) (imVec ζ0))) =
        fun w => -(w⁻¹ * (fderiv ℝ hfun w 1 + Complex.I * fderiv ℝ hfun w Complex.I)) := by
      funext w; rw [hderiv w 1, hderiv w Complex.I]; simp [planeL]; ring
    rw [this, integral_neg, hP]
    simp [hfun, planeMap]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    have := Real.pi_pos; exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  push_cast
  calc ((2 * (Real.pi : ℂ))⁻¹ * ∫ w : ℂ, w⁻¹ * fderiv ℝ g (x - planeMap ζ0 w) (reVec ζ0)) +
        Complex.I * ((2 * (Real.pi : ℂ))⁻¹ *
          ∫ w : ℂ, w⁻¹ * fderiv ℝ g (x - planeMap ζ0 w) (imVec ζ0))
      = (2 * (Real.pi : ℂ))⁻¹ * ((∫ w : ℂ, w⁻¹ * fderiv ℝ g (x - planeMap ζ0 w) (reVec ζ0)) +
        Complex.I * ∫ w : ℂ, w⁻¹ * fderiv ℝ g (x - planeMap ζ0 w) (imVec ζ0)) := by ring
    _ = g x := by rw [hcomb]; field_simp

/-! ## 3. Packaged for Krupchyk–Uhlmann (`ζ = s ζ₀`) -/

/-- `ζ₀ = ζ / s`. -/
def kuUnit (ζ : Fin 3 → ℂ) (s : ℝ) : Fin 3 → ℂ := fun j => ζ j / s

theorem isUnitCR_kuUnit {ζ : Fin 3 → ℂ} {s : ℝ} (h : IsCRZeta ζ s) : IsUnitCR (kuUnit ζ s) := by
  obtain ⟨hs, h1, h2, h3⟩ := h
  have hs0 : s ≠ 0 := hs.ne'
  refine ⟨?_, ?_, ?_⟩ <;> simp only [kuUnit, Complex.div_ofReal_re, Complex.div_ofReal_im]
  · simp_rw [div_pow]; rw [← Finset.sum_div, h1]; field_simp
  · simp_rw [div_pow]; rw [← Finset.sum_div, h2]; field_simp
  · simp_rw [div_mul_div_comm]; rw [← Finset.sum_div, h3, zero_div]

/-- `Φ♯ = cauchyPhase ζ₀ (-i ζ₀·A♯)`, `A♯ = mollR ε A`. -/
def kuPhase (ζ : Fin 3 → ℂ) (s ε : ℝ) (A : Fin 3 → R3 → ℂ) : R3 → ℂ :=
  cauchyPhase (kuUnit ζ s) fun x => -Complex.I * ∑ j, kuUnit ζ s j * mollR ε (A j) x

theorem norm_le_two_of_isUnitCR {ζ0 : Fin 3 → ℂ} (hζ : IsUnitCR ζ0) (j : Fin 3) :
    ‖ζ0 j‖ ≤ 2 := by
  have hre : (ζ0 j).re ^ 2 ≤ 1 := hζ.1 ▸ Finset.single_le_sum (f := fun j => (ζ0 j).re ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  have him : (ζ0 j).im ^ 2 ≤ 1 := hζ.2.1 ▸ Finset.single_le_sum (f := fun j => (ζ0 j).im ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  have h1 := sq_le_one_iff_abs_le_one _ |>.1 hre
  have h2 := sq_le_one_iff_abs_le_one _ |>.1 him
  linarith [Complex.norm_le_abs_re_add_abs_im (ζ0 j)]

theorem norm_lincomb_le {ζ0 : Fin 3 → ℂ} (hζ : IsUnitCR ζ0) {F : Fin 3 → ℂ} {B : ℝ}
    (hF : ∀ k, ‖F k‖ ≤ B) : ‖-Complex.I * ∑ k, ζ0 k * F k‖ ≤ 6 * B := by
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ k, ‖ζ0 k * F k‖ ≤ 2 * B := fun k => by
    rw [norm_mul]
    exact mul_le_mul (norm_le_two_of_isUnitCR hζ k) (hF k) (norm_nonneg _) (by norm_num)
  calc ∑ k, ‖ζ0 k * F k‖ ≤ ∑ _k : Fin 3, 2 * B := Finset.sum_le_sum fun k _ => this k
    _ = 6 * B := by simp; ring

theorem pd_lincomb {f : Fin 3 → R3 → ℂ} (hf : ∀ k, Differentiable ℝ (f k)) (c : ℂ)
    (d : Fin 3 → ℂ) (j : Fin 3) :
    pd j (fun x => c * ∑ k, d k * f k x) = fun x => c * ∑ k, d k * pd j (f k) x := by
  funext x
  have h : HasFDerivAt (fun x => c * ∑ k, d k * f k x)
      (c • ∑ k, d k • fderiv ℝ (f k) x) x :=
    (HasFDerivAt.fun_sum fun k _ => ((hf k x).hasFDerivAt.const_mul (d k))).const_mul c
  rw [pd, h.fderiv]
  simp [pd]

theorem tsupport_pd_subset (φ : R3 → ℂ) (j : Fin 3) : tsupport (pd j φ) ⊆ tsupport φ :=
  closure_minimal (fun x hx => by
    by_contra h; exact hx (pd_eq_zero_of_notMem_tsupport h j)) (isClosed_tsupport _)

/-- **The KU phase**: smooth, solves `ζ·∇Φ♯ + i ζ·A♯ = 0`, bounded uniformly in `ε`, with
`‖∂Φ♯‖∞ ≲ ε⁻¹ a`, `‖∂²Φ♯‖∞ ≲ ε⁻² a`; one constant depending only on `R`. -/
theorem kuPhase_spec (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ζ : Fin 3 → ℂ) (s ε a : ℝ) (A : Fin 3 → R3 → ℂ),
      IsCRZeta ζ s → 0 < ε → ε ≤ 1 → (∀ j, LocallyIntegrable (A j) volume) →
      (∀ j, ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) R → A j x = 0) → (∀ j x, ‖A j x‖ ≤ a) →
      ContDiff ℝ (⊤ : ℕ∞) (kuPhase ζ s ε A) ∧
      (∀ x, ∑ j, ζ j * pd j (kuPhase ζ s ε A) x + Complex.I * ∑ j, ζ j * mollR ε (A j) x = 0) ∧
      (∀ x, ‖kuPhase ζ s ε A x‖ ≤ C * a) ∧
      (∀ x j, ‖pd j (kuPhase ζ s ε A) x‖ ≤ C * ε⁻¹ * a) ∧
      (∀ x j k, ‖pd j (pd k (kuPhase ζ s ε A)) x‖ ≤ C * ε⁻¹ ^ 2 * a) := by
  obtain ⟨Cp, hCp0, hCp⟩ := exists_norm_cauchyPhase_le (R + 1)
  obtain ⟨Cm, hCm0, hCm⟩ := exists_norm_pd_mollR_le
  refine ⟨6 * Cp * (1 + Cm), by positivity, fun ζ s ε a A hζ hε hε1 hloc hsupp ha => ?_⟩
  have hu := isUnitCR_kuUnit hζ
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha 0 0)
  have hεi : 0 ≤ ε⁻¹ := inv_nonneg.2 hε.le
  set ζ0 := kuUnit ζ s with hζ0
  set As : Fin 3 → R3 → ℂ := fun k => mollR ε (A k) with hAsdef
  set g : R3 → ℂ := fun x => -Complex.I * ∑ k, ζ0 k * As k x with hgdef
  have hΦ : kuPhase ζ s ε A = cauchyPhase ζ0 g := rfl
  have hAs : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (As k) := fun k => contDiff_mollR ε (hloc k)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    contDiff_const.mul (ContDiff.sum fun k _ => contDiff_const.mul (hAs k))
  have hgε : ∀ x, R + ε < ‖x‖ → g x = 0 := fun x hx => by
    simp [g, As, mollR_eq_zero hε (hsupp _) hx]
  have hgc : HasCompactSupport g :=
    HasCompactSupport.intro (isCompact_closedBall (0 : R3) (R + ε)) fun x hx =>
      hgε x (by simpa using hx)
  have htsupp : tsupport g ⊆ closedBall (0 : R3) (R + ε) :=
    closure_minimal (fun x hx => by
      by_contra h; exact hx (hgε x (by simpa using h))) isClosed_closedBall
  have hpd0 : ∀ φ : R3 → ℂ, tsupport φ ⊆ closedBall (0 : R3) (R + ε) →
      ∀ x, R + 1 < ‖x‖ → ∀ j, pd j φ x = 0 := fun φ hφ x hx j =>
    pd_eq_zero_of_notMem_tsupport (fun h => by
      have := hφ h; rw [mem_closedBall_zero_iff] at this; linarith) j
  have hdAs : ∀ k, Differentiable ℝ (As k) := fun k => (hAs k).differentiable (by simp)
  have hpg : ∀ j, pd j g = fun x => -Complex.I * ∑ k, ζ0 k * pd j (As k) x :=
    fun j => pd_lincomb hdAs _ _ j
  have hppg : ∀ j k', pd j (pd k' g) =
      fun x => -Complex.I * ∑ k, ζ0 k * pd j (pd k' (As k)) x := by
    intro j k'
    rw [hpg k']
    exact pd_lincomb (fun k => (contDiff_pd (hAs k) k').differentiable (by simp)) _ _ j
  refine ⟨hΦ ▸ contDiff_cauchyPhase hu hg hgc, fun x => ?_, fun x => ?_, fun x j => ?_,
    fun x j k => ?_⟩
  · have hd := dbar_cauchyPhase hu hg hgc x
    have hζj : ∀ j, ζ j = (s : ℂ) * ζ0 j := fun j => by
      have : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hζ.1.ne'
      simp only [ζ0, kuUnit]; field_simp
    rw [hΦ]
    simp only [g, As, Fin.sum_univ_three] at hd ⊢
    rw [hζj 0, hζj 1, hζj 2]
    linear_combination (s : ℂ) * hd
  · rw [hΦ]
    have := hCp ζ0 hu g (6 * a) hg.continuous (fun x hx => hgε x (by linarith))
      (fun x => norm_lincomb_le hu fun k => norm_mollR_le ε (hloc k) (ha k) x) x
    refine this.trans ?_
    nlinarith [mul_nonneg (mul_nonneg hCp0 hCm0) ha0]
  · rw [hΦ, pd_cauchyPhase hu hg hgc j]
    have := hCp ζ0 hu (pd j g) (6 * (Cm * ε⁻¹ * a)) (contDiff_pd hg j).continuous
      (fun x hx => hpd0 g htsupp x hx j)
      (fun x => by
        rw [hpg j]
        exact norm_lincomb_le hu fun k => (hCm ε hε (A k) a (hloc k) (ha k) x j j).1) x
    refine this.trans ?_
    nlinarith [mul_nonneg (mul_nonneg hCp0 hεi) ha0,
      mul_nonneg (mul_nonneg (mul_nonneg hCp0 hCm0) hεi) ha0]
  · rw [hΦ, pd_cauchyPhase hu hg hgc k,
      pd_cauchyPhase hu (contDiff_pd hg k) (hasCompactSupport_pd' hgc k) j]
    have := hCp ζ0 hu (pd j (pd k g)) (6 * (Cm * ε⁻¹ ^ 2 * a))
      (contDiff_pd (contDiff_pd hg k) j).continuous
      (fun x hx => hpd0 (pd k g) ((tsupport_pd_subset g k).trans htsupp) x hx j)
      (fun x => by
        rw [hppg j k]
        exact norm_lincomb_le hu fun l => (hCm ε hε (A l) a (hloc l) (ha l) x j k).2) x
    refine this.trans ?_
    have hε2 : 0 ≤ ε⁻¹ ^ 2 := by positivity
    nlinarith [mul_nonneg (mul_nonneg hCp0 hε2) ha0,
      mul_nonneg (mul_nonneg (mul_nonneg hCp0 hCm0) hε2) ha0]

end MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
