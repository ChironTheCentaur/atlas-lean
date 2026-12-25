/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12SourceColumns3D
public import MathlibExt.Analysis.Scattering.W12RefPiecesHS3D
public import MathlibExt.Analysis.Scattering.W12SourceBound3D
public import MathlibExt.Analysis.Scattering.W12FixedPointWeakEq3D
public import MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
import Mathlib

/-!
# Fourier form of the source columns, kernel majorant and averages (RC1 PT4d-src, steps (b), (c))

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, the source estimates (3.8), `n = 3`.
`W12SourceColumns3D` bounds `‖C⁺‖²_{𝔖₂} ≤ ∫ ‖srcCol θ‖² dσ(θ)`. This file computes the column
and closes the source Hilbert–Schmidt bounds.

## Main results

* (b) **Plancherel link** for every `f ∈ L²` (not only Schwartz `f`):
  `𝓕 (𝒜⁻¹ L_χ† f) = |p_ζ(2πξ)|^{-1/2} 𝓕(χ f)` (`fourier_dualOp_ae`) and
  `𝓕 (𝒜⁻¹ L_{d}† f) = -2πi ⟨ξ, m⟩ |p_ζ(2πξ)|^{-1/2} 𝓕(χ f)` (`fourier_dualOpD_ae`).
  Plane-wave inputs: `𝓕(χ c η e^{i⟨k,·⟩})(ξ) = planeFT(χcη)(k - 2πξ)` (`cutFourier_extCol`).
  Hence `𝓕(srcCol θ) = |p_ζ(2πξ)|^{-1/2} srcSym` a.e. (`hasSym_fourier_srcCol`).
* (c) **Exact symbol** (`srcSym_eq`): with `v = 2πξ - k(θ)`, `p_ζ(k(θ)) = 0` and `ζ·ζ = 0`,
  `srcSym = q̂(v) - i (∑ₘ vₘ (i kₘ + ζₘ)) r̂(v)`, `q̂ = (η₀ηV)^ + i v·(η₀ηG)^` the transform of
  `V + div G` (`qHat`), `r̂ = (η₀ηr)^` (`rHat`), hats `planeFT · (-v)`.
  **Majorant** (`enorm_srcSym_sq_le`): `|srcSym|² ≤ srcWeight τ v = 2|q̂|² + 72 τ²|v|²|r̂|²`,
  uniformly in `θ` and in the frame.
* `lintegral_srcCol_le`: `∫ ‖srcCol θ‖² dσ ≤ (2π)⁻³ srcHS (srcWeight τ) τ F e3`, so
  `besselBound_srcPlus_srcHS`, `besselBound_srcMinus_srcHS` (frame `F.neg`, cut-off `conj η`).
* `avg_srcHS_srcWeight_le`: `avgT T (dirAvg srcHS) ≤ (248832/π)(2 Γ_T(|q̂|²) + 288 T² ∫ |r̂|²)`.

## Route

The Schwartz identities `W12TailHS3D.inner_Lχ_opA`, `W12RefPiecesHS3D.inner_Ld_opA` identify
`dualOp` on Schwartz inputs; `ae_eq_mul_of_schwartz` extends any such multiplier identity to all of
`L²` (Schwartz density, `L²` convergence ⇒ an a.e. convergent subsequence). The `L¹ ∩ L²` Fourier
transform agreement is `NoisyFaddeevCGOInversion3D.fourier_ae_eq_L2_R3`. The change of variables
`v = 2πξ - k` uses `map_addHaar_smul` and translation invariance.

## Scope

Hypotheses: `τ > 0`; `e₃` a unit vector `⊥ e₁, e₂`; the test maps are `Lφ ψ = η₀ Φ ψ`,
`Ld m ψ = η₀ DΦ (unitE m) ψ` for a realisation `HabRealise6 τ F Φ DΦ` and a smooth compactly
supported REAL cut-off `η₀`; the plane-wave cut-off `η` is any continuous compactly supported
complex function. The Bessel statements take `srcHS ≠ ⊤` (else use `lintegral_srcCol_le`, which
is the ENNReal form). Not done here: the per-frame `o(T)` limits (`Γ_T(|q̂|²) → 0` and
`T²∫|r̂|²`, consumer side).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12SourceFourier3D

open MeasureTheory Real Filter Topology FourierTransform ContinuousLinearMap SchwartzMap LineDeriv
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate SchwartzMap

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGORealise3D
open MathlibExt.Analysis.Scattering.W12PartialInverseOps3D
open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12TailHS3D
open MathlibExt.Analysis.Scattering.W12RefPiecesHS3D
open MathlibExt.Analysis.Scattering.W12SourceColumns3D
open MathlibExt.Analysis.Scattering.W12WindowLemma3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

local notation "L2" => Lp ℂ 2 (volume : Measure R3)

/-! ## Section 1: from Schwartz inputs to all of `L²` -/

/-- If `D θ = m · P θ` a.e. for Schwartz `θ`, then `D f = m · P f` a.e. for every `f ∈ L²`. -/
theorem ae_eq_mul_of_schwartz {D P : L2 →L[ℂ] L2} {m : R3 → ℂ}
    (h : ∀ θ : 𝓢(R3, ℂ), (D (θ.toLp 2) : R3 → ℂ) =ᵐ[volume] fun ξ => m ξ * P (θ.toLp 2) ξ)
    (f : L2) : (D f : R3 → ℂ) =ᵐ[volume] fun ξ => m ξ * P f ξ := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure R3)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  obtain ⟨x, hxs, hx⟩ := mem_closure_iff_seq_limit.mp (hd f)
  choose θ hθ using hxs
  have hD : Tendsto (fun n => D (x n)) atTop (𝓝 (D f)) := (D.continuous.tendsto f).comp hx
  have hP : Tendsto (fun n => P (x n)) atTop (𝓝 (P f)) := (P.continuous.tendsto f).comp hx
  obtain ⟨n1, hn1, h1⟩ := (tendstoInMeasure_of_tendsto_Lp hD).exists_seq_tendsto_ae
  obtain ⟨n2, hn2, h2⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hP.comp hn1.tendsto_atTop)).exists_seq_tendsto_ae
  have hall : ∀ᵐ ξ ∂volume, ∀ n, (D (x n) : R3 → ℂ) ξ = m ξ * P (x n) ξ := by
    rw [ae_all_iff]
    intro n
    have := h (θ n)
    rw [← toLpCLM_apply (𝕜 := ℝ), hθ n] at this
    exact this
  filter_upwards [h1, h2, hall] with ξ a b c
  have a' := a.comp hn2.tendsto_atTop
  have b' := b.const_mul (m ξ)
  simp only [Function.comp_def] at a' b'
  simp_rw [c] at a'
  exact tendsto_nhds_unique a' b'

variable {τ : ℝ} {F : HabFrame}

/-- `𝓕 ∘ 𝒜⁻¹ ∘ L†`: the Fourier side of the adjoint of `L ∘ 𝒜`. -/
def dualOp (hτ : τ ≠ 0) (F : HabFrame) (L : HabXDotSp τ F →L[ℂ] L2) : L2 →L[ℂ] L2 :=
  (Lp.fourierTransformₗᵢ R3 ℂ).toLinearIsometry.toContinuousLinearMap ∘L
    (opA hτ F).symm.toLinearIsometry.toContinuousLinearMap ∘L adjoint L

theorem dualOp_apply (hτ : τ ≠ 0) (F : HabFrame) (L : HabXDotSp τ F →L[ℂ] L2) (f : L2) :
    dualOp hτ F L f = 𝓕 ((opA hτ F).symm (adjoint L f)) := rfl

theorem dualOp_apply' (hτ : τ ≠ 0) (F : HabFrame) (L : HabXDotSp τ F →L[ℂ] L2) (f : L2) :
    dualOp hτ F L f = Lp.fourierTransformₗᵢ R3 ℂ
      ((opA hτ F).symm.toLinearIsometry.toContinuousLinearMap (adjoint L f)) := rfl

theorem inner_dualOp (hτ : τ ≠ 0) (F : HabFrame) (L : HabXDotSp τ F →L[ℂ] L2) (f z : L2) :
    ⟪dualOp hτ F L f, 𝓕 z⟫_ℂ = ⟪f, L (opA hτ F z)⟫_ℂ := by
  rw [dualOp_apply, Lp.inner_fourier_eq, ← adjoint_inner_left]
  conv_rhs => rw [← (opA hτ F).apply_symm_apply (adjoint L f)]
  rw [LinearIsometryEquiv.inner_map_map]

/-- Two elements with the same inner products against every `𝓕 z` are equal. -/
theorem eq_of_inner_fourier {a b : L2} (h : ∀ z : L2, ⟪a, 𝓕 z⟫_ℂ = ⟪b, 𝓕 z⟫_ℂ) : a = b := by
  refine ext_inner_right ℂ fun w => ?_
  have := h (𝓕⁻ w)
  rwa [FourierTransform.fourier_fourierInv_eq] at this

/-- The cut-off `χ` as an `L^∞` coefficient. -/
def cutCoef {χ : R3 → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) :
    Lp ℂ ∞ (volume : Measure R3) :=
  (memLp_top_of_bound (Complex.continuous_ofReal.comp hχ).aestronglyMeasurable
    (hχ.bounded_above_of_compact_support hχc).choose
    (ae_of_all _ fun x => by
      simpa [Complex.norm_real] using
        (hχ.bounded_above_of_compact_support hχc).choose_spec x)).toLp _

theorem coeFn_cutCoef {χ : R3 → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) :
    (cutCoef hχ hχc : R3 → ℂ) =ᵐ[volume] fun x => (χ x : ℂ) :=
  MemLp.coeFn_toLp _

/-- `f ↦ 𝓕(χ f)` on `L²`. -/
def cutFourier {χ : R3 → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) : L2 →L[ℂ] L2 :=
  (Lp.fourierTransformₗᵢ R3 ℂ).toLinearIsometry.toContinuousLinearMap ∘L mulCoef (cutCoef hχ hχc)

theorem cutFourier_apply {χ : R3 → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) (f : L2) :
    cutFourier hχ hχc f = 𝓕 (mulCoef (cutCoef hχ hχc) f) := rfl

theorem mulCoef_cutCoef_schwartz {χ : R3 → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχc : HasCompactSupport χ) (θ : 𝓢(R3, ℂ)) :
    mulCoef (cutCoef hχ.continuous hχc) (θ.toLp 2) = (cutSchwartz hχ hχc θ).toLp 2 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulCoef (cutCoef hχ.continuous hχc) (θ.toLp 2),
    coeFn_cutCoef hχ.continuous hχc, θ.coeFn_toLp 2 volume,
    (cutSchwartz hχ hχc θ).coeFn_toLp 2 volume] with x a b c d
  rw [a, b, c, d, cutSchwartz_apply]

theorem cutFourier_schwartz {χ : R3 → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχc : HasCompactSupport χ) (θ : 𝓢(R3, ℂ)) :
    (cutFourier hχ.continuous hχc (θ.toLp 2) : R3 → ℂ) =ᵐ[volume]
      ⇑(𝓕 (cutSchwartz hχ hχc θ) : 𝓢(R3, ℂ)) := by
  rw [cutFourier_apply, mulCoef_cutCoef_schwartz, SchwartzMap.toLp_fourier_eq]
  exact SchwartzMap.coeFn_toLp _ 2 _

/-! ## Section 2: the dual operators of the test maps -/

section Dual

variable {Φ : HabXDotSp τ F → R3 → ℂ} {χ : R3 → ℝ}

/-- On Schwartz inputs `dualOp L_χ` is `dualElem` (`inner_Lχ_opA`). -/
theorem dualOp_schwartz (hτ : 0 < τ) (hΦ : ∀ u, Φ (habEmbedDot τ F u) =ᵐ[volume] ⇑u)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    {Lχ : HabXDotSp τ F →L[ℂ] L2} (hL : ∀ ψ, Lχ ψ =ᵐ[volume] fun x => (χ x : ℂ) * Φ ψ x)
    (θ : 𝓢(R3, ℂ)) : dualOp hτ.ne' F Lχ (θ.toLp 2) = dualElem hτ F hχ hχc θ :=
  eq_of_inner_fourier fun z => by rw [inner_dualOp, inner_Lχ_opA hτ hΦ hχ hχc hL θ z]

/-- **(b), value part.** For every `f ∈ L²`, `𝓕(𝒜⁻¹ L_χ† f) = |p_ζ(2πξ)|^{-1/2} 𝓕(χ f)`. -/
theorem fourier_dualOp_ae (hτ : 0 < τ) (hΦ : ∀ u, Φ (habEmbedDot τ F u) =ᵐ[volume] ⇑u)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    {Lχ : HabXDotSp τ F →L[ℂ] L2} (hL : ∀ ψ, Lχ ψ =ᵐ[volume] fun x => (χ x : ℂ) * Φ ψ x)
    (f : L2) : (dualOp hτ.ne' F Lχ f : R3 → ℂ) =ᵐ[volume]
      fun ξ => wInvSqrt (habWDot τ F) ξ * cutFourier hχ.continuous hχc f ξ := by
  refine ae_eq_mul_of_schwartz (fun θ => ?_) f
  rw [dualOp_schwartz hτ hΦ hχ hχc hL θ]
  filter_upwards [coeFn_dualElem hτ F hχ hχc θ, cutFourier_schwartz hχ hχc θ] with ξ a b
  rw [a, b, mul_comm]

variable {DΦ : HabXDotSp τ F → R3 → ℂ}

theorem dualOp_schwartzD (hτ : 0 < τ) (m : R3)
    (hD : ∀ u, DΦ (habEmbedDot τ F u) =ᵐ[volume] ⇑(∂_{m} u : 𝓢(R3, ℂ)))
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    {Ld : HabXDotSp τ F →L[ℂ] L2} (hL : ∀ ψ, Ld ψ =ᵐ[volume] fun x => (χ x : ℂ) * DΦ ψ x)
    (θ : 𝓢(R3, ℂ)) : dualOp hτ.ne' F Ld (θ.toLp 2) = dualElemD hτ F m hχ hχc θ :=
  eq_of_inner_fourier fun z => by rw [inner_dualOp, inner_Ld_opA hτ m hD hχ hχc hL θ z]

/-- **(b), derivative part.** For every `f ∈ L²`,
`𝓕(𝒜⁻¹ L_{d}† f) = -2πi ⟨ξ, m⟩ |p_ζ(2πξ)|^{-1/2} 𝓕(χ f)`. -/
theorem fourier_dualOpD_ae (hτ : 0 < τ) (m : R3)
    (hD : ∀ u, DΦ (habEmbedDot τ F u) =ᵐ[volume] ⇑(∂_{m} u : 𝓢(R3, ℂ)))
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    {Ld : HabXDotSp τ F →L[ℂ] L2} (hL : ∀ ψ, Ld ψ =ᵐ[volume] fun x => (χ x : ℂ) * DΦ ψ x)
    (f : L2) : (dualOp hτ.ne' F Ld f : R3 → ℂ) =ᵐ[volume]
      fun ξ => (-(2 * π * Complex.I * (inner ℝ ξ m : ℝ)) * wInvSqrt (habWDot τ F) ξ) *
        cutFourier hχ.continuous hχc f ξ := by
  refine ae_eq_mul_of_schwartz (fun θ => ?_) f
  rw [dualOp_schwartzD hτ m hD hχ hχc hL θ]
  filter_upwards [coeFn_dualElemD hτ F m hχ hχc θ, cutFourier_schwartz hχ hχc θ] with ξ a b
  rw [a, b, HabermanCGORealise3D.fourier_lineDeriv_apply]
  ring

end Dual

/-! ## Section 3: plane-wave columns -/

section PlaneWave

/-- The `L²` Fourier transform of a modulated integrable function:
`𝓕(g e^{i⟨k,·⟩})(ξ) = planeFT g (k - 2πξ)`. -/
theorem fourier_planeWave_ae {u : L2} {g : R3 → ℂ} (k : R3)
    (hint : Integrable (fun x => g x * Complex.exp (Complex.I * (inner ℝ k x : ℝ))))
    (hu : (u : R3 → ℂ) =ᵐ[volume] fun x => g x * Complex.exp (Complex.I * (inner ℝ k x : ℝ))) :
    ((𝓕 u : L2) : R3 → ℂ) =ᵐ[volume] fun ξ => planeFT g (k - (2 * π) • ξ) := by
  set f : R3 → ℂ := fun x => g x * Complex.exp (Complex.I * (inner ℝ k x : ℝ)) with hf
  have h2 : MemLp f 2 volume := (Lp.memLp u).ae_eq hu
  have hu' : (𝓕 u : L2) = 𝓕 (h2.toLp f) := by
    rw [show u = h2.toLp f from Lp.ext (hu.trans h2.coeFn_toLp.symm)]
  rw [hu']
  refine (NoisyFaddeevCGOInversion3D.fourier_ae_eq_L2_R3 hint h2).symm.trans
    (ae_of_all _ fun ξ => ?_)
  show 𝓕 f ξ = planeFT g (k - (2 * π) • ξ)
  rw [Real.fourier_eq', planeFT]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have he : Complex.I * ((inner ℝ (k - (2 * π) • ξ) x : ℝ) : ℂ) =
      ((-2 * π * inner ℝ x ξ : ℝ) : ℂ) * Complex.I + Complex.I * ((inner ℝ k x : ℝ) : ℂ) := by
    rw [inner_sub_left, inner_smul_left, real_inner_comm ξ x]
    simp only [RCLike.conj_to_real]
    push_cast
    ring
  simp only [hf, smul_eq_mul]
  rw [he, Complex.exp_add]
  ring

theorem coeFn_kerCol {Kr : R3 → ℝ → ℂ} {κ : R3 → ℝ} {B : ℝ}
    (hK : IsL2Kernel Kr κ B circleMeasure) (θ : ℝ) :
    (kerCol hK θ : R3 → ℂ) =ᵐ[volume] fun x => Kr x θ :=
  MemLp.coeFn_toLp _

variable {η : R3 → ℂ} (hη : Continuous η) (hηc : HasCompactSupport η)

theorem coeFn_extCol (τ : ℝ) (F : HabFrame) (e3 : R3) (θ : ℝ) :
    (extCol hη hηc τ F e3 θ : R3 → ℂ) =ᵐ[volume]
      fun x => η x * Complex.exp (Complex.I * (inner ℝ (circleFreq τ F e3 θ) x : ℝ)) := by
  unfold extCol
  exact (coeFn_kerCol _ θ).trans (ae_of_all _ fun x => by simp [planeKer])

theorem coeFn_extDCol (τ : ℝ) (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1) (v : R3) (θ : ℝ) :
    (extDCol hη hηc τ F he3 v θ : R3 → ℂ) =ᵐ[volume]
      fun x => η x * (Complex.I * (inner ℝ (circleFreq τ F e3 θ) v : ℝ)) *
        Complex.exp (Complex.I * (inner ℝ (circleFreq τ F e3 θ) x : ℝ)) := by
  unfold extDCol
  exact (coeFn_kerCol _ θ).trans (ae_of_all _ fun x => rfl)

variable {χ : R3 → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)

include hχ hχc in
theorem memLp_cut : MemLp (fun x => (χ x : ℂ)) 2 volume :=
  (Complex.continuous_ofReal.comp hχ).memLp_of_hasCompactSupport
    (hχc.comp_left Complex.ofReal_zero)

/-- `𝓕(χ · c · ℰ_θ)`, the transform of the value column. -/
theorem cutFourier_extCol (c : Lp ℂ ∞ (volume : Measure R3)) (τ : ℝ) (F : HabFrame) (e3 : R3)
    (θ : ℝ) :
    (cutFourier hχ hχc (mulCoef c (extCol hη hηc τ F e3 θ)) : R3 → ℂ) =ᵐ[volume]
      fun ξ => planeFT (fun x => (χ x : ℂ) * c x * η x) (circleFreq τ F e3 θ - (2 * π) • ξ) := by
  set k := circleFreq τ F e3 θ
  have hu : (mulCoef (cutCoef hχ hχc) (mulCoef c (extCol hη hηc τ F e3 θ)) : R3 → ℂ) =ᵐ[volume]
      fun x => ((χ x : ℂ) * c x * η x) * Complex.exp (Complex.I * (inner ℝ k x : ℝ)) := by
    filter_upwards [coeFn_mulCoef (cutCoef hχ hχc) (mulCoef c (extCol hη hηc τ F e3 θ)),
      coeFn_cutCoef hχ hχc, coeFn_mulCoef c (extCol hη hηc τ F e3 θ),
      coeFn_extCol hη hηc τ F e3 θ] with x a b d e
    rw [a, b, d, e]
    ring
  have hint : Integrable (fun x => ((χ x : ℂ) * c x * η x) *
      Complex.exp (Complex.I * (inner ℝ k x : ℝ))) volume := by
    refine ((memLp_cut hχ hχc).integrable_mul
      (Lp.memLp (mulCoef c (extCol hη hηc τ F e3 θ)))).congr ?_
    filter_upwards [coeFn_mulCoef c (extCol hη hηc τ F e3 θ),
      coeFn_extCol hη hηc τ F e3 θ] with x d e
    simp only [Pi.mul_apply]
    rw [d, e]
    ring
  rw [cutFourier_apply]
  exact fourier_planeWave_ae k hint hu

/-- `𝓕(χ · c · i⟨k,v⟩ ℰ_θ)`, the transform of the derivative column. -/
theorem cutFourier_extDCol (c : Lp ℂ ∞ (volume : Measure R3)) (τ : ℝ) (F : HabFrame) {e3 : R3}
    (he3 : ‖e3‖ = 1) (v : R3) (θ : ℝ) :
    (cutFourier hχ hχc (mulCoef c (extDCol hη hηc τ F he3 v θ)) : R3 → ℂ) =ᵐ[volume]
      fun ξ => (Complex.I * (inner ℝ (circleFreq τ F e3 θ) v : ℝ)) *
        planeFT (fun x => (χ x : ℂ) * c x * η x) (circleFreq τ F e3 θ - (2 * π) • ξ) := by
  set k := circleFreq τ F e3 θ
  set a : ℂ := Complex.I * (inner ℝ k v : ℝ)
  have hu : (mulCoef (cutCoef hχ hχc) (mulCoef c (extDCol hη hηc τ F he3 v θ)) : R3 → ℂ)
      =ᵐ[volume] fun x => ((χ x : ℂ) * c x * η x * a) *
        Complex.exp (Complex.I * (inner ℝ k x : ℝ)) := by
    filter_upwards [coeFn_mulCoef (cutCoef hχ hχc) (mulCoef c (extDCol hη hηc τ F he3 v θ)),
      coeFn_cutCoef hχ hχc, coeFn_mulCoef c (extDCol hη hηc τ F he3 v θ),
      coeFn_extDCol hη hηc τ F he3 v θ] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    ring
  have hint : Integrable (fun x => ((χ x : ℂ) * c x * η x * a) *
      Complex.exp (Complex.I * (inner ℝ k x : ℝ))) volume := by
    refine ((memLp_cut hχ hχc).integrable_mul
      (Lp.memLp (mulCoef c (extDCol hη hηc τ F he3 v θ)))).congr ?_
    filter_upwards [coeFn_mulCoef c (extDCol hη hηc τ F he3 v θ),
      coeFn_extDCol hη hηc τ F he3 v θ] with x d e
    simp only [Pi.mul_apply]
    rw [d, e]
    ring
  rw [cutFourier_apply]
  refine (fourier_planeWave_ae k hint hu).trans (ae_of_all _ fun ξ => ?_)
  simp only [planeFT]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  ring

end PlaneWave

/-! ## Section 4: a.e. symbols of `L²` elements -/

/-- `u` is represented a.e. by the function `s`. -/
def HasSym (u : L2) (s : R3 → ℂ) : Prop := (u : R3 → ℂ) =ᵐ[volume] s

theorem HasSym.add {u u' : L2} {s s' : R3 → ℂ} (h : HasSym u s) (h' : HasSym u' s') :
    HasSym (u + u') (fun ξ => s ξ + s' ξ) :=
  (Lp.coeFn_add u u').trans (EventuallyEq.add h h')

theorem HasSym.sub {u u' : L2} {s s' : R3 → ℂ} (h : HasSym u s) (h' : HasSym u' s') :
    HasSym (u - u') (fun ξ => s ξ - s' ξ) :=
  (Lp.coeFn_sub u u').trans (EventuallyEq.sub h h')

theorem HasSym.smul {u : L2} {s : R3 → ℂ} (h : HasSym u s) (c : ℂ) :
    HasSym (c • u) (fun ξ => c * s ξ) :=
  (Lp.coeFn_smul c u).trans (EventuallyEq.const_smul h c)

theorem HasSym.zero : HasSym 0 (fun _ => 0) := Lp.coeFn_zero _ _ _

theorem HasSym.sum {ι : Type*} (t : Finset ι) {u : ι → L2} {s : ι → R3 → ℂ}
    (h : ∀ i ∈ t, HasSym (u i) (s i)) : HasSym (∑ i ∈ t, u i) (fun ξ => ∑ i ∈ t, s i ξ) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using HasSym.zero
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem HasSym.of_mul {u w : L2} {a s : R3 → ℂ} (h : HasSym u (fun ξ => a ξ * (w : R3 → ℂ) ξ))
    (hw : HasSym w s) : HasSym u (fun ξ => a ξ * s ξ) := by
  unfold HasSym at *
  filter_upwards [h, hw] with ξ h1 h2
  rw [h1, h2]

theorem HasSym.congr {u : L2} {s s' : R3 → ℂ} (h : HasSym u s) (hs : ∀ ξ, s ξ = s' ξ) :
    HasSym u s' := h.trans (ae_of_all _ hs)

/-! ## Section 5: the Fourier symbol of the source column -/

section Column

theorem dualOp_sub_smul (hτ : τ ≠ 0) (A B : HabXDotSp τ F →L[ℂ] L2) (c : ℂ) (y : L2) :
    dualOp hτ F (A - conj c • B) y = dualOp hτ F A y - c • dualOp hτ F B y := by
  simp only [dualOp_apply', map_sub, map_smulₛₗ, Complex.conj_conj, sub_apply, smul_apply,
    RingHom.id_apply]

variable (hτ : τ ≠ 0) {η : R3 → ℂ} (hη : Continuous η) (hηc : HasCompactSupport η)
  {e3 : R3} (he3 : ‖e3‖ = 1)
  (r V : Lp ℂ ∞ (volume : Measure R3)) (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))

/-- `𝓕(srcCol θ)` as the sum of the dual operators applied to the plane-wave inputs. -/
theorem fourier_srcCol_eq (F' : HabFrame) (ζ : Fin 3 → ℂ) (Lφ : HabXDotSp τ F' →L[ℂ] L2)
    (Ld : Fin 3 → HabXDotSp τ F' →L[ℂ] L2) (θ : ℝ) :
    (𝓕 (srcCol hτ hη hηc he3 r V G F' ζ Lφ Ld θ) : L2) =
      (∑ m, dualOp hτ F' (Ld m - conj (ζ m) • Lφ) (mulCoef r
          (extDCol hη hηc τ F' he3 (unitE m) θ + ζ m • extCol hη hηc τ F' e3 θ)))
        - (∑ m, (dualOp hτ F' Lφ (mulCoef (G m) (extDCol hη hηc τ F' he3 (unitE m) θ))
          + dualOp hτ F' (Ld m) (mulCoef (G m) (extCol hη hηc τ F' e3 θ))))
        + dualOp hτ F' Lφ (mulCoef V (extCol hη hηc τ F' e3 θ)) := by
  change Lp.fourierTransformₗᵢ R3 ℂ _ = _
  simp only [srcCol, dualOp_apply', map_add, map_sub, map_sum]

/-- **The column symbol before simplification**: with `P_c = planeFT(η₀ c η)(k(θ) - 2πξ)`,
`d_m = -2πi ξ_m`, `k_m = ⟨k(θ), e_m⟩`:
`∑ₘ (d_m - ζ_m)(i k_m + ζ_m) P_r - ∑ₘ (i k_m + d_m) P_{G_m} + P_V`. -/
def srcSym (η₀ : R3 → ℝ) (η : R3 → ℂ) (r V : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)) (τ : ℝ) (F' : HabFrame) (e3 : R3)
    (ζ : Fin 3 → ℂ) (θ : ℝ) (ξ : R3) : ℂ :=
  (∑ m, (-(2 * π * Complex.I * (inner ℝ ξ (unitE m) : ℝ)) - ζ m) *
      ((Complex.I * (inner ℝ (circleFreq τ F' e3 θ) (unitE m) : ℝ) + ζ m) *
        planeFT (fun x => (η₀ x : ℂ) * r x * η x) (circleFreq τ F' e3 θ - (2 * π) • ξ)))
    - (∑ m, (Complex.I * (inner ℝ (circleFreq τ F' e3 θ) (unitE m) : ℝ) +
        -(2 * π * Complex.I * (inner ℝ ξ (unitE m) : ℝ))) *
        planeFT (fun x => (η₀ x : ℂ) * G m x * η x) (circleFreq τ F' e3 θ - (2 * π) • ξ))
    + planeFT (fun x => (η₀ x : ℂ) * V x * η x) (circleFreq τ F' e3 θ - (2 * π) • ξ)

variable {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}
  {η₀ : R3 → ℝ} (h0 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η₀) (h0c : HasCompactSupport η₀)
  {Lφ : HabXDotSp τ F →L[ℂ] L2} {Ld : Fin 3 → HabXDotSp τ F →L[ℂ] L2}

set_option maxHeartbeats 1000000 in
include h0 h0c in
/-- **(b) for the column**: `𝓕(srcCol θ) = |p_ζ(2πξ)|^{-1/2} · srcSym` a.e. -/
theorem hasSym_fourier_srcCol (hτ0 : 0 < τ) (ζ : Fin 3 → ℂ)
    (hΦ : ∀ u, Φ (habEmbedDot τ F u) =ᵐ[volume] ⇑u)
    (hDΦ : ∀ m u, DΦ m (habEmbedDot τ F u) =ᵐ[volume] ⇑(∂_{m} u : 𝓢(R3, ℂ)))
    (hLφ : ∀ ψ, Lφ ψ =ᵐ[volume] fun x => (η₀ x : ℂ) * Φ ψ x)
    (hLd : ∀ m ψ, Ld m ψ =ᵐ[volume] fun x => (η₀ x : ℂ) * DΦ (unitE m) ψ x) (θ : ℝ) :
    HasSym (𝓕 (srcCol hτ0.ne' hη hηc he3 r V G F ζ Lφ Ld θ))
      (fun ξ => wInvSqrt (habWDot τ F) ξ * srcSym η₀ η r V G τ F e3 ζ θ ξ) := by
  set k := circleFreq τ F e3 θ
  have h0' := h0.continuous
  -- the transforms of the inputs
  have cE : ∀ c, HasSym (cutFourier h0' h0c (mulCoef c (extCol hη hηc τ F e3 θ)))
      (fun ξ => planeFT (fun x => (η₀ x : ℂ) * c x * η x) (k - (2 * π) • ξ)) :=
    fun c => cutFourier_extCol hη hηc h0' h0c c τ F e3 θ
  have cD : ∀ c m, HasSym (cutFourier h0' h0c (mulCoef c (extDCol hη hηc τ F he3 (unitE m) θ)))
      (fun ξ => (Complex.I * (inner ℝ k (unitE m) : ℝ)) *
        planeFT (fun x => (η₀ x : ℂ) * c x * η x) (k - (2 * π) • ξ)) :=
    fun c m => cutFourier_extDCol hη hηc h0' h0c c τ F he3 (unitE m) θ
  have cR : ∀ m, HasSym (cutFourier h0' h0c (mulCoef r (extDCol hη hηc τ F he3 (unitE m) θ +
      ζ m • extCol hη hηc τ F e3 θ)))
      (fun ξ => (Complex.I * (inner ℝ k (unitE m) : ℝ) + ζ m) *
        planeFT (fun x => (η₀ x : ℂ) * r x * η x) (k - (2 * π) • ξ)) := by
    intro m
    rw [map_add, map_smul, map_add, map_smul]
    exact ((cD r m).add ((cE r).smul (ζ m))).congr fun ξ => by ring
  -- the dual operators
  have dφ : ∀ y, HasSym (dualOp hτ0.ne' F Lφ y)
      (fun ξ => wInvSqrt (habWDot τ F) ξ * cutFourier h0' h0c y ξ) :=
    fun y => fourier_dualOp_ae hτ0 hΦ h0 h0c hLφ y
  have dd : ∀ m y, HasSym (dualOp hτ0.ne' F (Ld m) y)
      (fun ξ => (-(2 * π * Complex.I * (inner ℝ ξ (unitE m) : ℝ)) * wInvSqrt (habWDot τ F) ξ) *
        cutFourier h0' h0c y ξ) :=
    fun m y => fourier_dualOpD_ae hτ0 (unitE m) (hDΦ (unitE m)) h0 h0c (hLd m) y
  have hr : ∀ m, HasSym (dualOp hτ0.ne' F (Ld m - conj (ζ m) • Lφ) (mulCoef r
      (extDCol hη hηc τ F he3 (unitE m) θ + ζ m • extCol hη hηc τ F e3 θ)))
      (fun ξ => -(2 * π * Complex.I * (inner ℝ ξ (unitE m) : ℝ)) * wInvSqrt (habWDot τ F) ξ *
          ((Complex.I * (inner ℝ k (unitE m) : ℝ) + ζ m) *
            planeFT (fun x => (η₀ x : ℂ) * r x * η x) (k - (2 * π) • ξ)) -
        ζ m * (wInvSqrt (habWDot τ F) ξ * ((Complex.I * (inner ℝ k (unitE m) : ℝ) + ζ m) *
          planeFT (fun x => (η₀ x : ℂ) * r x * η x) (k - (2 * π) • ξ)))) := by
    intro m
    rw [dualOp_sub_smul]
    exact ((dd m _).of_mul (cR m)).sub (((dφ _).of_mul (cR m)).smul (ζ m))
  have hg : ∀ m, HasSym (dualOp hτ0.ne' F Lφ (mulCoef (G m) (extDCol hη hηc τ F he3 (unitE m) θ))
      + dualOp hτ0.ne' F (Ld m) (mulCoef (G m) (extCol hη hηc τ F e3 θ)))
      (fun ξ => wInvSqrt (habWDot τ F) ξ * (Complex.I * (inner ℝ k (unitE m) : ℝ) *
          planeFT (fun x => (η₀ x : ℂ) * G m x * η x) (k - (2 * π) • ξ)) +
        -(2 * π * Complex.I * (inner ℝ ξ (unitE m) : ℝ)) * wInvSqrt (habWDot τ F) ξ *
          planeFT (fun x => (η₀ x : ℂ) * G m x * η x) (k - (2 * π) • ξ)) :=
    fun m => ((dφ _).of_mul (cD (G m) m)).add ((dd m _).of_mul (cE (G m)))
  rw [fourier_srcCol_eq]
  refine ((HasSym.sum Finset.univ fun m _ => hr m).sub (HasSym.sum Finset.univ fun m _ => hg m)).add
    ((dφ _).of_mul (cE V)) |>.congr fun ξ => ?_
  simp only [srcSym, Fin.sum_univ_three]
  ring

end Column

/-! ## Section 6: the exact symbol and its majorant (step (c)) -/

section Majorant

/-- `q̂(v) = (η₀Vη)^(v) + i ∑ v_m (η₀G_mη)^(v)`, the transform of `V + div G`
(hats `planeFT · (-v)`). -/
def qHat (η₀ : R3 → ℝ) (η : R3 → ℂ) (V : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)) (v : R3) : ℂ :=
  planeFT (fun x => (η₀ x : ℂ) * V x * η x) (-v) +
    Complex.I * ∑ m, (v m : ℂ) * planeFT (fun x => (η₀ x : ℂ) * G m x * η x) (-v)

/-- `r̂(v) = (η₀rη)^(v)`. -/
def rHat (η₀ : R3 → ℝ) (η : R3 → ℂ) (r : Lp ℂ ∞ (volume : Measure R3)) (v : R3) : ℂ :=
  planeFT (fun x => (η₀ x : ℂ) * r x * η x) (-v)

/-- The `θ`-independent majorant `2|q̂|² + 72 τ² |v|² |r̂|²`. -/
def srcWeight (η₀ : R3 → ℝ) (η : R3 → ℂ) (r V : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)) (τ : ℝ) (v : R3) : ℝ≥0∞ :=
  2 * ‖qHat η₀ η V G v‖ₑ ^ 2 + ENNReal.ofReal (72 * τ ^ 2 * ‖v‖ ^ 2) * ‖rHat η₀ η r v‖ₑ ^ 2

variable {η₀ : R3 → ℝ} {η : R3 → ℂ} (r V : Lp ℂ ∞ (volume : Measure R3))
  (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)) {e3 : R3}

/-- **The exact column symbol.** With `v = 2πξ - k(θ)`, `p_ζ(k(θ)) = 0` and `ζ·ζ = 0`:
`srcSym = q̂(v) - i (∑ v_m (i k_m + ζ_m)) r̂(v)`. -/
theorem srcSym_eq (he3 : ‖e3‖ = 1) (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0)
    (θ : ℝ) (ξ : R3) :
    srcSym η₀ η r V G τ F e3 (habZeta τ F) θ ξ =
      qHat η₀ η V G ((2 * π) • ξ - circleFreq τ F e3 θ) - Complex.I *
        (∑ m, (((2 * π) • ξ - circleFreq τ F e3 θ) m : ℂ) *
          (Complex.I * (circleFreq τ F e3 θ m : ℂ) + habZeta τ F m)) *
        rHat η₀ η r ((2 * π) • ξ - circleFreq τ F e3 θ) := by
  set k := circleFreq τ F e3 θ
  have hs := W12FixedPointWeakEq3D.sum_sq_eq_habSym (τ := τ) (F := F) k
  rw [W12FixedPointWeakEq3D.habSym_circleFreq he3 h13 h23 θ] at hs
  simp only [W12FixedPointWeakEq3D.inner_unitE] at hs
  have hneg : -((2 * π) • ξ - k) = k - (2 * π) • ξ := neg_sub _ _
  simp only [srcSym, qHat, rHat, hneg, W12FixedPointWeakEq3D.inner_unitE, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  simp only [Fin.sum_univ_three] at hs ⊢
  push_cast
  linear_combination (-(planeFT (fun x => (η₀ x : ℂ) * r x * η x) (k - (2 * π) • ξ))) * hs

/-- `|i k_m + ζ_m| ≤ 2|τ|` on the circle. -/
theorem norm_mode_le (he3 : ‖e3‖ = 1) (h23 : inner ℝ F.e2 e3 = 0) (θ : ℝ) (m : Fin 3) :
    ‖Complex.I * (circleFreq τ F e3 θ m : ℂ) + habZeta τ F m‖ ≤ 2 * |τ| := by
  set b : R3 := Real.cos θ • F.e2 + Real.sin θ • e3
  have hb : ‖b‖ = 1 := W12SourceBound3D.norm_circle_dir he3 h23 θ
  have hk : circleFreq τ F e3 θ m = τ * b m + τ * F.e2 m := by
    simp [circleFreq, b, mul_add]
  have he : Complex.I * (circleFreq τ F e3 θ m : ℂ) + habZeta τ F m =
      ((τ * F.e1 m : ℝ) : ℂ) + Complex.I * ((τ * b m : ℝ) : ℂ) := by
    rw [hk, habZeta]; push_cast; ring
  rw [he]
  have h1 : |F.e1 m| ≤ 1 := by
    have := PiLp.norm_apply_le F.e1 m; rw [F.norm_e1] at this; simpa [Real.norm_eq_abs] using this
  have h2 : |b m| ≤ 1 := by
    have := PiLp.norm_apply_le b m; rw [hb] at this; simpa [Real.norm_eq_abs] using this
  calc ‖((τ * F.e1 m : ℝ) : ℂ) + Complex.I * ((τ * b m : ℝ) : ℂ)‖
      ≤ ‖((τ * F.e1 m : ℝ) : ℂ)‖ + ‖Complex.I * ((τ * b m : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = |τ| * |F.e1 m| + |τ| * |b m| := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
    _ ≤ |τ| * 1 + |τ| * 1 := by gcongr
    _ = 2 * |τ| := by ring

/-- `|∑ v_m (i k_m + ζ_m)| ≤ 6 |τ| |v|`. -/
theorem norm_modeSum_le (he3 : ‖e3‖ = 1) (h23 : inner ℝ F.e2 e3 = 0) (θ : ℝ) (v : R3) :
    ‖∑ m, (v m : ℂ) * (Complex.I * (circleFreq τ F e3 θ m : ℂ) + habZeta τ F m)‖ ≤
      6 * |τ| * ‖v‖ := by
  refine (norm_sum_le _ _).trans ?_
  have : ∀ m, ‖(v m : ℂ) * (Complex.I * (circleFreq τ F e3 θ m : ℂ) + habZeta τ F m)‖ ≤
      ‖v‖ * (2 * |τ|) := fun m => by
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (PiLp.norm_apply_le v m) (norm_mode_le he3 h23 θ m) (norm_nonneg _)
      (norm_nonneg _)
  refine (Finset.sum_le_sum fun m _ => this m).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  nlinarith [norm_nonneg v, abs_nonneg τ]

/-- **The kernel majorant**: `|srcSym|² ≤ srcWeight τ (2πξ - k(θ))`, uniformly in `θ`. -/
theorem enorm_srcSym_sq_le (he3 : ‖e3‖ = 1) (h13 : inner ℝ F.e1 e3 = 0)
    (h23 : inner ℝ F.e2 e3 = 0) (θ : ℝ) (ξ : R3) :
    ‖srcSym η₀ η r V G τ F e3 (habZeta τ F) θ ξ‖ₑ ^ 2 ≤
      srcWeight η₀ η r V G τ ((2 * π) • ξ - circleFreq τ F e3 θ) := by
  set v := (2 * π) • ξ - circleFreq τ F e3 θ
  set q := qHat η₀ η V G v
  set ρ := rHat η₀ η r v
  set S := ∑ m, (v m : ℂ) * (Complex.I * (circleFreq τ F e3 θ m : ℂ) + habZeta τ F m)
  have hS := norm_modeSum_le he3 h23 θ v (τ := τ) (F := F)
  rw [srcSym_eq r V G he3 h13 h23 θ ξ]
  have hreal : ‖q - Complex.I * S * ρ‖ ^ 2 ≤ 2 * ‖q‖ ^ 2 + 72 * τ ^ 2 * ‖v‖ ^ 2 * ‖ρ‖ ^ 2 := by
    have h1 : ‖q - Complex.I * S * ρ‖ ≤ ‖q‖ + ‖S‖ * ‖ρ‖ := by
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
    have h2 : ‖S‖ * ‖ρ‖ ≤ 6 * |τ| * ‖v‖ * ‖ρ‖ := mul_le_mul_of_nonneg_right hS (norm_nonneg _)
    have h3 : (6 * |τ| * ‖v‖ * ‖ρ‖) ^ 2 = 36 * τ ^ 2 * ‖v‖ ^ 2 * ‖ρ‖ ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
    have h4 : ‖q - Complex.I * S * ρ‖ ^ 2 ≤ (‖q‖ + 6 * |τ| * ‖v‖ * ‖ρ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (h1.trans (by linarith)) 2
    nlinarith [sq_nonneg (‖q‖ - 6 * |τ| * ‖v‖ * ‖ρ‖)]
  have he : ∀ z : ℂ, ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := fun z => by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [srcWeight, he, he, he]
  calc ENNReal.ofReal (‖q - Complex.I * S * ρ‖ ^ 2)
      ≤ ENNReal.ofReal (2 * ‖q‖ ^ 2 + 72 * τ ^ 2 * ‖v‖ ^ 2 * ‖ρ‖ ^ 2) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = 2 * ENNReal.ofReal (‖q‖ ^ 2) +
        ENNReal.ofReal (72 * τ ^ 2 * ‖v‖ ^ 2) * ENNReal.ofReal (‖ρ‖ ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul (by positivity)]
        norm_num

end Majorant

/-! ## Section 7: the column norm in `srcHS` form -/

section ColumnNorm

theorem enorm_sq_eq_lintegral (u : L2) : ‖u‖ₑ ^ 2 = ∫⁻ ξ, ‖(u : R3 → ℂ) ξ‖ₑ ^ 2 := by
  rw [Lp.eNorm_def]
  have := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero (Lp.aestronglyMeasurable u)
    (μ := (volume : Measure R3))
  simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] using this

theorem enorm_fourier (u : L2) : ‖(𝓕 u : L2)‖ₑ = ‖u‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, Lp.norm_fourier_eq]

/-- `|p_ζ(2πξ)|^{-1/2}` squared is at most `|p_ζ(2πξ)|⁻¹` (it is `0` where `p_ζ = 0`). -/
theorem enorm_wInvSqrt_sq_le (ξ : R3) :
    ‖wInvSqrt (habWDot τ F) ξ‖ₑ ^ 2 ≤ (‖habSym τ F ((2 * π) • ξ)‖ₑ)⁻¹ := by
  have hw : habWDot τ F ξ = ‖habSym τ F ((2 * π) • ξ)‖ := rfl
  set w := ‖habSym τ F ((2 * π) • ξ)‖ with hw_def
  have hw0 : 0 ≤ w := norm_nonneg _
  rw [wInvSqrt, hw, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hw0 _), ← ENNReal.ofReal_pow (Real.rpow_nonneg hw0 _),
    ← ofReal_norm (habSym τ F _), ← hw_def]
  rcases hw0.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by norm_num)]; simp
  · rw [← ENNReal.ofReal_inv_of_pos h, ← Real.rpow_natCast, ← Real.rpow_mul hw0]
    norm_num
    rw [Real.rpow_neg_one]

variable (hτ0 : 0 < τ) {η : R3 → ℂ} (hη : Continuous η) (hηc : HasCompactSupport η)
  {e3 : R3} (he3 : ‖e3‖ = 1) (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0)
  (r V : Lp ℂ ∞ (volume : Measure R3)) (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
  {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}
  {η₀ : R3 → ℝ} (h0 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η₀) (h0c : HasCompactSupport η₀)
  {Lφ : HabXDotSp τ F →L[ℂ] L2} {Ld : Fin 3 → HabXDotSp τ F →L[ℂ] L2}
  (hΦ : ∀ u, Φ (habEmbedDot τ F u) =ᵐ[volume] ⇑u)
  (hDΦ : ∀ m u, DΦ m (habEmbedDot τ F u) =ᵐ[volume] ⇑(∂_{m} u : 𝓢(R3, ℂ)))
  (hLφ : ∀ ψ, Lφ ψ =ᵐ[volume] fun x => (η₀ x : ℂ) * Φ ψ x)
  (hLd : ∀ m ψ, Ld m ψ =ᵐ[volume] fun x => (η₀ x : ℂ) * DΦ (unitE m) ψ x)

include h0 h0c hΦ hDΦ hLφ hLd he3 h13 h23 in
/-- **The column norm** (steps (b) + (c)): with the `θ`-independent weight `srcWeight`,
`‖srcCol θ‖² ≤ (2π)⁻³ ∫ srcWeight τ v |p_ζ(v + k(θ))|⁻¹ dv` (the `srcHS` integrand). -/
theorem enorm_srcCol_sq_le (θ : ℝ) :
    ‖srcCol hτ0.ne' hη hηc he3 r V G F (habZeta τ F) Lφ Ld θ‖ₑ ^ 2 ≤
      ENNReal.ofReal ((2 * π) ^ 3)⁻¹ * ∫⁻ v, srcWeight η₀ η r V G τ v *
        (‖habSym τ F (v + circleFreq τ F e3 θ)‖ₑ)⁻¹ := by
  set k := circleFreq τ F e3 θ
  have hS := hasSym_fourier_srcCol hη hηc he3 r V G h0 h0c hτ0 (habZeta τ F) hΦ hDΦ hLφ hLd θ
  rw [← enorm_fourier, enorm_sq_eq_lintegral, lintegral_congr_ae (hS.mono fun ξ h => by rw [h])]
  set g : R3 → ℝ≥0∞ := fun a => srcWeight η₀ η r V G τ (a - k) * (‖habSym τ F a‖ₑ)⁻¹
  have h1 : ∫⁻ ξ, ‖wInvSqrt (habWDot τ F) ξ * srcSym η₀ η r V G τ F e3 (habZeta τ F) θ ξ‖ₑ ^ 2 ≤
      ∫⁻ ξ, g ((2 * π) • ξ) := by
    refine lintegral_mono fun ξ => ?_
    rw [eNorm_mul, mul_pow, mul_comm]
    exact mul_le_mul' (enorm_srcSym_sq_le r V G he3 h13 h23 θ ξ) (enorm_wInvSqrt_sq_le ξ)
  refine h1.trans_eq ?_
  have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
  have hmap : Measure.map (MeasurableEquiv.smul₀ (2 * π) h2pi) (volume : Measure R3) =
      ENNReal.ofReal |((2 * π) ^ 3)⁻¹| • volume := by
    have := Measure.map_addHaar_smul (volume : Measure R3) h2pi
    rw [finrank_euclideanSpace_fin] at this
    rw [← this]; rfl
  have h2 : ∫⁻ ξ, g ((2 * π) • ξ) = ENNReal.ofReal |((2 * π) ^ 3)⁻¹| * ∫⁻ a, g a := by
    calc ∫⁻ ξ, g ((2 * π) • ξ)
        = ∫⁻ a, g a ∂(Measure.map (MeasurableEquiv.smul₀ (2 * π) h2pi) (volume : Measure R3)) := by
          rw [lintegral_map_equiv]; rfl
      _ = _ := by rw [hmap, lintegral_smul_measure, smul_eq_mul]
  rw [h2, abs_of_pos (by positivity)]
  congr 1
  have := lintegral_sub_right_eq_self
    (fun v => srcWeight η₀ η r V G τ v * (‖habSym τ F (v + k)‖ₑ)⁻¹) k (μ := (volume : Measure R3))
  simp only [sub_add_cancel] at this
  exact this

include h0 h0c hΦ hDΦ hLφ hLd he3 h13 h23 in
/-- **`∫ ‖srcCol θ‖² dσ ≤ (2π)⁻³ srcHS`**, the Bessel constant of `srcPlus` in `srcHS` form. -/
theorem lintegral_srcCol_le :
    ∫⁻ θ, ‖srcCol hτ0.ne' hη hηc he3 r V G F (habZeta τ F) Lφ Ld θ‖ₑ ^ 2 ∂circleMeasure ≤
      ENNReal.ofReal ((2 * π) ^ 3)⁻¹ *
        W12SourceBound3D.srcHS (srcWeight η₀ η r V G τ) τ F e3 := by
  unfold W12SourceBound3D.srcHS
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun θ =>
    enorm_srcCol_sq_le hτ0 hη hηc he3 h13 h23 r V G h0 h0c hΦ hDΦ hLφ hLd θ

end ColumnNorm

/-! ## Section 8: the Bessel bound of `srcPlus` and the averaged bound -/

section Averages

theorem continuous_planeFT {g : R3 → ℂ} (hg : Integrable g) : Continuous (planeFT g) := by
  unfold planeFT
  refine continuous_of_dominated (bound := fun x => ‖g x‖) (fun w => ?_) (fun w => ?_)
    hg.norm (ae_of_all _ fun x => ?_)
  · exact hg.aestronglyMeasurable.mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).aestronglyMeasurable
  · refine ae_of_all _ fun x => ?_
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  · exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const))))

theorem integrable_cut_coef {η₀ : R3 → ℝ} (h0 : Continuous η₀) {η : R3 → ℂ} (hη : Continuous η)
    (hηc : HasCompactSupport η) (c : Lp ℂ ∞ (volume : Measure R3)) :
    Integrable (fun x => (η₀ x : ℂ) * c x * η x) := by
  have hi : Integrable (fun x => (η₀ x : ℂ) * η x) :=
    ((Complex.continuous_ofReal.comp h0).mul hη).integrable_of_hasCompactSupport hηc.mul_left
  have := hi.mul_of_top_left (Lp.memLp c)
  refine this.congr (ae_of_all _ fun x => ?_)
  simp only [Pi.mul_apply]
  ring

variable {η₀ : R3 → ℝ} {η : R3 → ℂ} (r V : Lp ℂ ∞ (volume : Measure R3))
  (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))

theorem measurable_qHat (h0 : Continuous η₀) (hη : Continuous η) (hηc : HasCompactSupport η) :
    Measurable (qHat η₀ η V G) := by
  unfold qHat
  refine ((continuous_planeFT (integrable_cut_coef h0 hη hηc V)).comp continuous_neg).add
    (continuous_const.mul (continuous_finsetSum _ fun m _ => ?_)) |>.measurable
  exact (Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ m))).mul
    ((continuous_planeFT (integrable_cut_coef h0 hη hηc (G m))).comp continuous_neg)

theorem measurable_rHat (h0 : Continuous η₀) (hη : Continuous η) (hηc : HasCompactSupport η) :
    Measurable (rHat η₀ η r) :=
  ((continuous_planeFT (integrable_cut_coef h0 hη hηc r)).comp continuous_neg).measurable

theorem measurable_srcWeight (h0 : Continuous η₀) (hη : Continuous η) (hηc : HasCompactSupport η)
    (τ : ℝ) : Measurable (srcWeight η₀ η r V G τ) := by
  unfold srcWeight
  refine (measurable_const.mul ((measurable_qHat V G h0 hη hηc).eNorm.pow_const 2)).add
    ((ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_norm.pow_const 2))).mul
      ((measurable_rHat r h0 hη hηc).eNorm.pow_const 2))

theorem srcWeight_mono {τ τ' : ℝ} (h : τ ^ 2 ≤ τ' ^ 2) (v : R3) :
    srcWeight η₀ η r V G τ v ≤ srcWeight η₀ η r V G τ' v := by
  unfold srcWeight
  gcongr

/-- `gammaW T (srcWeight (2T)) ≤ 2 Γ_T(|q̂|²) + 288 T² ∫ |r̂|²`. -/
theorem gammaW_srcWeight_le (h0 : Continuous η₀) (hη : Continuous η) (hηc : HasCompactSupport η)
    {T : ℝ} (hT : 0 < T) :
    W12SourceBound3D.gammaW T (srcWeight η₀ η r V G (2 * T)) ≤
      2 * W12SourceBound3D.gammaW T (fun v => ‖qHat η₀ η V G v‖ₑ ^ 2) +
        ENNReal.ofReal (288 * T ^ 2) * ∫⁻ v, ‖rHat η₀ η r v‖ₑ ^ 2 := by
  unfold W12SourceBound3D.gammaW
  have hq : Measurable fun v : R3 =>
      (ENNReal.ofReal (‖v‖ ^ 2 + T * ‖v‖))⁻¹ * ‖qHat η₀ η V G v‖ₑ ^ 2 :=
    (ENNReal.measurable_ofReal.comp ((measurable_norm.pow_const 2).add
      (measurable_const.mul measurable_norm))).inv.mul
      ((measurable_qHat V G h0 hη hηc).eNorm.pow_const 2)
  rw [← lintegral_const_mul _ hq, ← lintegral_const_mul _
    ((measurable_rHat r h0 hη hηc).eNorm.pow_const 2), ← lintegral_add_left (hq.const_mul _)]
  refine lintegral_mono fun v => ?_
  simp only [srcWeight]
  rw [mul_add]
  refine add_le_add (le_of_eq (by ring)) ?_
  rw [← mul_assoc]
  refine mul_le_mul' ?_ le_rfl
  rcases (norm_nonneg v).eq_or_lt with h | h
  · rw [← h]; simp
  · rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_le_iff₀ (by positivity)]
    nlinarith [mul_pos hT h, sq_nonneg T]

/-- **The averaged source bound** (paper (3.8), all of the source at once): the `τ`- and
direction-averaged `srcHS` of the column weight is `≤ (248832/π)(2 Γ_T(|q̂|²) + 288 T² ∫|r̂|²)`,
`q = η₀η(V + div G)` (`qHat`), `r̂ = (η₀ηr)^` (`rHat`). -/
theorem avg_srcHS_srcWeight_le (h0 : Continuous η₀) (hη : Continuous η)
    (hηc : HasCompactSupport η) {T : ℝ} (hT : 0 < T) (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1)
    (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0) :
    avgT T (fun τ => dirAvg (W12SourceBound3D.srcHS (srcWeight η₀ η r V G τ) τ) F e3) ≤
      ENNReal.ofReal (248832 / π) *
        (2 * W12SourceBound3D.gammaW T (fun v => ‖qHat η₀ η V G v‖ₑ ^ 2) +
          ENNReal.ofReal (288 * T ^ 2) * ∫⁻ v, ‖rHat η₀ η r v‖ₑ ^ 2) := by
  refine (W12SourceBound3D.source_abstract_mono (measurable_srcWeight r V G h0 hη hηc (2 * T))
    hT F he3 h13 h23 fun τ hτ v => srcWeight_mono r V G ?_ v).trans
    (mul_le_mul' le_rfl (gammaW_srcWeight_le r V G h0 hη hηc hT))
  exact pow_le_pow_left₀ (hT.le.trans hτ.1) hτ.2 2

end Averages

/-! ## Section 9: the Bessel bounds of `srcPlus` and `srcMinus` -/

section Bessel

open MathlibExt.Analysis.InnerProductSpace.HSRankBound
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.W12PairingOps3D
open MathlibExt.Analysis.Scattering.W12AdjointFrame3D

variable (hτ0 : 0 < τ) (F) {η : R3 → ℂ} (hη : Continuous η) (hηc : HasCompactSupport η)
  {e3 : R3} (he3 : ‖e3‖ = 1) (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0)
  (r V : Lp ℂ ∞ (volume : Measure R3)) (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
  {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}
  {η₀ : R3 → ℝ} (h0 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η₀) (h0c : HasCompactSupport η₀)
  {Lφ : HabXDotSp τ F →L[ℂ] L2} {Ld : Fin 3 → HabXDotSp τ F →L[ℂ] L2}
  (hR : HabRealise6 τ F Φ DΦ)
  (hLφ : ∀ ψ, Lφ ψ =ᵐ[volume] fun x => (η₀ x : ℂ) * Φ ψ x)
  (hLd : ∀ m ψ, Ld m ψ =ᵐ[volume] fun x => (η₀ x : ℂ) * DΦ (unitE m) ψ x)

include h0 h0c hR hLφ hLd he3 h13 h23 in
/-- **Bessel bound of `C⁺ = srcPlus` in `srcHS` form** (PT4d-src (a)+(b)+(c)):
`∑ ‖C⁺ v_j‖² ≤ (2π)⁻³ srcHS (srcWeight τ) τ F e3` for orthonormal `v_j`, where the weight
`srcWeight τ v = 2|q̂(v)|² + 72 τ²|v|²|r̂(v)|²` does not depend on the frame. The test maps are
`Lφ = η₀ Φ`, `Ld m = η₀ ∂_m Φ` for a realisation `Φ` (`HabRealise6`) and a smooth real cut-off `η₀`;
the plane-wave cut-off `η` is arbitrary continuous compactly supported. -/
theorem besselBound_srcPlus_srcHS
    (hfin : W12SourceBound3D.srcHS (srcWeight η₀ η r V G τ) τ F e3 ≠ ⊤) :
    BesselBound (srcPlus hτ0.ne' F hη hηc he3 Lφ Ld r V G)
      (ENNReal.ofReal ((2 * π) ^ 3)⁻¹ *
        W12SourceBound3D.srcHS (srcWeight η₀ η r V G τ) τ F e3).toReal := by
  intro n v hv
  refine (besselBound_srcPlus (hτ := hτ0.ne') (he3 := he3) (r := r) (V := V) (G := G) (F := F)
    (hη := hη) (hηc := hηc) (Lφ := Lφ) (Ld := Ld) n v hv).trans ?_
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
    (lintegral_srcCol_le hτ0 hη hηc he3 h13 h23 r V G h0 h0c hR.1 hR.2.1 hLφ hLd)

theorem neg_h13 (h13 : inner ℝ F.e1 e3 = 0) : inner ℝ F.neg.e1 e3 = 0 := by
  simp [HabFrame.neg, inner_neg_left, h13]

theorem neg_h23 (h23 : inner ℝ F.e2 e3 = 0) : inner ℝ F.neg.e2 e3 = 0 := by
  simp [HabFrame.neg, inner_neg_left, h23]

include h0 h0c hR hLφ hLd he3 h13 h23 in
/-- **Bessel bound of `C⁻ = srcMinus`**: the same bound in the reflected frame `F.neg`, with the
conjugated plane-wave cut-off `conj η` (the test maps become `conjMap Lφ`, `conjMap Ld`, realised by
`conjReal Φ`). -/
theorem besselBound_srcMinus_srcHS
    (hfin : W12SourceBound3D.srcHS (srcWeight η₀ (fun x => conj (η x)) r V G τ) τ F.neg e3 ≠ ⊤) :
    BesselBound (srcMinus hτ0.ne' F hη hηc he3 Lφ Ld r V G)
      (ENNReal.ofReal ((2 * π) ^ 3)⁻¹ *
        W12SourceBound3D.srcHS (srcWeight η₀ (fun x => conj (η x)) r V G τ) τ F.neg e3).toReal := by
  have hR' := habRealise6_conj hR
  have hLφ' : ∀ ψ, conjMap Lφ ψ =ᵐ[volume] fun x => (η₀ x : ℂ) * conjReal Φ ψ x := fun ψ => by
    filter_upwards [coeFn_conjMap hLφ ψ] with x hx
    rw [hx, Complex.conj_ofReal]; rfl
  have hLd' : ∀ m ψ, conjMap (Ld m) ψ =ᵐ[volume]
      fun x => (η₀ x : ℂ) * conjRealD DΦ (unitE m) ψ x := fun m ψ => by
    filter_upwards [coeFn_conjMap (hLd m) ψ] with x hx
    rw [hx, Complex.conj_ofReal]; rfl
  intro n v hv
  refine (besselBound_srcMinus (hτ := hτ0.ne') (he3 := he3) (r := r) (V := V) (G := G) (F := F)
    (hη := hη) (hηc := hηc) (Lφ := Lφ) (Ld := Ld) n v hv).trans ?_
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
    (lintegral_srcCol_le hτ0 (W12PairingOps3D.continuous_conj_cut hη)
    (W12PairingOps3D.hasCompactSupport_conj_cut hηc) he3
      (neg_h13 F h13) (neg_h23 F h23) r V G h0 h0c hR'.1 hR'.2.1 hLφ' hLd')

end Bessel

/-! ## Joint measurability in `(τ, U)` and the `ζ ↦ -ζ` average -/

section Measurability

variable {η₀ : R3 → ℝ} {η : R3 → ℂ} (r V : Lp ℂ ∞ (volume : Measure R3))
  (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))

theorem continuous_habSym_prod (F : HabFrame) :
    Continuous fun p : ℝ × R3 => habSym p.1 F p.2 := by
  unfold habSym
  fun_prop

theorem continuous_circleFreq_prod (F : HabFrame) (e3 : R3) :
    Continuous fun p : ℝ × ℝ => circleFreq p.1 F e3 p.2 := by
  unfold circleFreq
  fun_prop

/-- Rotating the frame moves onto the integration variable: the srcHS integrand at the
rotated frame `(F.map U⁻¹, U⁻¹ e₃)` is `G ξ / |p_ζ(U ξ + k(θ))|`. -/
theorem srcHS_rot_eq (G : R3 → ℝ≥0∞) (τ : ℝ) (U : Rot) (F : HabFrame) (e3 : R3) :
    W12SourceBound3D.srcHS G τ (F.map (rotU U).symm) ((rotU U).symm e3) =
      ∫⁻ θ, (∫⁻ ξ, G ξ * (‖habSym τ F (rotU U ξ + circleFreq τ F e3 θ)‖ₑ)⁻¹)
        ∂circleMeasure := by
  unfold W12SourceBound3D.srcHS
  refine lintegral_congr fun θ => lintegral_congr fun ξ => ?_
  have hk : ξ + (rotU U).symm (circleFreq τ F e3 θ) =
      (rotU U).symm (rotU U ξ + circleFreq τ F e3 θ) := by
    rw [map_add, LinearIsometryEquiv.symm_apply_apply]
  rw [circleFreq_map, hk, habSym_map]

/-- **Joint measurability** of the source majorant in `(τ, U)`, for any weight family `G τ`
jointly measurable in `(τ, ξ)`. -/
theorem measurable_srcHS_rot {G : ℝ → R3 → ℝ≥0∞} (hG : Measurable (Function.uncurry G))
    (F : HabFrame) (e3 : R3) :
    Measurable fun p : ℝ × Rot =>
      W12SourceBound3D.srcHS (G p.1) p.1 (F.map (rotU p.2).symm) ((rotU p.2).symm e3) := by
  simp_rw [srcHS_rot_eq]
  have hU : Continuous fun q : ((ℝ × Rot) × ℝ) × R3 => rotU q.1.1.2 q.2 := by
    simp_rw [rotU_apply]
    exact (continuous_subtype_val.comp (continuous_snd.comp (continuous_fst.comp
      continuous_fst))).clm_apply continuous_snd
  have hτ : Continuous fun q : ((ℝ × Rot) × ℝ) × R3 => q.1.1.1 := by fun_prop
  have hk : Continuous fun q : ((ℝ × Rot) × ℝ) × R3 => circleFreq q.1.1.1 F e3 q.1.2 :=
    (continuous_circleFreq_prod F e3).comp (f := fun q : ((ℝ × Rot) × ℝ) × R3 =>
      (q.1.1.1, q.1.2)) (by fun_prop)
  have hc : Continuous fun q : ((ℝ × Rot) × ℝ) × R3 =>
      habSym q.1.1.1 F (rotU q.1.1.2 q.2 + circleFreq q.1.1.1 F e3 q.1.2) :=
    (continuous_habSym_prod F).comp (f := fun q : ((ℝ × Rot) × ℝ) × R3 =>
      (q.1.1.1, rotU q.1.1.2 q.2 + circleFreq q.1.1.1 F e3 q.1.2)) (hτ.prodMk (hU.add hk))
  have hm : Measurable fun q : ((ℝ × Rot) × ℝ) × R3 =>
      G q.1.1.1 q.2 * (‖habSym q.1.1.1 F (rotU q.1.1.2 q.2 + circleFreq q.1.1.1 F e3 q.1.2)‖ₑ)⁻¹ :=
    (hG.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      measurable_snd)).mul hc.measurable.eNorm.inv
  exact (hm.lintegral_prod_right' (ν := volume)).lintegral_prod_right' (ν := circleMeasure)

theorem measurable_srcWeight_prod (h0 : Continuous η₀) (hη : Continuous η)
    (hηc : HasCompactSupport η) :
    Measurable (Function.uncurry (srcWeight η₀ η r V G)) := by
  unfold Function.uncurry srcWeight
  refine (measurable_const.mul
    (((measurable_qHat V G h0 hη hηc).comp measurable_snd).eNorm.pow_const 2)).add
    ((ENNReal.measurable_ofReal.comp ((measurable_const.mul
      (measurable_fst.pow_const 2)).mul (measurable_snd.norm.pow_const 2))).mul
      (((measurable_rHat r h0 hη hηc).comp measurable_snd).eNorm.pow_const 2))

/-- The `srcPlus` majorant is jointly measurable in `(τ, U)`. -/
theorem measurable_srcHS_srcWeight_rot (h0 : Continuous η₀) (hη : Continuous η)
    (hηc : HasCompactSupport η) (F : HabFrame) (e3 : R3) :
    Measurable fun p : ℝ × Rot => W12SourceBound3D.srcHS (srcWeight η₀ η r V G p.1) p.1
      (F.map (rotU p.2).symm) ((rotU p.2).symm e3) :=
  measurable_srcHS_rot (measurable_srcWeight_prod r V G h0 hη hηc) F e3

theorem map_neg_frame (U : R3 ≃ₗᵢ[ℝ] R3) (F : HabFrame) : (F.map U).neg = F.neg.map U := by
  cases F
  simp only [HabFrame.map, HabFrame.neg, map_neg]

/-- The `srcMinus` majorant (frame `F'.neg`, cut-off `conj η`) is jointly measurable in
`(τ, U)`. -/
theorem measurable_srcHS_srcWeight_rot_neg (h0 : Continuous η₀) (hη : Continuous η)
    (hηc : HasCompactSupport η) (F : HabFrame) (e3 : R3) :
    Measurable fun p : ℝ × Rot =>
      W12SourceBound3D.srcHS (srcWeight η₀ (fun x => conj (η x)) r V G p.1) p.1
        (F.map (rotU p.2).symm).neg ((rotU p.2).symm e3) := by
  simp_rw [map_neg_frame]
  exact measurable_srcHS_srcWeight_rot r V G h0 (W12PairingOps3D.continuous_conj_cut hη)
    (W12PairingOps3D.hasCompactSupport_conj_cut hηc) F.neg e3

/-- **Averaged `srcMinus` majorant**: same bound as `avg_srcHS_srcWeight_le`, with `conj η`;
`|r̂|`, `|q̂|` are those of `conj η`. -/
theorem avg_srcHS_srcWeight_neg_le (h0 : Continuous η₀) (hη : Continuous η)
    (hηc : HasCompactSupport η) {T : ℝ} (hT : 0 < T) (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1)
    (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0) :
    avgT T (fun τ => dirAvg (fun F' e3' => W12SourceBound3D.srcHS
      (srcWeight η₀ (fun x => conj (η x)) r V G τ) τ F'.neg e3') F e3) ≤
      ENNReal.ofReal (248832 / π) *
        (2 * W12SourceBound3D.gammaW T (fun v => ‖qHat η₀ (fun x => conj (η x)) V G v‖ₑ ^ 2) +
          ENNReal.ofReal (288 * T ^ 2) * ∫⁻ v, ‖rHat η₀ (fun x => conj (η x)) r v‖ₑ ^ 2) := by
  have h : ∀ τ, dirAvg (fun F' e3' => W12SourceBound3D.srcHS
      (srcWeight η₀ (fun x => conj (η x)) r V G τ) τ F'.neg e3') F e3 =
      dirAvg (W12SourceBound3D.srcHS (srcWeight η₀ (fun x => conj (η x)) r V G τ) τ)
        F.neg e3 := fun τ => by
    unfold dirAvg
    simp_rw [map_neg_frame]
  simp_rw [h]
  exact avg_srcHS_srcWeight_le r V G h0 (W12PairingOps3D.continuous_conj_cut hη)
    (W12PairingOps3D.hasCompactSupport_conj_cut hηc) hT F.neg he3 (neg_h13 F h13)
    (neg_h23 F h23)

end Measurability

end MathlibExt.Analysis.Scattering.W12SourceFourier3D
