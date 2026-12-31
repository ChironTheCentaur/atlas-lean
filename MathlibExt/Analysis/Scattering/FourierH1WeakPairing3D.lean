/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.FreezingMultiplierCZ3D

/-!
# A Fourier-side `H¹` bound gives the weak pairing on `B_L` (rung P1b)

`FreezingMultiplierCZ3D.freezing_assembly` (4d1a) takes the frozen operator's `L² → H¹(B_L)`
bound as the hypothesis `hK`, in weak form: `K u ∈ H1Ball L (κ ‖u‖₂) (κ ‖u‖₂)`, i.e. the
pairing bound `|∫ (K u) ∂ᵥφ| ≤ κ ‖u‖₂ ‖v‖ ‖φ‖₂` for every `C¹` test `φ` supported in `B_L`.
SCAT-2b and W-A (#1692) give the bound on the Fourier side, or weakly against Schwartz tests
only. This file is the bridge (REVIEW_1679 P1b, REVIEW_1689 E3, REVIEW_1692). It is the converse
direction of `WeakDerivToFourierH1_3D`.

* `norm_inner_lineDeriv_le_of_fourier` (Schwartz step): if `∫ |ξ|² |𝓕 g|² ≤ B²` then
  `|⟨∂ᵥψ, g⟩| ≤ 2π B ‖v‖ ‖ψ‖₂` for every Schwartz `ψ` (Parseval and
  `SchwartzMap.fourier_lineDerivOp_eq`; Mathlib's `𝓕` has the phase `e^{-2πi⟨x, ξ⟩}`, hence
  the `2π`).
* `abs_integral_le_of_smooth`, `inner_lineDeriv_toL2C`: for a real `f` and a smooth compactly
  supported real `φ` (a Schwartz function via `HasCompactSupport.toSchwartzMap`), the complex
  pairing is the real integral `∫ f ∂ᵥφ`.
* `abs_integral_le_of_C1` (mollification step): the bound passes to every `C¹` compactly
  supported `φ`, through `φ_n = ρ̃_n ⋆ φ` with bumps of radius `1/(n+1)`: `φ_n → φ` and
  `∂ᵥφ_n = ρ̃_n ⋆ ∂ᵥφ → ∂ᵥφ` pointwise, uniformly bounded, supported in the `1`-thickening of
  `tsupport φ`, where `f` is integrable; dominated convergence on both sides.
* `h1Ball_of_weak`, `h1Ball_of_fourier` (headline): a real `f ∈ L²(ℝ³)` with
  `‖f‖_{L²(B_L)} ≤ A` and `∫ |ξ|² |𝓕 f|² ≤ B²` lies in `H1Ball L A (2π B)`;
  `h1Ball_of_fourier_weighted` takes SCAT-2b's weight `F² + (2π)²|ξ|²` (its `h1SobolevNormSq6`,
  Mathlib's `𝓕`) and gives `H1Ball L A B`, with no loss of `2π`.
* `hK_of_fourier`, `hK_of_weak`: the hypothesis `hK` of `freezing_assembly` verbatim, from a
  bounded `K` with Fourier bound `κ ‖u‖₂ / 2π` (`FourierH1Le`), or with a weak bound against
  Schwartz tests (`WeakH1Le`, the form of #1692's `frozenEntry_l2_h1`).
* `exists_fourierH1Le_ne_zero`, `fourierH1Le_of_smooth`: non-vacuity, every smooth compactly
  supported real function (a bump with value `1` at `0`) has a finite Fourier `H¹` bound.

## Scope

Real scalar `f` only, as `H1Ball` is; the `ℂ⁶`/`6 × 6` entries go through the entrywise
reduction `freezing_assembly_entries` (real and imaginary part of each entry). The test `φ` only
needs compact support here; `H1Ball` asks for support in `B_L`. SCAT-2b's `h1SobolevNormSq6` uses
Mathlib's `𝓕` with weight `F² + (2π)²|ξ|²` (REVIEW_1698), so `h1Ball_of_fourier_weighted` matches
it with no loss. Not done here (4f): SCAT-2b's bound is for Schwartz `u` with the pointwise `𝓕`,
while `FourierH1Le` uses `𝓕` on `L²` (agreement on `L¹ ∩ L²` plus density in `u` is needed; the
route through `hK_of_weak` and #1692's weak bound avoids it), and the move to #1683's weighted
`L2F`. Mathematics classical (Plancherel, mollification); no novelty claimed.

-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.FourierH1WeakPairing3D

open MeasureTheory Real SchwartzMap LineDeriv Set Filter Topology Metric
open scoped ComplexInnerProductSpace FourierTransform ComplexConjugate ContDiff Convolution
open MathlibExt.Analysis.Scattering.FreezingMultiplierCZ3D (H1Ball)

/-- Euclidean `ℝ³`. -/
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- `L²(ℝ³; ℂ)`. -/
local notation "L2" => Lp (α := E3) ℂ 2

/-- The Fourier transform on `L²(ℝ³)`. -/
local notation "𝓕₂" => Lp.fourierTransformₗᵢ E3 ℂ

/-! ### The Schwartz step: Parseval -/

/-- The `L²` Fourier transform, as a named function (so that statements stay cheap to
elaborate). -/
def fourierL2 (g : L2) : L2 := 𝓕₂ g

theorem norm_sq_L2 (f : L2) : ‖f‖ ^ 2 = ∫ ξ, ‖f ξ‖ ^ 2 := by
  have e : ⟪f, f⟫ = ((∫ ξ, ‖f ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
    congr 1; funext ξ; rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f ξ)]; push_cast; rfl
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), e]; exact RCLike.ofReal_re _

/-- `⟨ξ, v⟩ G` is in `L²` once `|ξ|² |G|²` is integrable. -/
theorem memLp_inner_mul (G : L2) (v : E3)
    (hI : Integrable fun ξ : E3 => ‖ξ‖ ^ 2 * ‖G ξ‖ ^ 2) :
    MemLp (fun ξ : E3 => (inner ℝ ξ v : ℂ) * G ξ) 2 := by
  have hm : AEStronglyMeasurable (fun ξ : E3 => (inner ℝ ξ v : ℂ) * G ξ) volume :=
    ((by fun_prop : Continuous fun ξ : E3 => (inner ℝ ξ v : ℂ)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable G)
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine (hI.const_mul (‖v‖ ^ 2)).mono' (hm.norm.pow 2) (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]
  have h1 : inner ℝ ξ v ^ 2 ≤ (‖ξ‖ * ‖v‖) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ξ v) 2
  nlinarith [sq_nonneg ‖G ξ‖, sq_nonneg (‖ξ‖ * ‖v‖)]

/-- **Schwartz tests.** If `∫ |ξ|² |𝓕 g|² ≤ B²`, then `|⟨∂ᵥ ψ, g⟩| ≤ 2π B ‖v‖ ‖ψ‖₂` for every
Schwartz `ψ` (Parseval and `𝓕 (∂ᵥ ψ) = 2πi ⟨ξ, v⟩ 𝓕 ψ`; Mathlib's `𝓕` has the phase
`e^{-2πi⟨x, ξ⟩}`). -/
theorem norm_inner_lineDeriv_le_of_fourier (g : L2) {B : ℝ} (hB0 : 0 ≤ B)
    (hI : Integrable fun ξ : E3 => ‖ξ‖ ^ 2 * ‖fourierL2 g ξ‖ ^ 2)
    (hB : ∫ ξ, ‖ξ‖ ^ 2 * ‖fourierL2 g ξ‖ ^ 2 ≤ B ^ 2) (v : E3) (ψ : 𝓢(E3, ℂ)) :
    ‖⟪(∂_{v} ψ).toLp 2, g⟫‖ ≤ 2 * π * B * ‖v‖ * ‖ψ.toLp 2‖ := by
  set G : L2 := fourierL2 g with hG
  have hmem := memLp_inner_mul G v hI
  set H : L2 := hmem.toLp _ with hH
  have hv : (fun ξ : E3 => inner ℝ ξ v).HasTemperateGrowth :=
    Function.hasTemperateGrowth_inner_left v
  -- moving `⟨ξ, v⟩` across the inner product
  have e2 : ⟪(smulLeftCLM ℂ (fun ξ => inner ℝ ξ v) (𝓕 ψ)).toLp 2, G⟫ = ⟪(𝓕 ψ).toLp 2, H⟫ := by
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(smulLeftCLM ℂ (fun ξ => inner ℝ ξ v) (𝓕 ψ)).coeFn_toLp 2 volume,
      (𝓕 ψ).coeFn_toLp 2 volume, hmem.coeFn_toLp] with ξ h1 h2 h3
    rw [h1, h2, h3, smulLeftCLM_apply_apply hv]
    simp only [inner, Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  -- the `L²` norm of `H`
  have hHn : ‖H‖ ≤ ‖v‖ * B := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_sq_L2 H, mul_pow]
    calc ∫ ξ, ‖H ξ‖ ^ 2 = ∫ ξ, inner ℝ ξ v ^ 2 * ‖G ξ‖ ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [hmem.coeFn_toLp] with ξ h
          rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      _ ≤ ∫ ξ, ‖v‖ ^ 2 * (‖ξ‖ ^ 2 * ‖G ξ‖ ^ 2) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun ξ => by positivity)
            (hI.const_mul _) (Eventually.of_forall fun ξ => ?_)
          have h1 : inner ℝ ξ v ^ 2 ≤ (‖ξ‖ * ‖v‖) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ξ v) 2
          simp only
          nlinarith [sq_nonneg ‖G ξ‖, sq_nonneg (‖ξ‖ * ‖v‖)]
      _ ≤ ‖v‖ ^ 2 * B ^ 2 := by
          rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hB (by positivity)
  have e0 : (𝓕₂ ((∂_{v} ψ).toLp 2) : L2) = (𝓕 (∂_{v} ψ)).toLp 2 :=
    SchwartzMap.toLp_fourier_eq _
  have es : ∀ (c : ℂ) (f : 𝓢(E3, ℂ)), (c • f).toLp 2 = c • f.toLp 2 := fun c f => by
    have := (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure E3)).map_smul c f
    rwa [SchwartzMap.toLpCLM_apply, SchwartzMap.toLpCLM_apply] at this
  have hGg : (𝓕₂ g : L2) = G := rfl
  rw [← (𝓕₂).inner_map_map]
  rw [e0]
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  rw [es, inner_smul_left]
  rw [hGg, e2, norm_mul]
  have e : ‖(starRingEnd ℂ) (2 * π * Complex.I)‖ = 2 * π := by
    rw [RCLike.norm_conj, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos pi_pos]; norm_num
  rw [e]
  have h1 := norm_inner_le_norm (𝕜 := ℂ) ((𝓕 ψ).toLp 2) H
  rw [SchwartzMap.norm_fourier_toL2_eq ψ] at h1
  have h2 : ‖⟪(𝓕 ψ).toLp 2, H⟫‖ ≤ ‖ψ.toLp 2‖ * (‖v‖ * B) :=
    h1.trans (mul_le_mul_of_nonneg_left hHn (norm_nonneg _))
  have hπ := pi_pos
  calc 2 * π * ‖⟪(𝓕 ψ).toLp 2, H⟫‖ ≤ 2 * π * (‖ψ.toLp 2‖ * (‖v‖ * B)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 * π * B * ‖v‖ * ‖ψ.toLp 2‖ := by ring

/-! ### Real smooth tests -/

/-- The complexification of a real `L²` function, as an element of `L²(ℝ³; ℂ)`. -/
def toL2C {f : E3 → ℝ} (hf : MemLp f 2) : L2 := (hf.ofReal (K := ℂ)).toLp _

/-- A smooth compactly supported real `φ`, as a complex Schwartz function. -/
def schwartzOfReal {φ : E3 → ℝ} (hc : HasCompactSupport φ) (hs : ContDiff ℝ ∞ φ) :
    𝓢(E3, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun x => (φ x : ℂ)) (hc.comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp hs)

theorem schwartzOfReal_apply {φ : E3 → ℝ} (hc : HasCompactSupport φ) (hs : ContDiff ℝ ∞ φ)
    (x : E3) : schwartzOfReal hc hs x = (φ x : ℂ) := rfl

theorem lineDeriv_schwartzOfReal {φ : E3 → ℝ} (hc : HasCompactSupport φ) (hs : ContDiff ℝ ∞ φ)
    (v x : E3) : (∂_{v} (schwartzOfReal hc hs)) x = (fderiv ℝ φ x v : ℂ) := by
  have hd : DifferentiableAt ℝ φ x := (hs.differentiable (by simp)).differentiableAt
  have h : HasFDerivAt (fun y => (φ y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ φ x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hd.hasFDerivAt
  rw [SchwartzMap.lineDerivOp_apply]
  change lineDeriv ℝ (fun y => (φ y : ℂ)) x v = _
  rw [h.differentiableAt.lineDeriv_eq_fderiv, h.fderiv]
  rfl

/-- The `L²` pairing of `∂ᵥ ↑φ` with `↑f` is the real integral `∫ f ∂ᵥφ`. -/
theorem inner_lineDeriv_toL2C {f : E3 → ℝ} (hf : MemLp f 2) {φ : E3 → ℝ}
    (hc : HasCompactSupport φ) (hs : ContDiff ℝ ∞ φ) (v : E3) :
    ⟪(∂_{v} (schwartzOfReal hc hs)).toLp 2, toL2C hf⟫ =
      ((∫ x, f x * fderiv ℝ φ x v : ℝ) : ℂ) := by
  rw [MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [(∂_{v} (schwartzOfReal hc hs)).coeFn_toLp 2 volume,
    (hf.ofReal (K := ℂ)).coeFn_toLp] with x h1 h2
  rw [toL2C, h1, h2, lineDeriv_schwartzOfReal]
  simp only [inner, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  simp only [Complex.coe_algebraMap]

/-- The `L²` norm of `↑φ` is `√(∫ φ²)`. -/
theorem norm_toLp_schwartzOfReal {φ : E3 → ℝ} (hc : HasCompactSupport φ) (hs : ContDiff ℝ ∞ φ) :
    ‖(schwartzOfReal hc hs).toLp 2‖ = √(∫ x, φ x ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_L2]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [(schwartzOfReal hc hs).coeFn_toLp 2 volume] with x h
  rw [h, schwartzOfReal_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **Smooth compactly supported tests.** A weak bound against Schwartz tests gives the real
pairing bound `|∫ f ∂ᵥφ| ≤ C √(∫ φ²)` for smooth compactly supported real `φ`. -/
theorem abs_integral_le_of_smooth {f : E3 → ℝ} (hf : MemLp f 2) {v : E3} {C : ℝ}
    (hW : ∀ ψ : 𝓢(E3, ℂ), ‖⟪(∂_{v} ψ).toLp 2, toL2C hf⟫‖ ≤ C * ‖ψ.toLp 2‖)
    {φ : E3 → ℝ} (hc : HasCompactSupport φ) (hs : ContDiff ℝ ∞ φ) :
    |∫ x, f x * fderiv ℝ φ x v| ≤ C * √(∫ x, φ x ^ 2) := by
  have h := hW (schwartzOfReal hc hs)
  rwa [inner_lineDeriv_toL2C hf hc hs v, Complex.norm_real, Real.norm_eq_abs,
    norm_toLp_schwartzOfReal] at h

/-! ### Mollification: `C¹` tests -/

/-- The bump of outer radius `1 / (n + 1)` (inner radius `1 / (n + 2)`). -/
def bumpSeq (n : ℕ) : ContDiffBump (0 : E3) :=
  ⟨1 / ((n : ℝ) + 2), 1 / ((n : ℝ) + 1), by positivity, by
    gcongr; linarith⟩

theorem bumpSeq_rOut (n : ℕ) : (bumpSeq n).rOut = 1 / ((n : ℝ) + 1) := rfl

theorem bumpSeq_rOut_le_one (n : ℕ) : (bumpSeq n).rOut ≤ 1 := by
  rw [bumpSeq_rOut, div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

theorem tendsto_bumpSeq_rOut : Tendsto (fun n => (bumpSeq n).rOut) atTop (𝓝 0) := by
  simp only [bumpSeq_rOut]; exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- The mollified test `φ_n = ρ̃_n ⋆ φ`. -/
def mollSeq (φ : E3 → ℝ) (n : ℕ) : E3 → ℝ :=
  convolution ((bumpSeq n).normed volume) φ (ContinuousLinearMap.lsmul ℝ ℝ) volume

variable {φ : E3 → ℝ}

theorem contDiff_mollSeq (hφ : Continuous φ) (n : ℕ) : ContDiff ℝ ∞ (mollSeq φ n) :=
  (bumpSeq n).hasCompactSupport_normed.contDiff_convolution_left _ (bumpSeq n).contDiff_normed
    hφ.locallyIntegrable

theorem hasCompactSupport_mollSeq (hc : HasCompactSupport φ) (n : ℕ) :
    HasCompactSupport (mollSeq φ n) :=
  (bumpSeq n).hasCompactSupport_normed.convolution _ hc

theorem tsupport_mollSeq_subset (n : ℕ) :
    tsupport (mollSeq φ n) ⊆ cthickening 1 (tsupport φ) := by
  refine closure_minimal ?_ isClosed_cthickening
  refine (support_convolution_subset (L := ContinuousLinearMap.lsmul ℝ ℝ)).trans ?_
  rw [(bumpSeq n).support_normed_eq, ball_add_zero]
  exact (thickening_subset_of_subset _ (subset_tsupport φ)).trans
    ((thickening_subset_cthickening _ _).trans (cthickening_mono (bumpSeq_rOut_le_one n) _))

theorem fderiv_mollSeq (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (n : ℕ) (x : E3) :
    fderiv ℝ (mollSeq φ n) x =
      convolution ((bumpSeq n).normed volume) (fderiv ℝ φ) (ContinuousLinearMap.lsmul ℝ ℝ)
        volume x := by
  rw [show mollSeq φ n = convolution ((bumpSeq n).normed volume) φ
    (ContinuousLinearMap.lsmul ℝ ℝ) volume from rfl,
    (hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (bumpSeq n).integrable_normed.locallyIntegrable hφ x).fderiv]
  simp only [convolution_def]
  congr 1

/-- Off the `1`-thickening of the support, the mollified tests and their derivatives vanish. -/
theorem mollSeq_eq_zero (n : ℕ) {x : E3} (hx : x ∉ cthickening 1 (tsupport φ)) :
    mollSeq φ n x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_mollSeq_subset n h)

theorem fderiv_mollSeq_eq_zero (n : ℕ) {x : E3} (hx : x ∉ cthickening 1 (tsupport φ)) :
    fderiv ℝ (mollSeq φ n) x = 0 := by
  by_contra h
  exact hx (tsupport_mollSeq_subset n (support_fderiv_subset ℝ h))

/-- **`C¹` tests from smooth tests.** A pairing bound `|∫ f ∂ᵥϕ| ≤ C √(∫ ϕ²)` for smooth
compactly supported real `ϕ` passes to every `C¹` real `φ` with compact support: pass to the limit
in the mollified tests `φ_n = ρ̃_n ⋆ φ` (dominated convergence on the compact `1`-thickening of
`tsupport φ`, where `f` is integrable). -/
theorem abs_integral_le_of_C1_of_smooth {f : E3 → ℝ} (hf : MemLp f 2) {v : E3} {C : ℝ}
    (hS : ∀ ϕ : E3 → ℝ, HasCompactSupport ϕ → ContDiff ℝ ∞ ϕ →
      |∫ x, f x * fderiv ℝ ϕ x v| ≤ C * √(∫ x, ϕ x ^ 2))
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    |∫ x, f x * fderiv ℝ φ x v| ≤ C * √(∫ x, φ x ^ 2) := by
  set K := cthickening 1 (tsupport φ) with hKdef
  have hK : IsCompact K := hc.isCompact.cthickening
  have hKm : MeasurableSet K := isClosed_cthickening.measurableSet
  have hφc : Continuous φ := hφ.continuous
  have hdc : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ := hφc.bounded_above_of_compact_support hc
  obtain ⟨D, hD⟩ := hdc.bounded_above_of_compact_support (hc.fderiv (𝕜 := ℝ))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  -- uniform bounds on the mollified tests
  have hbφ : ∀ n x, |mollSeq φ n x| ≤ 3 * M := by
    intro n x
    have h := (bumpSeq n).dist_normed_convolution_le (μ := volume) (x₀ := x) (ε := 2 * M)
      hφc.aestronglyMeasurable fun y _ => (dist_le_norm_add_norm _ _).trans (by
        linarith [hM y, hM x])
    have h2 := (abs_sub_abs_le_abs_sub (mollSeq φ n x) (φ x)).trans
      (le_of_eq_of_le (Real.dist_eq _ _).symm h)
    have := hM x; rw [Real.norm_eq_abs] at this
    linarith
  have hbd : ∀ n x, ‖fderiv ℝ (mollSeq φ n) x‖ ≤ 3 * D := by
    intro n x
    rw [fderiv_mollSeq hφ hc n x]
    have h := (bumpSeq n).dist_normed_convolution_le (μ := volume) (x₀ := x) (ε := 2 * D)
      hdc.aestronglyMeasurable fun y _ => (dist_le_norm_add_norm _ _).trans (by
        linarith [hD y, hD x])
    have h2 := (norm_sub_norm_le _ _).trans (le_of_eq_of_le (dist_eq_norm _ _).symm h)
    linarith [hD x]
  -- pointwise convergence
  have hlimφ : ∀ x, Tendsto (fun n => mollSeq φ n x) atTop (𝓝 (φ x)) := fun x =>
    ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) tendsto_bumpSeq_rOut hφc x
  have hlimd : ∀ x, Tendsto (fun n => fderiv ℝ (mollSeq φ n) x v) atTop
      (𝓝 (fderiv ℝ φ x v)) := by
    intro x
    have h := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
      tendsto_bumpSeq_rOut hdc x
    simp_rw [fderiv_mollSeq hφ hc]
    exact ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto _).comp h
  -- integrability of `f` on `K`
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hfK : IntegrableOn f K := (hf.restrict K).integrable one_le_two
  -- left side
  have hL : Tendsto (fun n => ∫ x, f x * fderiv ℝ (mollSeq φ n) x v) atTop
      (𝓝 (∫ x, f x * fderiv ℝ φ x v)) := by
    refine tendsto_integral_of_dominated_convergence
      (K.indicator fun x => |f x| * (3 * D * ‖v‖)) (fun n => ?_) ?_ (fun n => ?_)
      (Eventually.of_forall fun x => (tendsto_const_nhds (x := f x)).mul (hlimd x))
    · exact hf.aestronglyMeasurable.mul
        ((((contDiff_mollSeq hφc n).continuous_fderiv (by simp)).clm_apply
          continuous_const).aestronglyMeasurable)
    · exact (integrable_indicator_iff hKm).2 (hfK.norm.mul_const _)
    · refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact ((fderiv ℝ (mollSeq φ n) x).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hbd n x) (norm_nonneg _)) |>.trans_eq' (by
            rw [Real.norm_eq_abs])
      · rw [indicator_of_notMem hx, fderiv_mollSeq_eq_zero n hx]; simp
  -- right side
  have hR : Tendsto (fun n => ∫ x, mollSeq φ n x ^ 2) atTop (𝓝 (∫ x, φ x ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence (K.indicator fun _ => (3 * M) ^ 2)
      (fun n => ((contDiff_mollSeq hφc n).continuous.pow 2).aestronglyMeasurable) ?_
      (fun n => ?_) (Eventually.of_forall fun x => (hlimφ x).pow 2)
    · exact (integrable_indicator_iff hKm).2 (integrableOn_const hK.measure_lt_top.ne)
    · refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbφ n x) 2
      · rw [indicator_of_notMem hx, mollSeq_eq_zero n hx]; simp
  refine le_of_tendsto_of_tendsto' (continuous_abs.tendsto _ |>.comp hL)
    ((hR.sqrt).const_mul C) fun n => ?_
  exact hS _ (hasCompactSupport_mollSeq hc n) (contDiff_mollSeq hφc n)

/-- **`C¹` tests.** A weak bound against Schwartz tests gives the real pairing bound
`|∫ f ∂ᵥφ| ≤ C √(∫ φ²)` for every `C¹` real `φ` with compact support. -/
theorem abs_integral_le_of_C1 {f : E3 → ℝ} (hf : MemLp f 2) {v : E3} {C : ℝ}
    (hW : ∀ ψ : 𝓢(E3, ℂ), ‖⟪(∂_{v} ψ).toLp 2, toL2C hf⟫‖ ≤ C * ‖ψ.toLp 2‖)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    |∫ x, f x * fderiv ℝ φ x v| ≤ C * √(∫ x, φ x ^ 2) :=
  abs_integral_le_of_C1_of_smooth hf (fun _ hc' hs' => abs_integral_le_of_smooth hf hW hc' hs')
    hφ hc

/-! ### `H1Ball` -/

/-- A test function supported in `B_L` has compact support. -/
theorem hasCompactSupport_of_tsupport_subset_ball {L : ℝ} {φ : E3 → ℝ}
    (h : tsupport φ ⊆ Metric.ball (0 : E3) L) : HasCompactSupport φ :=
  (isCompact_closedBall (0 : E3) L).of_isClosed_subset (isClosed_tsupport φ)
    (h.trans ball_subset_closedBall)

/-- **Weak bound to `H1Ball`.** If `f ∈ L²(ℝ³)` is real, `‖f‖_{L²(B_L)} ≤ A`, and
`|⟨∂ᵥψ, f⟩| ≤ B ‖v‖ ‖ψ‖₂` for every complex Schwartz `ψ` and every `v`, then `f ∈ H1Ball L A B`:
the pairing bound holds for every `C¹` test supported in `B_L`. -/
theorem h1Ball_of_weak {L A B : ℝ} {f : E3 → ℝ} (hf : MemLp f 2)
    (hA : √(∫ x in Metric.ball (0 : E3) L, f x ^ 2) ≤ A)
    (hW : ∀ (v : E3) (ψ : 𝓢(E3, ℂ)),
      ‖⟪(∂_{v} ψ).toLp 2, toL2C hf⟫‖ ≤ B * ‖v‖ * ‖ψ.toLp 2‖) :
    H1Ball L A B f :=
  ⟨hf.restrict _, hA, fun _ hφ hsupp v =>
    abs_integral_le_of_C1 hf (hW v) hφ (hasCompactSupport_of_tsupport_subset_ball hsupp)⟩

/-- **Headline (P1b): a Fourier `H¹` bound gives `H1Ball`.** If `f ∈ L²(ℝ³)` is real with
`‖f‖_{L²(B_L)} ≤ A` and `∫ |ξ|² |𝓕 f|² ≤ B²` (Mathlib's `𝓕`, phase `e^{-2πi⟨x, ξ⟩}`), then
`f ∈ H1Ball L A (2π B)`. -/
theorem h1Ball_of_fourier {L A B : ℝ} {f : E3 → ℝ} (hf : MemLp f 2) (hB0 : 0 ≤ B)
    (hA : √(∫ x in Metric.ball (0 : E3) L, f x ^ 2) ≤ A)
    (hI : Integrable fun ξ : E3 => ‖ξ‖ ^ 2 * ‖fourierL2 (toL2C hf) ξ‖ ^ 2)
    (hB : ∫ ξ, ‖ξ‖ ^ 2 * ‖fourierL2 (toL2C hf) ξ‖ ^ 2 ≤ B ^ 2) :
    H1Ball L A (2 * π * B) f :=
  h1Ball_of_weak hf hA fun v ψ => norm_inner_lineDeriv_le_of_fourier _ hB0 hI hB v ψ

/-- The weighted Fourier norm `∫ (F² + (2π)²|ξ|²) |G|²` (the weight of SCAT-2b's
`h1SobolevNormSq6`, in Mathlib's frequency variable `ξ`) controls `(2π)² ∫ |ξ|² |G|²`. -/
theorem integral_sq_le_weighted (G : L2) (F : ℝ)
    (hIw : Integrable fun ξ : E3 => (F ^ 2 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) * ‖G ξ‖ ^ 2) :
    (Integrable fun ξ : E3 => ‖ξ‖ ^ 2 * ‖G ξ‖ ^ 2) ∧
      (2 * π) ^ 2 * ∫ ξ, ‖ξ‖ ^ 2 * ‖G ξ‖ ^ 2 ≤
        ∫ ξ, (F ^ 2 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) * ‖G ξ‖ ^ 2 := by
  have hπ : (1 : ℝ) ≤ (2 * π) ^ 2 := by nlinarith [pi_gt_three]
  have hle : ∀ ξ : E3, (2 * π) ^ 2 * (‖ξ‖ ^ 2 * ‖G ξ‖ ^ 2) ≤
      (F ^ 2 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) * ‖G ξ‖ ^ 2 := fun ξ => by
    nlinarith [sq_nonneg F, sq_nonneg ‖G ξ‖, mul_nonneg (sq_nonneg F) (sq_nonneg ‖G ξ‖)]
  have hm : AEStronglyMeasurable (fun ξ : E3 => ‖ξ‖ ^ 2 * ‖G ξ‖ ^ 2) volume :=
    ((by fun_prop : Continuous fun ξ : E3 => ‖ξ‖ ^ 2).aestronglyMeasurable).mul
      ((Lp.aestronglyMeasurable G).norm.pow 2)
  have hI : Integrable fun ξ : E3 => ‖ξ‖ ^ 2 * ‖G ξ‖ ^ 2 :=
    hIw.mono' hm (Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have := hle ξ
      nlinarith [mul_nonneg (sq_nonneg ‖ξ‖) (sq_nonneg ‖G ξ‖)])
  refine ⟨hI, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono (hI.const_mul _) hIw hle

/-- **Weighted form, SCAT-2b's normalisation.** With the weight `F² + (2π)²|ξ|²` of SCAT-2b's
`h1SobolevNormSq6` (Mathlib's `𝓕`, frequency `ξ`, so `ζ = 2πξ`): if
`∫ (F² + (2π)²|ξ|²) |𝓕 f|² ≤ B²`, then `f ∈ H1Ball L A B`, with no loss of `2π`. -/
theorem h1Ball_of_fourier_weighted {L A B F : ℝ} {f : E3 → ℝ} (hf : MemLp f 2) (hB0 : 0 ≤ B)
    (hA : √(∫ x in Metric.ball (0 : E3) L, f x ^ 2) ≤ A)
    (hIw : Integrable fun ξ : E3 =>
      (F ^ 2 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) * ‖fourierL2 (toL2C hf) ξ‖ ^ 2)
    (hB : ∫ ξ, (F ^ 2 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) * ‖fourierL2 (toL2C hf) ξ‖ ^ 2 ≤ B ^ 2) :
    H1Ball L A B f := by
  have h := integral_sq_le_weighted (fourierL2 (toL2C hf)) F hIw
  have hπ : 0 < 2 * π := by positivity
  have hB' : ∫ ξ, ‖ξ‖ ^ 2 * ‖fourierL2 (toL2C hf) ξ‖ ^ 2 ≤ (B / (2 * π)) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity), mul_comm]
    exact h.2.trans hB
  have := h1Ball_of_fourier (L := L) hf (div_nonneg hB0 hπ.le) hA h.1 hB'
  rwa [mul_div_cancel₀ _ hπ.ne'] at this

/-- The `L²(B_L)` norm is at most the `L²(ℝ³)` norm. -/
theorem sqrt_setIntegral_ball_le {L : ℝ} {f : E3 → ℝ} (hf : MemLp f 2) :
    √(∫ x in Metric.ball (0 : E3) L, f x ^ 2) ≤ √(∫ x, f x ^ 2) :=
  Real.sqrt_le_sqrt (setIntegral_le_integral hf.integrable_sq
    (Eventually.of_forall fun x => sq_nonneg (f x)))

/-- `f` is a real `L²(ℝ³)` function with Fourier `H¹` seminorm at most `B`:
`∫ |ξ|² |𝓕 f|² ≤ B²` (Mathlib's `𝓕`). -/
def FourierH1Le (f : E3 → ℝ) (B : ℝ) : Prop :=
  ∃ hf : MemLp f 2, (Integrable fun ξ : E3 => ‖ξ‖ ^ 2 * ‖fourierL2 (toL2C hf) ξ‖ ^ 2) ∧
    ∫ ξ, ‖ξ‖ ^ 2 * ‖fourierL2 (toL2C hf) ξ‖ ^ 2 ≤ B ^ 2

/-- `f` is a real `L²(ℝ³)` function whose weak derivatives are bounded by `B` against complex
Schwartz tests: `|⟨∂ᵥψ, f⟩| ≤ B ‖v‖ ‖ψ‖₂`. -/
def WeakH1Le (f : E3 → ℝ) (B : ℝ) : Prop :=
  ∃ hf : MemLp f 2, ∀ (v : E3) (ψ : 𝓢(E3, ℂ)),
    ‖⟪(∂_{v} ψ).toLp 2, toL2C hf⟫‖ ≤ B * ‖v‖ * ‖ψ.toLp 2‖

theorem weakH1Le_of_fourierH1Le {f : E3 → ℝ} {B : ℝ} (hB0 : 0 ≤ B) (h : FourierH1Le f B) :
    WeakH1Le f (2 * π * B) :=
  let ⟨hf, hI, hB⟩ := h
  ⟨hf, fun v ψ => norm_inner_lineDeriv_le_of_fourier _ hB0 hI hB v ψ⟩

/-- **Discharging `hK` from weak bounds** (the form in which W-A, #1692, states its per-entry
bound): if `‖K u‖₂ ≤ κ ‖u‖₂` and `|⟨∂ᵥψ, K u⟩| ≤ κ ‖u‖₂ ‖v‖ ‖ψ‖₂` for complex Schwartz `ψ`,
then `K u ∈ H1Ball L (κ ‖u‖₂) (κ ‖u‖₂)` for every `u ∈ L²`: the hypothesis `hK` of
`freezing_assembly` (4d1a) verbatim. -/
theorem hK_of_weak {L κ : ℝ} {K : (E3 → ℝ) → E3 → ℝ}
    (hK0 : ∀ u : E3 → ℝ, MemLp u 2 → √(∫ x, K u x ^ 2) ≤ κ * √(∫ x, u x ^ 2))
    (hKW : ∀ u : E3 → ℝ, MemLp u 2 → WeakH1Le (K u) (κ * √(∫ x, u x ^ 2))) :
    ∀ u : E3 → ℝ, MemLp u 2 →
      H1Ball L (κ * √(∫ x, u x ^ 2)) (κ * √(∫ x, u x ^ 2)) (K u) := fun u hu =>
  let ⟨hf, hW⟩ := hKW u hu
  h1Ball_of_weak hf ((sqrt_setIntegral_ball_le hf).trans (hK0 u hu)) hW

/-- **Discharging `hK` of `freezing_assembly` (4d1a) from Fourier bounds.** If
`‖K u‖₂ ≤ κ ‖u‖₂` and `∫ |ξ|² |𝓕 (K u)|² ≤ (κ ‖u‖₂ / 2π)²`, then
`K u ∈ H1Ball L (κ ‖u‖₂) (κ ‖u‖₂)` for every `u ∈ L²`. -/
theorem hK_of_fourier {L κ : ℝ} (hκ : 0 ≤ κ) {K : (E3 → ℝ) → E3 → ℝ}
    (hK0 : ∀ u : E3 → ℝ, MemLp u 2 → √(∫ x, K u x ^ 2) ≤ κ * √(∫ x, u x ^ 2))
    (hKF : ∀ u : E3 → ℝ, MemLp u 2 → FourierH1Le (K u) (κ * √(∫ x, u x ^ 2) / (2 * π))) :
    ∀ u : E3 → ℝ, MemLp u 2 →
      H1Ball L (κ * √(∫ x, u x ^ 2)) (κ * √(∫ x, u x ^ 2)) (K u) :=
  hK_of_weak hK0 fun u hu => by
    have h := weakH1Le_of_fourierH1Le (by positivity) (hKF u hu)
    have hπ := pi_pos.ne'
    rwa [mul_div_cancel₀ _ (by positivity)] at h

/-! ### Non-vacuity -/

/-- The witness bump: `1` on the unit ball, `0` outside radius `2`. -/
def bump0 : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, one_lt_two⟩

theorem memLp_bump0 : MemLp (bump0 : E3 → ℝ) 2 :=
  bump0.continuous.memLp_of_hasCompactSupport bump0.hasCompactSupport

/-- `toL2C` of a smooth compactly supported real function is its Schwartz class. -/
theorem toL2C_eq_toLp {f : E3 → ℝ} (hf : MemLp f 2) (hc : HasCompactSupport f)
    (hs : ContDiff ℝ ∞ f) : toL2C hf = (schwartzOfReal hc hs).toLp 2 := by
  refine Lp.ext ?_
  filter_upwards [(hf.ofReal (K := ℂ)).coeFn_toLp, (schwartzOfReal hc hs).coeFn_toLp 2 volume]
    with x h1 h2
  rw [toL2C, h1, h2, schwartzOfReal_apply]
  rfl

/-- **Fourier `H¹` bounds of smooth compactly supported functions.** Every smooth compactly
supported real `f` satisfies `FourierH1Le f B` with `B² = ∫ |ξ|² |𝓕 f|²` finite. -/
theorem fourierH1Le_of_smooth {f : E3 → ℝ} (hc : HasCompactSupport f) (hs : ContDiff ℝ ∞ f) :
    ∃ B, 0 ≤ B ∧ FourierH1Le f B := by
  have hf : MemLp f 2 := hs.continuous.memLp_of_hasCompactSupport hc
  set ψ := schwartzOfReal hc hs
  have hae : (fun ξ : E3 => ‖ξ‖ ^ 2 * ‖fourierL2 (toL2C hf) ξ‖ ^ 2) =ᵐ[volume]
      fun ξ => ‖ξ‖ ^ 2 * ‖(𝓕 ψ) ξ‖ ^ 2 := by
    have e : fourierL2 (toL2C hf) = (𝓕 ψ).toLp 2 := by
      rw [fourierL2, toL2C_eq_toLp hf hc hs]; exact SchwartzMap.toLp_fourier_eq _
    filter_upwards [(𝓕 ψ).coeFn_toLp 2 volume] with ξ h
    rw [e, h]
  set S := (SchwartzMap.seminorm ℝ 0 0) (𝓕 ψ)
  have hI : Integrable fun ξ : E3 => ‖ξ‖ ^ 2 * ‖(𝓕 ψ) ξ‖ ^ 2 := by
    refine (((𝓕 ψ).integrable_pow_mul volume 2).const_mul S).mono'
      (((by fun_prop : Continuous fun ξ : E3 => ‖ξ‖ ^ 2).mul
        ((𝓕 ψ).continuous.norm.pow 2)).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 := SchwartzMap.norm_le_seminorm ℝ (𝓕 ψ) ξ
    calc ‖ξ‖ ^ 2 * ‖(𝓕 ψ) ξ‖ ^ 2 = ‖(𝓕 ψ) ξ‖ * (‖ξ‖ ^ 2 * ‖(𝓕 ψ) ξ‖) := by ring
      _ ≤ S * (‖ξ‖ ^ 2 * ‖(𝓕 ψ) ξ‖) := mul_le_mul_of_nonneg_right h1 (by positivity)
  refine ⟨√(∫ ξ, ‖ξ‖ ^ 2 * ‖fourierL2 (toL2C hf) ξ‖ ^ 2), Real.sqrt_nonneg _, hf,
    hI.congr hae.symm, ?_⟩
  rw [Real.sq_sqrt (integral_nonneg fun ξ => by positivity)]

/-- **The hypotheses of the headline are met by a nonzero function**: the bump `bump0`
(`= 1` at the origin) has a finite Fourier `H¹` bound, so `h1Ball_of_fourier` applies to it. -/
theorem exists_fourierH1Le_ne_zero :
    ∃ f : E3 → ℝ, f 0 = 1 ∧ ∃ B, 0 ≤ B ∧ FourierH1Le f B :=
  ⟨bump0, bump0.one_of_mem_closedBall (by simp [bump0]),
    fourierH1Le_of_smooth bump0.hasCompactSupport bump0.contDiff⟩

end MathlibExt.Analysis.Scattering.FourierH1WeakPairing3D
