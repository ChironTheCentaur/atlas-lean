/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanBrownCGO3D
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The Hilbert spaces `Ẋ^{1/2}_ζ`, `X^{1/2}_ζ` and `Δ_ζ⁻¹` (AH93, CGO rung 1)

Haberman's CGO solutions (B. Haberman, *Uniqueness in Calderón's problem for conductivities with
unbounded gradient*, Forum Math. Sigma **3** (2015) e2, arXiv:1410.2201, Section 7) are built by
the contraction principle in the completion of `Ẋ^{1/2}_ζ`, using `‖Δ_ζ⁻¹‖_{Ẋ^{-1/2}→Ẋ^{1/2}} = 1`.
This file builds those completions concretely, on the Fourier side.

* `habWMeasure W = volume.withDensity (ofReal ∘ W)`; for `W = |p_ζ(2π·)|` (`habMuDot`) and
  `W = |p_ζ(2π·)| + τ` (`habMuX`), `L²` of this measure is the completion of `Ẋ^{1/2}_ζ`
  (resp. `X^{1/2}_ζ`) under `u ↦ 𝓕 u`. Both measures have temperate growth and are finite on
  compacts, so Mathlib's `SchwartzMap.toLp` and `SchwartzMap.denseRange_toLpCLM` apply.
* `habEmbedDot τ F u = (𝓕 u).toLp 2 (habMuDot τ F)`, with `‖·‖² = ‖u‖²_{Ẋ^{1/2}_ζ}` (`habXdot`),
  and dense range (`denseRange_habEmbedDot`). Same for `X^{1/2}_ζ`.
* `habPhaseMul`: multiplication by a unimodular measurable function, a linear isometry
  equivalence of `L²(μ)`; `habPhase τ F = p_ζ/|p_ζ|` (`1` on the null set `Σ_ζ`).
* `habDeltaInv`: Haberman's `Δ_ζ⁻¹` on the completion, as a map from the dual of `Ẋ^{1/2}_ζ`
  (= `Ẋ^{-1/2}_ζ` under the `L²` pairing) to `Ẋ^{1/2}_ζ`: `habDeltaInv ℓ = toDual⁻¹ (ℓ ∘ σ)`.
  It is an isometry (`norm_habDeltaInv`: Haberman's `‖Δ_ζ⁻¹‖ = 1`, eq. (4), now on the
  completion), and it inverts `Δ_ζ` on Schwartz functions in the weak sense
  (`habDeltaInv_habDeltaZeta`).
* The CGO operator model: for a bounded sesquilinear form `B` (the multiplier `m_q`) and a
  functional `ℓ` (the source `q`), `habCGOOp` and `habCGOSrc` satisfy `‖T‖ ≤ ‖B‖`,
  `‖f‖ = ‖ℓ‖`, the fixed-point equation `ψ = f + Tψ` is the weak form of
  `(Δ_ζ - m_q) ψ = q` (`habCGO_fixed_iff`), and for `‖B‖ ≤ 1/2` it has a solution with
  `‖ψ‖ ≤ 2‖ℓ‖` (`exists_habCGO_fixed`).

## Status

PARTIAL (rung 1 of the `HabermanCGOSolutions` split). Not yet done:
* the HT13 localization lemma (Haberman's Lemma 6.1, (25)–(26)), which turns the `X^{1/2}`
  smallness of `HabSmallAt` into bounds of `B`, `ℓ` on `Ẋ^{1/2}`;
* the realisation of a fixed point as an `H¹_loc` weak solution (`HabWeakSolR`);
* the gap expansion.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D

open MeasureTheory Real SchwartzMap FourierTransform
open scoped SchwartzMap ENNReal InnerProductSpace

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: the weighted measures and their `L²` spaces -/

section Measures

/-- The weighted measure `W(ξ) dξ`. -/
def habWMeasure (W : R3 → ℝ) : Measure R3 :=
  volume.withDensity fun ξ => ENNReal.ofReal (W ξ)

/-- The `Ẋ^{1/2}_ζ` weight `|p_ζ(2πξ)|`. -/
def habWDot (τ : ℝ) (F : HabFrame) (ξ : R3) : ℝ := ‖habSym τ F (freq ξ)‖

/-- The `X^{1/2}_ζ` weight `|p_ζ(2πξ)| + τ` (with `τ⁺`, so it is a weight for every `τ`). -/
def habWX (τ : ℝ) (F : HabFrame) (ξ : R3) : ℝ := ‖habSym τ F (freq ξ)‖ + max τ 0

/-- `|p_ζ(2πξ)| dξ`. -/
abbrev habMuDot (τ : ℝ) (F : HabFrame) : Measure R3 := habWMeasure (habWDot τ F)

/-- `(|p_ζ(2πξ)| + τ) dξ`. -/
abbrev habMuX (τ : ℝ) (F : HabFrame) : Measure R3 := habWMeasure (habWX τ F)

theorem continuous_habSym_freq (τ : ℝ) (F : HabFrame) :
    Continuous fun ξ : R3 => habSym τ F (freq ξ) := by
  unfold habSym freq; fun_prop

theorem continuous_habWDot (τ : ℝ) (F : HabFrame) : Continuous (habWDot τ F) :=
  (continuous_habSym_freq τ F).norm

theorem continuous_habWX (τ : ℝ) (F : HabFrame) : Continuous (habWX τ F) :=
  (continuous_habWDot τ F).add continuous_const

/-- A bound on `p_ζ` valid for every real `τ`: `|p_ζ(k)| ≤ (1 + 4|τ|)(1 + ‖k‖)²`. -/
theorem norm_habSym_le_any (τ : ℝ) (F : HabFrame) (k : R3) :
    ‖habSym τ F k‖ ≤ (1 + 4 * |τ|) * (1 + ‖k‖) ^ 2 := by
  have h1 : |inner ℝ F.e1 k| ≤ ‖k‖ := by
    have := abs_real_inner_le_norm F.e1 k
    rwa [F.norm_e1, one_mul] at this
  have h2 : |inner ℝ F.e2 k| ≤ ‖k‖ := by
    have := abs_real_inner_le_norm F.e2 k
    rwa [F.norm_e2, one_mul] at this
  have hk0 : 0 ≤ ‖k‖ := norm_nonneg k
  have hre : |-‖k‖ ^ 2 + 2 * τ * inner ℝ F.e2 k| ≤ ‖k‖ ^ 2 + 2 * |τ| * ‖k‖ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_of_nonneg (by positivity), abs_mul, abs_mul, abs_two]
    gcongr
  have him : |2 * τ * inner ℝ F.e1 k| ≤ 2 * |τ| * ‖k‖ := by
    rw [abs_mul, abs_mul, abs_two]; gcongr
  calc ‖habSym τ F k‖
      ≤ ‖(((-‖k‖ ^ 2 + 2 * τ * inner ℝ F.e2 k : ℝ)) : ℂ)‖ +
          ‖(((2 * τ * inner ℝ F.e1 k : ℝ)) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |-‖k‖ ^ 2 + 2 * τ * inner ℝ F.e2 k| + |2 * τ * inner ℝ F.e1 k| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (‖k‖ ^ 2 + 2 * |τ| * ‖k‖) + 2 * |τ| * ‖k‖ := add_le_add hre him
    _ ≤ (1 + 4 * |τ|) * (1 + ‖k‖) ^ 2 := by
        have := abs_nonneg τ
        nlinarith [mul_nonneg this hk0, mul_nonneg this (sq_nonneg ‖k‖), sq_nonneg ‖k‖]

theorem norm_freq (ξ : R3) : ‖freq ξ‖ = 2 * π * ‖ξ‖ := by
  rw [freq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]

/-- `|p_ζ(2πξ)| ≤ 64 (1 + 4|τ|) (1 + ‖ξ‖)²`. -/
theorem habWDot_le (τ : ℝ) (F : HabFrame) (ξ : R3) :
    habWDot τ F ξ ≤ 64 * (1 + 4 * |τ|) * (1 + ‖ξ‖) ^ 2 := by
  refine (norm_habSym_le_any τ F (freq ξ)).trans ?_
  rw [norm_freq]
  have hπ := Real.pi_le_four
  have h0 : 0 ≤ ‖ξ‖ := norm_nonneg ξ
  have h1 : (1 + 2 * π * ‖ξ‖) ^ 2 ≤ 64 * (1 + ‖ξ‖) ^ 2 := by
    have : 1 + 2 * π * ‖ξ‖ ≤ 8 * (1 + ‖ξ‖) := by nlinarith [Real.pi_pos]
    have h' : 0 ≤ 1 + 2 * π * ‖ξ‖ := by positivity
    nlinarith
  have := abs_nonneg τ
  nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 + 4 * |τ|)]

theorem habWX_le (τ : ℝ) (F : HabFrame) (ξ : R3) :
    habWX τ F ξ ≤ 65 * (1 + 4 * |τ|) * (1 + ‖ξ‖) ^ 2 := by
  have h := habWDot_le τ F ξ
  have hm : max τ 0 ≤ (1 + 4 * |τ|) * (1 + ‖ξ‖) ^ 2 := by
    have h1 : 1 ≤ (1 + ‖ξ‖) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg ξ])
    have h2 : max τ 0 ≤ 1 + 4 * |τ| := by
      rcases le_total τ 0 with h | h
      · rw [max_eq_right h]; positivity
      · rw [max_eq_left h, abs_of_nonneg h]; linarith
    nlinarith [abs_nonneg τ]
  simp only [habWX, habWDot] at h ⊢
  linarith

/-- A weight bounded by `C (1 + ‖ξ‖)²` gives a measure of temperate growth. -/
theorem habWMeasure_hasTemperateGrowth {W : R3 → ℝ} (hWc : Continuous W) {C : ℝ}
    (hW : ∀ ξ, W ξ ≤ C * (1 + ‖ξ‖) ^ 2) : (habWMeasure W).HasTemperateGrowth := by
  refine ⟨⟨6, ?_⟩⟩
  have hm : Measurable fun ξ => ENNReal.ofReal (W ξ) := hWc.measurable.ennreal_ofReal
  rw [habWMeasure, integrable_withDensity_iff_integrable_smul' hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hI : Integrable (fun ξ : R3 => (1 + ‖ξ‖) ^ (-(4 : ℝ))) volume :=
    integrable_one_add_norm (by simp; norm_num)
  refine (hI.const_mul (max C 0)).mono' (by fun_prop) (Filter.Eventually.of_forall fun ξ => ?_)
  have hp : 0 < 1 + ‖ξ‖ := by positivity
  rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hp _),
    ENNReal.toReal_ofReal', abs_of_nonneg (le_max_right _ _)]
  have hsplit : (1 + ‖ξ‖) ^ (-(4 : ℝ)) = (1 + ‖ξ‖) ^ 2 * (1 + ‖ξ‖) ^ (-((6 : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast (1 + ‖ξ‖) 2, ← Real.rpow_add hp]; norm_num
  rw [hsplit, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hp.le _)
  exact max_le_iff.mpr ⟨(hW ξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (by positivity)), by positivity⟩

instance (τ : ℝ) (F : HabFrame) : (habMuDot τ F).HasTemperateGrowth :=
  habWMeasure_hasTemperateGrowth (continuous_habWDot τ F) (habWDot_le τ F)

instance (τ : ℝ) (F : HabFrame) : (habMuX τ F).HasTemperateGrowth :=
  habWMeasure_hasTemperateGrowth (continuous_habWX τ F) (habWX_le τ F)

instance (τ : ℝ) (F : HabFrame) : IsLocallyFiniteMeasure (habMuDot τ F) :=
  IsLocallyFiniteMeasure.withDensity_ofReal (continuous_habWDot τ F)

instance (τ : ℝ) (F : HabFrame) : IsLocallyFiniteMeasure (habMuX τ F) :=
  IsLocallyFiniteMeasure.withDensity_ofReal (continuous_habWX τ F)

end Measures

/-! ## Section 2: the completions `Ẋ^{1/2}_ζ`, `X^{1/2}_ζ` and the Schwartz embeddings -/

section Spaces

/-- The completion of `Ẋ^{1/2}_ζ`, realised on the Fourier side as `L²(|p_ζ(2πξ)| dξ)`. -/
abbrev HabXDotSp (τ : ℝ) (F : HabFrame) : Type := Lp ℂ 2 (habMuDot τ F)

/-- The completion of `X^{1/2}_ζ`, realised as `L²((|p_ζ(2πξ)| + τ) dξ)`. -/
abbrev HabXSp (τ : ℝ) (F : HabFrame) : Type := Lp ℂ 2 (habMuX τ F)

/-- `u ↦ 𝓕 u ∈ Ẋ^{1/2}_ζ`. -/
def habEmbedDot (τ : ℝ) (F : HabFrame) (u : 𝓢(R3, ℂ)) : HabXDotSp τ F :=
  (𝓕 u : 𝓢(R3, ℂ)).toLp 2 (habMuDot τ F)

/-- `u ↦ 𝓕 u ∈ X^{1/2}_ζ`. -/
def habEmbedX (τ : ℝ) (F : HabFrame) (u : 𝓢(R3, ℂ)) : HabXSp τ F :=
  (𝓕 u : 𝓢(R3, ℂ)).toLp 2 (habMuX τ F)

/-- `∫ |g|² d(W dξ) = ∫ W |g|²`. -/
theorem lintegral_habWMeasure {W : R3 → ℝ} (hWc : Continuous W) (g : R3 → ℂ) :
    ∫⁻ ξ, ‖g ξ‖ₑ ^ 2 ∂habWMeasure W = ∫⁻ ξ, ENNReal.ofReal (W ξ) * ‖g ξ‖ₑ ^ 2 := by
  rw [habWMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
    hWc.measurable.ennreal_ofReal.aemeasurable
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rfl

/-- The squared `L²(W dξ)` norm of `toLp`. -/
theorem sq_norm_toLp_habWMeasure {W : R3 → ℝ} (hWc : Continuous W)
    [(habWMeasure W).HasTemperateGrowth] (g : 𝓢(R3, ℂ)) :
    ‖g.toLp 2 (habWMeasure W)‖ ^ 2 =
      (∫⁻ ξ, ENNReal.ofReal (W ξ) * ‖g ξ‖ₑ ^ 2).toReal := by
  rw [SchwartzMap.norm_toLp, ← lintegral_habWMeasure hWc,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      g.continuous.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num

/-- `‖𝓕 u‖² in L²(|p_ζ| dξ)` is Haberman's `‖u‖²_{Ẋ^{1/2}_ζ}`. -/
theorem sq_norm_habEmbedDot (τ : ℝ) (F : HabFrame) (u : 𝓢(R3, ℂ)) :
    ‖habEmbedDot τ F u‖ ^ 2 = (habXdot τ F (1 / 2) u).toReal := by
  rw [habEmbedDot, sq_norm_toLp_habWMeasure (continuous_habWDot τ F), habXdot,
    habXdotHat_half]
  congr 1
  refine lintegral_congr fun ξ => ?_
  rw [habWDot, ofReal_norm]

/-- `‖𝓕 u‖² in L²((|p_ζ| + τ) dξ)` is Haberman's `‖u‖²_{X^{1/2}_ζ}` (`τ ≥ 0`). -/
theorem sq_norm_habEmbedX {τ : ℝ} (hτ : 0 ≤ τ) (F : HabFrame) (u : 𝓢(R3, ℂ)) :
    ‖habEmbedX τ F u‖ ^ 2 = (habX τ F (1 / 2) u).toReal := by
  rw [habEmbedX, sq_norm_toLp_habWMeasure (continuous_habWX τ F), habX, habXHat_half]
  congr 1
  refine lintegral_congr fun ξ => ?_
  rw [habWX, max_eq_left hτ, ENNReal.ofReal_add (norm_nonneg _) hτ, ofReal_norm]

/-- Schwartz functions have finite weighted `L²` norm. -/
theorem lintegral_habWMeasure_lt_top {W : R3 → ℝ} (hWc : Continuous W)
    [(habWMeasure W).HasTemperateGrowth] (g : 𝓢(R3, ℂ)) :
    ∫⁻ ξ, ENNReal.ofReal (W ξ) * ‖g ξ‖ₑ ^ 2 < ⊤ := by
  rw [← lintegral_habWMeasure hWc]
  have h := (memLp_two_iff_integrable_sq_norm g.continuous.aestronglyMeasurable).mp
    (g.memLp 2 (habWMeasure W))
  refine lt_of_eq_of_lt (lintegral_congr fun ξ => ?_) h.2
  rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Schwartz functions have finite `Ẋ^{1/2}_ζ` norm. -/
theorem habXdot_half_lt_top (τ : ℝ) (F : HabFrame) (u : 𝓢(R3, ℂ)) :
    habXdot τ F (1 / 2) u < ⊤ := by
  rw [habXdot, habXdotHat_half]
  refine lt_of_eq_of_lt (lintegral_congr fun ξ => ?_)
    (lintegral_habWMeasure_lt_top (continuous_habWDot τ F) (𝓕 u : 𝓢(R3, ℂ)))
  rw [habWDot, ofReal_norm]

/-- Schwartz functions have finite `X^{1/2}_ζ` norm. -/
theorem habX_half_lt_top {τ : ℝ} (hτ : 0 ≤ τ) (F : HabFrame) (u : 𝓢(R3, ℂ)) :
    habX τ F (1 / 2) u < ⊤ := by
  rw [habX, habXHat_half]
  refine lt_of_eq_of_lt (lintegral_congr fun ξ => ?_)
    (lintegral_habWMeasure_lt_top (continuous_habWX τ F) (𝓕 u : 𝓢(R3, ℂ)))
  rw [habWX, max_eq_left hτ, ENNReal.ofReal_add (norm_nonneg _) hτ, ofReal_norm]

theorem habEmbedDot_surj_fourier (τ : ℝ) (F : HabFrame) (v : 𝓢(R3, ℂ)) :
    habEmbedDot τ F (𝓕⁻ v) = v.toLp 2 (habMuDot τ F) := by
  rw [habEmbedDot, FourierInvPair.fourier_fourierInv_eq]

/-- Schwartz functions are dense in (the completion of) `Ẋ^{1/2}_ζ`. -/
theorem denseRange_habEmbedDot (τ : ℝ) (F : HabFrame) : DenseRange (habEmbedDot τ F) := by
  have h := SchwartzMap.denseRange_toLpCLM (E := R3) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top
    (μ := habMuDot τ F)
  refine h.mono ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨𝓕⁻ v, by rw [habEmbedDot_surj_fourier]; rfl⟩

/-- Schwartz functions are dense in (the completion of) `X^{1/2}_ζ`. -/
theorem denseRange_habEmbedX (τ : ℝ) (F : HabFrame) : DenseRange (habEmbedX τ F) := by
  have h := SchwartzMap.denseRange_toLpCLM (E := R3) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top
    (μ := habMuX τ F)
  refine h.mono ?_
  rintro _ ⟨v, rfl⟩
  refine ⟨𝓕⁻ v, ?_⟩
  rw [habEmbedX, FourierInvPair.fourier_fourierInv_eq]; rfl

end Spaces

/-! ## Section 3: unimodular multipliers and `Δ_ζ⁻¹` on the completion -/

section Phase

variable {μ : Measure R3}

theorem memLp_phaseMul {σ : R3 → ℂ} (hσ : Measurable σ) (h1 : ∀ ξ, ‖σ ξ‖ = 1)
    (g : Lp ℂ 2 μ) : MemLp (fun ξ => σ ξ * g ξ) 2 μ :=
  (Lp.memLp g).of_le (hσ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
    (Filter.Eventually.of_forall fun ξ => by rw [norm_mul, h1, one_mul])

/-- Multiplication by a unimodular function, as a linear map of `L²(μ)`. -/
def habPhaseMulLin {σ : R3 → ℂ} (hσ : Measurable σ) (h1 : ∀ ξ, ‖σ ξ‖ = 1) :
    Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun g := (memLp_phaseMul hσ h1 g).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_phaseMul hσ h1 (f + g)).coeFn_toLp, Lp.coeFn_add f g,
      Lp.coeFn_add ((memLp_phaseMul hσ h1 f).toLp _) ((memLp_phaseMul hσ h1 g).toLp _),
      (memLp_phaseMul hσ h1 f).coeFn_toLp, (memLp_phaseMul hσ h1 g).coeFn_toLp]
      with ξ e1 e2 e3 e4 e5
    rw [e1, e3, Pi.add_apply, e4, e5, e2, Pi.add_apply, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(memLp_phaseMul hσ h1 (c • f)).coeFn_toLp, Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((memLp_phaseMul hσ h1 f).toLp _), (memLp_phaseMul hσ h1 f).coeFn_toLp]
      with ξ e1 e2 e3 e4
    rw [e1, RingHom.id_apply, e3, Pi.smul_apply, e4, e2, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul]
    ring

theorem coeFn_habPhaseMulLin {σ : R3 → ℂ} (hσ : Measurable σ) (h1 : ∀ ξ, ‖σ ξ‖ = 1)
    (g : Lp ℂ 2 μ) : (habPhaseMulLin hσ h1 g : R3 → ℂ) =ᵐ[μ] fun ξ => σ ξ * g ξ :=
  (memLp_phaseMul hσ h1 g).coeFn_toLp

theorem norm_habPhaseMulLin {σ : R3 → ℂ} (hσ : Measurable σ) (h1 : ∀ ξ, ‖σ ξ‖ = 1)
    (g : Lp ℂ 2 μ) : ‖habPhaseMulLin hσ h1 g‖ = ‖g‖ := by
  change ‖(memLp_phaseMul hσ h1 g).toLp _‖ = ‖g‖
  rw [Lp.norm_toLp, Lp.norm_def]
  congr 1
  exact eLpNorm_congr_norm_ae (hσ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
    (Lp.aestronglyMeasurable g)
    (Filter.Eventually.of_forall fun ξ => by rw [norm_mul, h1, one_mul])

/-- Multiplication by a unimodular function, as a linear isometry of `L²(μ)`. -/
def habPhaseMulLI {σ : R3 → ℂ} (hσ : Measurable σ) (h1 : ∀ ξ, ‖σ ξ‖ = 1) :
    Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  ⟨habPhaseMulLin hσ h1, norm_habPhaseMulLin hσ h1⟩

theorem habPhaseMulLI_surjective {σ : R3 → ℂ} (hσ : Measurable σ) (h1 : ∀ ξ, ‖σ ξ‖ = 1) :
    Function.Surjective (habPhaseMulLI (μ := μ) hσ h1) := by
  have hσ' : Measurable fun ξ => (starRingEnd ℂ) (σ ξ) := Complex.continuous_conj.measurable.comp hσ
  have h1' : ∀ ξ, ‖(starRingEnd ℂ) (σ ξ)‖ = 1 := fun ξ => by rw [Complex.norm_conj, h1]
  intro h
  refine ⟨habPhaseMulLI hσ' h1' h, ?_⟩
  apply Lp.ext
  filter_upwards [coeFn_habPhaseMulLin (μ := μ) hσ h1 (habPhaseMulLI hσ' h1' h),
    coeFn_habPhaseMulLin (μ := μ) hσ' h1' h] with ξ e1 e2
  erw [e1, e2]
  rw [ ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
  simp

/-- Multiplication by a unimodular function, as a linear isometry equivalence of `L²(μ)`. -/
def habPhaseMul {σ : R3 → ℂ} (hσ : Measurable σ) (h1 : ∀ ξ, ‖σ ξ‖ = 1) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  LinearIsometryEquiv.ofSurjective (habPhaseMulLI hσ h1) (habPhaseMulLI_surjective hσ h1)

theorem coeFn_habPhaseMul {σ : R3 → ℂ} (hσ : Measurable σ) (h1 : ∀ ξ, ‖σ ξ‖ = 1)
    (g : Lp ℂ 2 μ) : (habPhaseMul hσ h1 g : R3 → ℂ) =ᵐ[μ] fun ξ => σ ξ * g ξ :=
  coeFn_habPhaseMulLin hσ h1 g

/-- The phase `p_ζ/|p_ζ|` of the symbol (`1` on the null set `Σ_ζ`). -/
def habPhase (τ : ℝ) (F : HabFrame) (ξ : R3) : ℂ :=
  if habSym τ F (freq ξ) = 0 then 1 else habSym τ F (freq ξ) / (‖habSym τ F (freq ξ)‖ : ℂ)

theorem measurable_habPhase (τ : ℝ) (F : HabFrame) : Measurable (habPhase τ F) := by
  have hm := (continuous_habSym_freq τ F).measurable
  refine Measurable.ite ((measurableSet_singleton 0).preimage hm) measurable_const ?_
  exact hm.div (Complex.measurable_ofReal.comp hm.norm)

theorem norm_habPhase (τ : ℝ) (F : HabFrame) (ξ : R3) : ‖habPhase τ F ξ‖ = 1 := by
  unfold habPhase
  split_ifs with h
  · exact norm_one
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.mpr h)]

/-- `|p_ζ| · conj(σ) = conj(p_ζ)`. -/
theorem habWDot_mul_conj_habPhase (τ : ℝ) (F : HabFrame) (ξ : R3) :
    (habWDot τ F ξ : ℂ) * (starRingEnd ℂ) (habPhase τ F ξ) =
      (starRingEnd ℂ) (habSym τ F (freq ξ)) := by
  unfold habPhase habWDot
  split_ifs with h
  · simp [h]
  · have hn : (‖habSym τ F (freq ξ)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
    rw [map_div₀, Complex.conj_ofReal]
    field_simp

/-- The phase isometry `σ = p_ζ/|p_ζ|` of `Ẋ^{1/2}_ζ`. -/
def habPhaseDot (τ : ℝ) (F : HabFrame) : HabXDotSp τ F ≃ₗᵢ[ℂ] HabXDotSp τ F :=
  habPhaseMul (measurable_habPhase τ F) (norm_habPhase τ F)

/-- **Haberman's `Δ_ζ⁻¹` on the completion.** An element of `Ẋ^{-1/2}_ζ` is a bounded
functional `ℓ` on `Ẋ^{1/2}_ζ` (`ℓ(w) = ⟨f, w⟩_{L²}`); `Δ_ζ⁻¹ ℓ` is the Riesz representative of
`ℓ ∘ σ`, i.e. `(Δ_ζ⁻¹ f)^ = f̂ / p_ζ`. -/
def habDeltaInv (τ : ℝ) (F : HabFrame) (ℓ : StrongDual ℂ (HabXDotSp τ F)) : HabXDotSp τ F :=
  (InnerProductSpace.toDual ℂ (HabXDotSp τ F)).symm
    (ℓ.comp (habPhaseDot τ F).toLinearIsometry.toContinuousLinearMap)

theorem inner_habDeltaInv (τ : ℝ) (F : HabFrame) (ℓ : StrongDual ℂ (HabXDotSp τ F))
    (v : HabXDotSp τ F) : ⟪habDeltaInv τ F ℓ, v⟫_ℂ = ℓ (habPhaseDot τ F v) := by
  rw [habDeltaInv, InnerProductSpace.toDual_symm_apply]
  rfl

/-- `‖ℓ ∘ U‖ = ‖ℓ‖` for a linear isometry equivalence `U`. -/
theorem norm_comp_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ℓ : StrongDual ℂ E) (U : E ≃ₗᵢ[ℂ] E) :
    ‖ℓ.comp U.toLinearIsometry.toContinuousLinearMap‖ = ‖ℓ‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    simpa using ℓ.le_opNorm (U v)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    have := (ℓ.comp U.toLinearIsometry.toContinuousLinearMap).le_opNorm (U.symm v)
    simpa using this

/-- **`‖Δ_ζ⁻¹‖_{Ẋ^{-1/2}_ζ → Ẋ^{1/2}_ζ} = 1`** on the completion (Haberman eq. (4)). -/
theorem norm_habDeltaInv (τ : ℝ) (F : HabFrame) (ℓ : StrongDual ℂ (HabXDotSp τ F)) :
    ‖habDeltaInv τ F ℓ‖ = ‖ℓ‖ := by
  rw [habDeltaInv, LinearIsometryEquiv.norm_map, norm_comp_linearIsometryEquiv]

/-- Plancherel for `Δ_ζ`: `⟨Δ_ζ u, w⟩_{L²} = ⟨σ 𝓕u, 𝓕w⟩_{L²(|p_ζ|)}`. -/
theorem inner_toLp_habDeltaZeta (τ : ℝ) (F : HabFrame) (u w : 𝓢(R3, ℂ)) :
    ⟪(habDeltaZeta τ F u).toLp 2, w.toLp 2⟫_ℂ =
      ⟪habPhaseDot τ F (habEmbedDot τ F u), habEmbedDot τ F w⟫_ℂ := by
  rw [← SchwartzMap.inner_fourier_toL2_eq, SchwartzMap.inner_toL2_toL2_eq _ _ volume, L2.inner_def]
  have hW : Measurable fun ξ => ENNReal.ofReal (habWDot τ F ξ) :=
    (continuous_habWDot τ F).measurable.ennreal_ofReal
  rw [integral_congr_ae (μ := habMuDot τ F) (g := fun ξ =>
      ⟪habPhase τ F ξ * 𝓕 u ξ, 𝓕 w ξ⟫_ℂ) ?_]
  · rw [habMuDot, habWMeasure, integral_withDensity_eq_integral_toReal_smul hW
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [fourier_habDeltaZeta, RCLike.inner_apply]
    rw [ENNReal.toReal_ofReal (show 0 ≤ habWDot τ F ξ from norm_nonneg _), Complex.real_smul, map_mul,
      map_mul, ← habWDot_mul_conj_habPhase]
    ring
  · filter_upwards [coeFn_habPhaseMul (μ := habMuDot τ F) (measurable_habPhase τ F)
      (norm_habPhase τ F) (habEmbedDot τ F u),
      (𝓕 u : 𝓢(R3, ℂ)).coeFn_toLp 2 (habMuDot τ F),
      (𝓕 w : 𝓢(R3, ℂ)).coeFn_toLp 2 (habMuDot τ F)] with ξ e1 e2 e3
    change ⟪(habPhaseMul (measurable_habPhase τ F) (norm_habPhase τ F)
      (habEmbedDot τ F u) : R3 → ℂ) ξ, (habEmbedDot τ F w : R3 → ℂ) ξ⟫_ℂ = _
    rw [e1]
    simp only [habEmbedDot] at e2 e3 ⊢
    rw [e2, e3]

/-- **`Δ_ζ⁻¹` inverts `Δ_ζ`.** If the functional `ℓ` is the `L²` pairing with `Δ_ζ u` on
Schwartz functions, then `Δ_ζ⁻¹ ℓ = u` in `Ẋ^{1/2}_ζ`. -/
theorem habDeltaInv_habDeltaZeta (τ : ℝ) (F : HabFrame) (u : 𝓢(R3, ℂ))
    (ℓ : StrongDual ℂ (HabXDotSp τ F))
    (hℓ : ∀ w : 𝓢(R3, ℂ), ℓ (habEmbedDot τ F w) = ⟪(habDeltaZeta τ F u).toLp 2, w.toLp 2⟫_ℂ) :
    habDeltaInv τ F ℓ = habEmbedDot τ F u := by
  set U := habPhaseDot τ F
  have hℓ' : (ℓ : HabXDotSp τ F → ℂ) =
      InnerProductSpace.toDual ℂ (HabXDotSp τ F) (U (habEmbedDot τ F u)) := by
    refine (denseRange_habEmbedDot τ F).equalizer ℓ.continuous
      (InnerProductSpace.toDual ℂ _ (U (habEmbedDot τ F u))).continuous (funext fun w => ?_)
    simp only [Function.comp_apply, InnerProductSpace.toDual_apply_apply, hℓ,
      inner_toLp_habDeltaZeta]
    rfl
  refine ext_inner_right ℂ fun v => ?_
  rw [inner_habDeltaInv, hℓ', InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.inner_map_map]

end Phase

end MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
