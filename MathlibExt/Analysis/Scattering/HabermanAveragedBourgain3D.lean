/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Haberman's Bourgain-type spaces `Ẋ^{±1/2}_ζ` on `ℝ³` (AH81, rung 1)

Exact layer of B. Haberman, *Uniqueness in Calderón's problem for conductivities with unbounded
gradient*, Forum Math. Sigma **3** (2015) e2 (arXiv:1410.2201), Sections 2 and 5, in dimension 3.

Haberman's complex frequency is `ζ = τ (e₁ - i e₂)` with `e₁, e₂` orthonormal and `τ > 0`, so
`ζ · ζ = 0`. The conjugated Laplacian `Δ_ζ = e^{-x·ζ} Δ e^{x·ζ} = Δ + 2 ζ · ∇` has symbol
`p_ζ(k) = -|k|² + 2 i ζ · k` (in the frequency `k` of `D = -i∇`), and
`‖u‖_{Ẋ^b_ζ} = ‖ |p_ζ|^b û ‖_{L²}`, `‖u‖_{X^b_ζ} = ‖ (|p_ζ| + τ)^b û ‖_{L²}`.

Mathlib's Fourier transform is `𝓕 f (ξ) = ∫ e^{-2πi⟨x,ξ⟩} f(x) dx`, so `k = 2πξ` (`freq`).
The norms are stored squared, as `ℝ≥0∞`-valued lintegrals of the Fourier side (`habXdotHat`,
`habXHat`): `|p_ζ|^{-1}` is not locally bounded on the characteristic circle, so these are not
Schwartz multipliers.

## Main results

* `HabFrame` (orthonormal pair `e₁, e₂`), its rotation `HabFrame.map`, `habZeta`, and
  `habZeta_dot_self`: `ζ · ζ = 0`.
* `habSym τ F k = -‖k‖² + 2τ⟨e₂,k⟩ + 2iτ⟨e₁,k⟩`, `habSym_eq_dot` (`= -‖k‖² + 2i ζ·k`),
  `habSym_eq_shift` (`= τ² - ‖k - τe₂‖² + 2iτ⟨e₁,k⟩`), `norm_sq_habSym`,
  `habSym_eq_zero_iff` (`Σ_ζ = {⟨e₁,k⟩ = 0, ‖k - τe₂‖ = τ}`), `habSym_map` (rotation invariance).
* Pointwise bounds: `two_mul_abs_inner_e1_le_norm_habSym`, `half_norm_sq_le_norm_habSym`
  (`‖k‖²/2 ≤ |p_ζ(k)|` once `‖k‖ ≥ 4τ`), `norm_habSym_le` (`|p_ζ(k)| ≤ 3(‖k‖² + τ²)`).
* `habDeltaZeta` (`Δ_ζ u = Δu + 2τ(∂_{e₁}u - i ∂_{e₂}u)` on `𝓢(ℝ³, ℂ)`) and
  `fourier_habDeltaZeta`: `𝓕(Δ_ζ u) = p_ζ(2π·) 𝓕u`.
* `habXdot_neg_half_habDeltaZeta`: `‖Δ_ζ u‖_{Ẋ^{-1/2}_ζ} = ‖u‖_{Ẋ^{1/2}_ζ}`, i.e. Haberman's
  `‖Δ_ζ^{-1}‖_{Ẋ^{-1/2}_ζ → Ẋ^{1/2}_ζ} = 1` (eq. (4)) on Schwartz functions.
* `volume_habSym_freq_eq_zero`: the characteristic set has measure zero;
  `lintegral_norm_mul_norm_le_habXdotHat`: `∫ |f̂||û| ≤ ‖f‖_{Ẋ^{-1/2}} ‖u‖_{Ẋ^{1/2}}`, and
  `norm_inner_toL2_le_habXdot` (`|⟨f, u⟩_{L²}| ≤ ‖f‖_{Ẋ^{-1/2}_ζ} ‖u‖_{Ẋ^{1/2}_ζ}`).
* `habXHat_neg_half_le_habXdotHat`, `habXHat_neg_half_le_L2`, `L2_le_habXHat_half`: the
  comparisons `‖f‖_{X^{-1/2}} ≤ ‖f‖_{Ẋ^{-1/2}}`, `τ ‖f‖²_{X^{-1/2}} ≤ ‖f‖²_{L²}`,
  `τ ‖u‖²_{L²} ≤ ‖u‖²_{X^{1/2}}`.
* `habXdotHigh_le`: the high-frequency half of Haberman's Lemma 5.2, for each `τ`, and
  `avg_habXdotHigh_le`: its `τ`-average `M⁻¹ ∫_M^{2M} … dτ ≤ 2 ‖P_{≥8M} f‖²_{Ḣ^{-1}}`, uniformly
  in the frame (hence in the rotation `U`).

## Scope (what is NOT proved here)

* The low-frequency half of Lemma 5.2 (the average over `O(3)` and `τ ∈ [M, 2M]` of
  `|p_{ζ(τ,U)}|^{-1}`, bounded by `M^{-1} ‖P_{<100M} f‖²_{Ḣ^{-1/2}}`) is not proved; the frames
  here are arbitrary and no Haar measure on `O(3)` is used yet.
* Haberman's Lemma 3.3 (`‖f‖_{L^6} ≲ ‖f‖_{X^{1/2}_ζ}`, via Stein–Tomas), Lemma 5.1, Theorem 5.3
  (averaged `‖q‖²_{X^{-1/2}_ζ} → 0` for `∇ log γ ∈ L³`) and Theorem 1.1 are not attempted.
* The pointwise identity `e^{-x·ζ} Δ (e^{x·ζ} u) = Δ_ζ u` is not stated; `habDeltaZeta` is the
  expanded right side.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

open MeasureTheory Real SchwartzMap FourierTransform
open scoped SchwartzMap ENNReal

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: the frame, `ζ`, and the symbol `p_ζ` -/

section Symbol

/-- An orthonormal pair `e₁, e₂` in `ℝ³`; Haberman's `ζ = τ (e₁ - i e₂)`. -/
structure HabFrame where
  /-- The real direction of `ζ`. -/
  e1 : R3
  /-- Minus the imaginary direction of `ζ`. -/
  e2 : R3
  norm_e1 : ‖e1‖ = 1
  norm_e2 : ‖e2‖ = 1
  inner_e1_e2 : inner ℝ e1 e2 = 0

/-- The rotated frame `(U e₁, U e₂)`; `ζ(τ, U) = τ U (e₁ - i e₂)` in Haberman's (20). -/
def HabFrame.map (U : R3 ≃ₗᵢ[ℝ] R3) (F : HabFrame) : HabFrame where
  e1 := U F.e1
  e2 := U F.e2
  norm_e1 := by rw [LinearIsometryEquiv.norm_map, F.norm_e1]
  norm_e2 := by rw [LinearIsometryEquiv.norm_map, F.norm_e2]
  inner_e1_e2 := by rw [LinearIsometryEquiv.inner_map_map, F.inner_e1_e2]

/-- The complex vector `ζ = τ (e₁ - i e₂)`. -/
def habZeta (τ : ℝ) (F : HabFrame) (j : Fin 3) : ℂ :=
  ((τ * F.e1 j : ℝ) : ℂ) - ((τ * F.e2 j : ℝ) : ℂ) * Complex.I

theorem real_inner_eq_sum (x y : R3) : inner ℝ x y = ∑ j, x j * y j := by
  simp [PiLp.inner_apply, mul_comm]

theorem norm_sq_eq_sum (x : R3) : ‖x‖ ^ 2 = ∑ j, x j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, real_inner_eq_sum]
  simp [pow_two]

/-- `ζ · ζ = 0` (the complex bilinear square, not `|ζ|²`). -/
theorem habZeta_dot_self (τ : ℝ) (F : HabFrame) : ∑ j, habZeta τ F j ^ 2 = 0 := by
  have h1 := norm_sq_eq_sum F.e1
  have h2 := norm_sq_eq_sum F.e2
  have h12 := real_inner_eq_sum F.e1 F.e2
  rw [F.norm_e1] at h1
  rw [F.norm_e2] at h2
  rw [F.inner_e1_e2] at h12
  simp only [Fin.sum_univ_three] at h1 h2 h12 ⊢
  apply Complex.ext <;> simp [habZeta, pow_two, Complex.mul_re, Complex.mul_im]
  · linear_combination (τ ^ 2) * (h2 - h1)
  · linear_combination (2 * τ ^ 2) * h12

/-- Haberman's symbol `p_ζ(k) = -‖k‖² + 2 i ζ·k = -‖k‖² + 2τ⟨e₂,k⟩ + 2iτ⟨e₁,k⟩`. -/
def habSym (τ : ℝ) (F : HabFrame) (k : R3) : ℂ :=
  ((-‖k‖ ^ 2 + 2 * τ * inner ℝ F.e2 k : ℝ) : ℂ) + ((2 * τ * inner ℝ F.e1 k : ℝ) : ℂ) * Complex.I

/-- `p_ζ(k) = -‖k‖² + 2 i Σⱼ ζⱼ kⱼ`. -/
theorem habSym_eq_dot (τ : ℝ) (F : HabFrame) (k : R3) :
    habSym τ F k = -((‖k‖ ^ 2 : ℝ) : ℂ) + 2 * Complex.I * ∑ j, habZeta τ F j * (k j : ℂ) := by
  have h1 := real_inner_eq_sum F.e1 k
  have h2 := real_inner_eq_sum F.e2 k
  simp only [Fin.sum_univ_three] at h1 h2 ⊢
  apply Complex.ext <;>
    simp [habSym, habZeta, h1, h2, Complex.mul_re, Complex.mul_im] <;> ring

/-- `p_ζ(k) = τ² - ‖k - τ e₂‖² + 2iτ⟨e₁,k⟩`. -/
theorem habSym_eq_shift (τ : ℝ) (F : HabFrame) (k : R3) :
    habSym τ F k =
      ((τ ^ 2 - ‖k - τ • F.e2‖ ^ 2 : ℝ) : ℂ) + ((2 * τ * inner ℝ F.e1 k : ℝ) : ℂ) * Complex.I := by
  have h : ‖k - τ • F.e2‖ ^ 2 = ‖k‖ ^ 2 - 2 * τ * inner ℝ F.e2 k + τ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, F.norm_e2, real_inner_comm,
      Real.norm_eq_abs, mul_one, sq_abs]
    ring
  rw [habSym, h]
  congr 2
  ring

theorem norm_sq_habSym (τ : ℝ) (F : HabFrame) (k : R3) :
    ‖habSym τ F k‖ ^ 2 =
      (-‖k‖ ^ 2 + 2 * τ * inner ℝ F.e2 k) ^ 2 + (2 * τ * inner ℝ F.e1 k) ^ 2 := by
  rw [habSym, Complex.sq_norm, Complex.normSq_add_mul_I]

/-- The characteristic set `Σ_ζ = {p_ζ = 0}` is the circle `{⟨e₁,k⟩ = 0, ‖k - τe₂‖ = τ}`. -/
theorem habSym_eq_zero_iff {τ : ℝ} (hτ : 0 ≤ τ) (F : HabFrame) (k : R3) :
    habSym τ F k = 0 ↔ inner ℝ F.e1 k = 0 ∧ ‖k - τ • F.e2‖ = τ := by
  rw [habSym_eq_shift, Complex.ext_iff]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.zero_re,
    Complex.add_im, Complex.mul_im, zero_add, Complex.zero_im]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rcases mul_eq_zero.mp h2 with h | h
      · rcases mul_eq_zero.mp h with h' | h'
        · norm_num at h'
        · -- `τ = 0`: then the real part forces `k = 0`
          subst h'
          have hk : k = 0 := by simpa using h1
          rw [hk, inner_zero_right]
      · exact h
    · have h3 : ‖k - τ • F.e2‖ ^ 2 = τ ^ 2 := by linarith
      exact (sq_eq_sq₀ (norm_nonneg _) hτ).mp h3
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [h2]; ring, by rw [h1]; ring⟩

/-- Rotation invariance: `p_{U ζ}(U k) = p_ζ(k)`. -/
theorem habSym_map (τ : ℝ) (U : R3 ≃ₗᵢ[ℝ] R3) (F : HabFrame) (k : R3) :
    habSym τ (F.map U) (U k) = habSym τ F k := by
  simp only [habSym, HabFrame.map, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.inner_map_map]

/-- `2τ |⟨e₁, k⟩| ≤ |p_ζ(k)|`. -/
theorem two_mul_abs_inner_e1_le_norm_habSym {τ : ℝ} (hτ : 0 ≤ τ) (F : HabFrame) (k : R3) :
    2 * τ * |inner ℝ F.e1 k| ≤ ‖habSym τ F k‖ := by
  have h := norm_sq_habSym τ F k
  have h0 : 0 ≤ 2 * τ * |inner ℝ F.e1 k| := by positivity
  refine (sq_le_sq₀ h0 (norm_nonneg _)).mp ?_
  rw [h, mul_pow, sq_abs, ← mul_pow]
  nlinarith [sq_nonneg (-‖k‖ ^ 2 + 2 * τ * inner ℝ F.e2 k)]

/-- `|‖k‖² - 2τ⟨e₂,k⟩| ≤ |p_ζ(k)|`. -/
theorem abs_re_le_norm_habSym (τ : ℝ) (F : HabFrame) (k : R3) :
    |-‖k‖ ^ 2 + 2 * τ * inner ℝ F.e2 k| ≤ ‖habSym τ F k‖ := by
  have h := norm_sq_habSym τ F k
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [h, sq_abs]
  nlinarith [sq_nonneg (2 * τ * inner ℝ F.e1 k)]

/-- High frequencies (the first half of Haberman's (10)): if `‖k‖ ≥ 4τ` then
`‖k‖² / 2 ≤ |p_ζ(k)|`. -/
theorem half_norm_sq_le_norm_habSym {τ : ℝ} (hτ : 0 ≤ τ) (F : HabFrame) {k : R3}
    (hk : 4 * τ ≤ ‖k‖) : ‖k‖ ^ 2 / 2 ≤ ‖habSym τ F k‖ := by
  have hi : inner ℝ F.e2 k ≤ ‖k‖ := by
    have := real_inner_le_norm F.e2 k
    rwa [F.norm_e2, one_mul] at this
  have hre := abs_re_le_norm_habSym τ F k
  have hk0 : 0 ≤ ‖k‖ := norm_nonneg k
  have h2 : ‖k‖ ^ 2 / 2 ≤ ‖k‖ ^ 2 - 2 * τ * inner ℝ F.e2 k := by nlinarith
  calc ‖k‖ ^ 2 / 2 ≤ ‖k‖ ^ 2 - 2 * τ * inner ℝ F.e2 k := h2
    _ ≤ |-‖k‖ ^ 2 + 2 * τ * inner ℝ F.e2 k| := by
        have := neg_le_abs (-‖k‖ ^ 2 + 2 * τ * inner ℝ F.e2 k)
        linarith
    _ ≤ _ := hre

/-- Upper bound (the second half of Haberman's (10), with an explicit constant):
`|p_ζ(k)| ≤ 3 (‖k‖² + τ²)`. -/
theorem norm_habSym_le {τ : ℝ} (hτ : 0 ≤ τ) (F : HabFrame) (k : R3) :
    ‖habSym τ F k‖ ≤ 3 * (‖k‖ ^ 2 + τ ^ 2) := by
  have h1 : |inner ℝ F.e1 k| ≤ ‖k‖ := by
    have := abs_real_inner_le_norm F.e1 k
    rwa [F.norm_e1, one_mul] at this
  have h2 : |inner ℝ F.e2 k| ≤ ‖k‖ := by
    have := abs_real_inner_le_norm F.e2 k
    rwa [F.norm_e2, one_mul] at this
  have hsq := norm_sq_habSym τ F k
  have hb : 0 ≤ 3 * (‖k‖ ^ 2 + τ ^ 2) := by positivity
  refine (sq_le_sq₀ (norm_nonneg _) hb).mp ?_
  rw [hsq]
  have ha : (inner ℝ F.e2 k) ^ 2 ≤ ‖k‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have hb' : (inner ℝ F.e1 k) ^ 2 ≤ ‖k‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hk0 : 0 ≤ ‖k‖ := norm_nonneg k
  have hc : |2 * τ * inner ℝ F.e2 k| ≤ 2 * τ * ‖k‖ := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * τ)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hc' := abs_le.mp hc
  nlinarith [sq_nonneg (‖k‖ - τ), sq_nonneg τ, mul_nonneg hτ hk0, sq_nonneg (‖k‖ ^ 2),
    mul_nonneg (mul_nonneg hτ hk0) (sq_nonneg ‖k‖)]

end Symbol

/-! ## Section 2: `Δ_ζ` on Schwartz functions as the multiplier `p_ζ(D)` -/

section DeltaZeta

open LineDeriv Laplacian

/-- The frequency `k = 2π ξ` of `D = -i∇` under Mathlib's `e^{-2πi⟨x,ξ⟩}` Fourier transform. -/
def freq (ξ : R3) : R3 := (2 * π) • ξ

/-- `Δ_ζ u = Δu + 2 ζ·∇u = Δu + 2τ (∂_{e₁} u - i ∂_{e₂} u)`. -/
def habDeltaZeta (τ : ℝ) (F : HabFrame) (u : 𝓢(R3, ℂ)) : 𝓢(R3, ℂ) :=
  Δ u + ((2 * τ : ℝ) : ℂ) • ∂_{F.e1} u - ((2 * τ : ℝ) : ℂ) • (Complex.I • ∂_{F.e2} u)

/-- `𝓕 (Δ_ζ u) (ξ) = p_ζ(2πξ) 𝓕 u (ξ)`. -/
theorem fourier_habDeltaZeta (τ : ℝ) (F : HabFrame) (u : 𝓢(R3, ℂ)) (ξ : R3) :
    𝓕 (habDeltaZeta τ F u) ξ = habSym τ F (freq ξ) * 𝓕 u ξ := by
  have hΔ : 𝓕 (Δ u) ξ = -(2 * π) ^ 2 • ((‖ξ‖ ^ 2 : ℝ) • 𝓕 u ξ) := by
    rw [laplacian_eq_fourierMultiplierCLM (F := ℂ) u]
    simp [fourierMultiplierCLM_apply,
      smulLeftCLM_apply_apply (Function.hasTemperateGrowth_norm_sq R3)]
  have hd : ∀ v : R3,
      𝓕 (∂_{v} u) ξ = (2 * π * Complex.I) • ((inner ℝ ξ v : ℝ) • 𝓕 u ξ) := by
    intro v
    rw [fourier_lineDerivOp_eq]
    simp [smulLeftCLM_apply_apply (Function.hasTemperateGrowth_inner_left v), Complex.real_smul]
  simp only [habDeltaZeta, FourierTransform.fourier_sub, FourierTransform.fourier_add,
    FourierTransform.fourier_smul]
  simp only [sub_apply, add_apply, smul_apply, hΔ, hd]
  have hn : ‖freq ξ‖ ^ 2 = (2 * π) ^ 2 * ‖ξ‖ ^ 2 := by
    simp [freq, norm_smul, mul_pow, abs_of_pos Real.pi_pos]
  have h1 : inner ℝ F.e1 (freq ξ) = 2 * π * inner ℝ ξ F.e1 := by
    rw [freq, inner_smul_right, real_inner_comm]
  have h2 : inner ℝ F.e2 (freq ξ) = 2 * π * inner ℝ ξ F.e2 := by
    rw [freq, inner_smul_right, real_inner_comm]
  simp only [habSym, hn, h1, h2, smul_eq_mul, Complex.real_smul]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

end DeltaZeta

/-! ## Section 3: the norms `Ẋ^b_ζ`, `X^b_ζ`, and `‖Δ_ζ⁻¹‖ = 1` -/

section Norms

/-- `‖g‖²_{Ẋ^b_ζ}` on the Fourier side: `∫ |p_ζ(2πξ)|^{2b} |ĝ(ξ)|² dξ` (`ĝ` is given). -/
def habXdotHat (τ : ℝ) (F : HabFrame) (b : ℝ) (g : R3 → ℂ) : ℝ≥0∞ :=
  ∫⁻ ξ, ‖habSym τ F (freq ξ)‖ₑ ^ (2 * b) * ‖g ξ‖ₑ ^ 2

/-- `‖g‖²_{X^b_ζ}` on the Fourier side: `∫ (|p_ζ(2πξ)| + τ)^{2b} |ĝ(ξ)|² dξ`. -/
def habXHat (τ : ℝ) (F : HabFrame) (b : ℝ) (g : R3 → ℂ) : ℝ≥0∞ :=
  ∫⁻ ξ, (‖habSym τ F (freq ξ)‖ₑ + ENNReal.ofReal τ) ^ (2 * b) * ‖g ξ‖ₑ ^ 2

/-- `‖u‖²_{Ẋ^b_ζ}` for a Schwartz function. -/
def habXdot (τ : ℝ) (F : HabFrame) (b : ℝ) (u : 𝓢(R3, ℂ)) : ℝ≥0∞ :=
  habXdotHat τ F b ⇑(𝓕 u : 𝓢(R3, ℂ))

/-- `‖u‖²_{X^b_ζ}` for a Schwartz function. -/
def habX (τ : ℝ) (F : HabFrame) (b : ℝ) (u : 𝓢(R3, ℂ)) : ℝ≥0∞ :=
  habXHat τ F b ⇑(𝓕 u : 𝓢(R3, ℂ))

theorem two_mul_neg_half : (2 : ℝ) * (-(1 / 2)) = -1 := by norm_num

theorem two_mul_half : (2 : ℝ) * (1 / 2) = 1 := by norm_num

theorem habXdotHat_neg_half (τ : ℝ) (F : HabFrame) (g : R3 → ℂ) :
    habXdotHat τ F (-(1 / 2)) g = ∫⁻ ξ, (‖habSym τ F (freq ξ)‖ₑ)⁻¹ * ‖g ξ‖ₑ ^ 2 := by
  simp [habXdotHat, ENNReal.rpow_neg_one]

theorem habXdotHat_half (τ : ℝ) (F : HabFrame) (g : R3 → ℂ) :
    habXdotHat τ F (1 / 2) g = ∫⁻ ξ, ‖habSym τ F (freq ξ)‖ₑ * ‖g ξ‖ₑ ^ 2 := by
  simp [habXdotHat]

/-- Haberman's (4) on Schwartz functions: `‖Δ_ζ u‖_{Ẋ^{-1/2}_ζ} = ‖u‖_{Ẋ^{1/2}_ζ}`. -/
theorem habXdot_neg_half_habDeltaZeta (τ : ℝ) (F : HabFrame) (u : 𝓢(R3, ℂ)) :
    habXdot τ F (-(1 / 2)) (habDeltaZeta τ F u) = habXdot τ F (1 / 2) u := by
  rw [habXdot, habXdot, habXdotHat_neg_half, habXdotHat_half]
  refine lintegral_congr fun ξ ↦ ?_
  rw [fourier_habDeltaZeta, eNorm_mul]
  set a := ‖habSym τ F (freq ξ)‖ₑ
  by_cases ha : a = 0
  · simp [ha]
  · have hat : a ≠ ⊤ := eNorm_ne_top
    rw [mul_pow, ← mul_assoc, pow_two a, ← mul_assoc, ENNReal.inv_mul_cancel ha hat, one_mul]

end Norms

/-! ## Section 4: duality `Ẋ^{-1/2}_ζ × Ẋ^{1/2}_ζ` -/

section Duality

/-- The characteristic set has measure zero (it lies in the plane `⟨e₁, 2πξ⟩ = 0`). -/
theorem volume_habSym_freq_eq_zero {τ : ℝ} (hτ : 0 ≤ τ) (F : HabFrame) :
    volume {ξ : R3 | habSym τ F (freq ξ) = 0} = 0 := by
  set S : Submodule ℝ R3 := LinearMap.ker (innerₛₗ ℝ F.e1)
  have hS : S ≠ ⊤ := by
    intro h
    have : F.e1 ∈ S := h ▸ Submodule.mem_top
    simp only [S, LinearMap.mem_ker, coe_innerₛₗ_apply] at this
    rw [real_inner_self_eq_norm_sq, F.norm_e1] at this
    norm_num at this
  refine measure_mono_null (fun ξ hξ ↦ ?_) (Measure.addHaar_submodule volume S hS)
  have h := ((habSym_eq_zero_iff hτ F (freq ξ)).mp hξ).1
  simp only [S, SetLike.mem_coe, LinearMap.mem_ker, coe_innerₛₗ_apply]
  rw [freq, inner_smul_right] at h
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  exact (mul_eq_zero.mp h).resolve_left hπ

/-- `∫ |f̂||û| ≤ ‖f‖_{Ẋ^{-1/2}_ζ} ‖u‖_{Ẋ^{1/2}_ζ}` (norms squared inside, so square roots). -/
theorem lintegral_norm_mul_norm_le_habXdotHat {τ : ℝ} (hτ : 0 ≤ τ) (F : HabFrame)
    {f g : R3 → ℂ} (hf : AEMeasurable f) (hg : AEMeasurable g) :
    ∫⁻ ξ, ‖f ξ‖ₑ * ‖g ξ‖ₑ ≤
      habXdotHat τ F (-(1 / 2)) f ^ (1 / 2 : ℝ) * habXdotHat τ F (1 / 2) g ^ (1 / 2 : ℝ) := by
  set a : R3 → ℝ≥0∞ := fun ξ ↦ ‖habSym τ F (freq ξ)‖ₑ
  have hmeas_sym : Measurable fun ξ : R3 ↦ habSym τ F (freq ξ) := by
    unfold habSym freq; fun_prop
  have ha : Measurable a := hmeas_sym.eNorm
  have hae : ∀ᵐ ξ ∂(volume : Measure R3), a ξ ≠ 0 := by
    have := volume_habSym_freq_eq_zero hτ F
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp this] with ξ hξ
    simpa [a] using hξ
  have hpt : ∀ᵐ ξ ∂(volume : Measure R3), ‖f ξ‖ₑ * ‖g ξ‖ₑ =
      (a ξ ^ (-(1 / 2) : ℝ) * ‖f ξ‖ₑ) * (a ξ ^ (1 / 2 : ℝ) * ‖g ξ‖ₑ) := by
    filter_upwards [hae] with ξ hξ
    have hat : a ξ ≠ ⊤ := eNorm_ne_top
    have : a ξ ^ (-(1 / 2) : ℝ) * a ξ ^ (1 / 2 : ℝ) = 1 := by
      rw [← ENNReal.rpow_add _ _ hξ hat]; simp
    calc ‖f ξ‖ₑ * ‖g ξ‖ₑ = (a ξ ^ (-(1 / 2) : ℝ) * a ξ ^ (1 / 2 : ℝ)) * (‖f ξ‖ₑ * ‖g ξ‖ₑ) := by
          rw [this, one_mul]
      _ = _ := by ring
  rw [lintegral_congr_ae hpt]
  have hHo := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure R3)
    Real.HolderConjugate.two_two
    ((ha.pow_const (-(1 / 2) : ℝ)).aemeasurable.mul hf.eNorm)
    ((ha.pow_const (1 / 2 : ℝ)).aemeasurable.mul hg.eNorm)
  refine hHo.trans_eq ?_
  have e1 : ∀ ξ, (a ξ ^ (-(1 / 2) : ℝ) * ‖f ξ‖ₑ) ^ (2 : ℝ) =
      a ξ ^ (2 * (-(1 / 2)) : ℝ) * ‖f ξ‖ₑ ^ 2 := by
    intro ξ
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      ENNReal.rpow_two]
    norm_num
  have e2 : ∀ ξ, (a ξ ^ (1 / 2 : ℝ) * ‖g ξ‖ₑ) ^ (2 : ℝ) =
      a ξ ^ (2 * (1 / 2) : ℝ) * ‖g ξ‖ₑ ^ 2 := by
    intro ξ
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      ENNReal.rpow_two]
    norm_num
  simp only [Pi.mul_apply]
  simp only [e1, e2, habXdotHat, a]

/-- Duality on Schwartz functions: `|⟨f, u⟩_{L²}| ≤ ‖f‖_{Ẋ^{-1/2}_ζ} ‖u‖_{Ẋ^{1/2}_ζ}`. -/
theorem norm_inner_toL2_le_habXdot {τ : ℝ} (hτ : 0 ≤ τ) (F : HabFrame) (f u : 𝓢(R3, ℂ)) :
    ‖inner ℂ (f.toLp 2) (u.toLp 2)‖ₑ ≤
      habXdot τ F (-(1 / 2)) f ^ (1 / 2 : ℝ) * habXdot τ F (1 / 2) u ^ (1 / 2 : ℝ) := by
  rw [← inner_fourier_toL2_eq, inner_toL2_toL2_eq _ _ volume]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  refine le_trans (le_of_eq ?_) (lintegral_norm_mul_norm_le_habXdotHat hτ F
    (𝓕 f).continuous.aemeasurable (𝓕 u).continuous.aemeasurable)
  refine lintegral_congr fun ξ ↦ ?_
  simp [RCLike.inner_apply, mul_comm]

end Duality

/-! ## Section 5: inhomogeneous comparisons -/

section Inhomogeneous

theorem habXHat_neg_half (τ : ℝ) (F : HabFrame) (g : R3 → ℂ) :
    habXHat τ F (-(1 / 2)) g =
      ∫⁻ ξ, (‖habSym τ F (freq ξ)‖ₑ + ENNReal.ofReal τ)⁻¹ * ‖g ξ‖ₑ ^ 2 := by
  simp [habXHat, ENNReal.rpow_neg_one]

theorem habXHat_half (τ : ℝ) (F : HabFrame) (g : R3 → ℂ) :
    habXHat τ F (1 / 2) g =
      ∫⁻ ξ, (‖habSym τ F (freq ξ)‖ₑ + ENNReal.ofReal τ) * ‖g ξ‖ₑ ^ 2 := by
  simp [habXHat]

/-- `‖g‖²_{X^{-1/2}_ζ} ≤ ‖g‖²_{Ẋ^{-1/2}_ζ}`. -/
theorem habXHat_neg_half_le_habXdotHat (τ : ℝ) (F : HabFrame) (g : R3 → ℂ) :
    habXHat τ F (-(1 / 2)) g ≤ habXdotHat τ F (-(1 / 2)) g := by
  rw [habXHat_neg_half, habXdotHat_neg_half]
  exact lintegral_mono fun ξ ↦ mul_le_mul' (ENNReal.inv_le_inv.mpr le_self_add) le_rfl

/-- `τ ‖g‖²_{X^{-1/2}_ζ} ≤ ‖g‖²_{L²}`. -/
theorem habXHat_neg_half_le_L2 {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (g : R3 → ℂ) :
    ENNReal.ofReal τ * habXHat τ F (-(1 / 2)) g ≤ ∫⁻ ξ, ‖g ξ‖ₑ ^ 2 := by
  rw [habXHat_neg_half, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ ↦ ?_
  rw [← mul_assoc]
  refine mul_le_of_le_one_left zero_le ?_
  have h0 : ENNReal.ofReal τ ≠ 0 := by simpa using hτ
  calc ENNReal.ofReal τ * (‖habSym τ F (freq ξ)‖ₑ + ENNReal.ofReal τ)⁻¹
      ≤ ENNReal.ofReal τ * (ENNReal.ofReal τ)⁻¹ :=
        mul_le_mul' le_rfl (ENNReal.inv_le_inv.mpr le_add_self)
    _ = 1 := ENNReal.mul_inv_cancel h0 ENNReal.ofReal_ne_top

/-- `τ ‖g‖²_{L²} ≤ ‖g‖²_{X^{1/2}_ζ}`. -/
theorem L2_le_habXHat_half (τ : ℝ) (F : HabFrame) (g : R3 → ℂ) :
    ENNReal.ofReal τ * ∫⁻ ξ, ‖g ξ‖ₑ ^ 2 ≤ habXHat τ F (1 / 2) g := by
  rw [habXHat_half, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun ξ ↦ mul_le_mul' le_add_self le_rfl

end Inhomogeneous

/-! ## Section 6: the high-frequency half of Haberman's Lemma 5.2 -/

section HighFrequency

/-- The high-frequency set `{ξ | c ≤ ‖2πξ‖}`. -/
def highSet (c : ℝ) : Set R3 := {ξ | c ≤ ‖freq ξ‖}

/-- `‖P_{≥c} g‖²_{Ḣ^{-1}}` on the Fourier side: `∫_{‖2πξ‖ ≥ c} ‖2πξ‖^{-2} |ĝ|²`. -/
def hdotNegOneHigh (c : ℝ) (g : R3 → ℂ) : ℝ≥0∞ :=
  ∫⁻ ξ in highSet c, (‖freq ξ‖ₑ ^ 2)⁻¹ * ‖g ξ‖ₑ ^ 2

/-- The high-frequency part of `‖g‖²_{Ẋ^{-1/2}_ζ}`. -/
def habXdotHigh (τ : ℝ) (F : HabFrame) (c : ℝ) (g : R3 → ℂ) : ℝ≥0∞ :=
  ∫⁻ ξ in highSet c, (‖habSym τ F (freq ξ)‖ₑ)⁻¹ * ‖g ξ‖ₑ ^ 2

/-- Pointwise: `|p_ζ(k)|⁻¹ ≤ 2 ‖k‖⁻²` once `‖k‖ ≥ 4τ`, `τ > 0`. -/
theorem enorm_habSym_inv_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {k : R3} (hk : 4 * τ ≤ ‖k‖) :
    (‖habSym τ F k‖ₑ)⁻¹ ≤ 2 * (‖k‖ₑ ^ 2)⁻¹ := by
  have h := half_norm_sq_le_norm_habSym hτ.le F hk
  have hA : ‖k‖ₑ ^ 2 / 2 ≤ ‖habSym τ F k‖ₑ := by
    have h' := ENNReal.ofReal_le_ofReal h
    rwa [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
      ofReal_norm, ENNReal.ofReal_ofNat] at h'
  calc (‖habSym τ F k‖ₑ)⁻¹ ≤ (‖k‖ₑ ^ 2 / 2)⁻¹ := ENNReal.inv_le_inv.mpr hA
    _ = 2 * (‖k‖ₑ ^ 2)⁻¹ := by
      rw [ENNReal.inv_div (by simp) (by simp), div_eq_mul_inv]

/-- Lemma 5.2, high frequencies, for one `τ`: if `4τ ≤ c` then
`∫_{‖2πξ‖ ≥ c} |p_ζ(2πξ)|⁻¹ |ĝ|² ≤ 2 ‖P_{≥c} g‖²_{Ḣ^{-1}}`. -/
theorem habXdotHigh_le {τ c : ℝ} (hτ : 0 < τ) (hc : 4 * τ ≤ c) (F : HabFrame) (g : R3 → ℂ) :
    habXdotHigh τ F c g ≤ 2 * hdotNegOneHigh c g := by
  rw [habXdotHigh, hdotNegOneHigh, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  have hs : MeasurableSet (highSet c) :=
    measurableSet_le measurable_const (by unfold freq; fun_prop)
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem hs] with ξ hξ
  rw [← mul_assoc]
  exact mul_le_mul' (enorm_habSym_inv_le hτ F (hc.trans hξ)) le_rfl

/-- Lemma 5.2, high frequencies, averaged in `τ ∈ [M, 2M]`: for every frame (so every
rotation `U`), `M⁻¹ ∫_M^{2M} (high part of ‖g‖²_{Ẋ^{-1/2}_{ζ(τ)}}) dτ ≤ 2 ‖P_{≥8M} g‖²_{Ḣ^{-1}}`.
-/
theorem avg_habXdotHigh_le {M : ℝ} (hM : 0 < M) (F : HabFrame) (g : R3 → ℂ) :
    (ENNReal.ofReal M)⁻¹ * ∫⁻ τ in Set.Icc M (2 * M), habXdotHigh τ F (8 * M) g ≤
      2 * hdotNegOneHigh (8 * M) g := by
  have hb : ∀ τ ∈ Set.Icc M (2 * M), habXdotHigh τ F (8 * M) g ≤ 2 * hdotNegOneHigh (8 * M) g :=
    fun τ hτ ↦ habXdotHigh_le (hM.trans_le hτ.1) (by linarith [hτ.2]) F g
  calc (ENNReal.ofReal M)⁻¹ * ∫⁻ τ in Set.Icc M (2 * M), habXdotHigh τ F (8 * M) g
      ≤ (ENNReal.ofReal M)⁻¹ * ∫⁻ _ in Set.Icc M (2 * M), 2 * hdotNegOneHigh (8 * M) g := by
        exact mul_le_mul' le_rfl (setLIntegral_mono measurable_const hb)
    _ = 2 * hdotNegOneHigh (8 * M) g := by
        rw [setLIntegral_const, Real.volume_Icc, show 2 * M - M = M by ring, mul_comm,
          mul_assoc, ENNReal.mul_inv_cancel (by simpa using hM) ENNReal.ofReal_ne_top, mul_one]

end HighFrequency

end MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
