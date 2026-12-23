/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LipschitzCalderon3DHabermanTataru

/-!
# Caro–Rogers (2016) Multiplier and Convex-Weight Carleman Engine in 3D (AH74)

Symbol-level and `1D` engine for Caro–Rogers, *Global uniqueness for the Calderón problem with
Lipschitz conductivities*, Forum Math. Pi **4** (2016) e2 (arXiv:1411.8001v2), Sections 2 and 4,
in the shifted periodic Fourier-series setting of `AH60` (`LipschitzCalderon3DHabermanTataru`).

## Main results

* `crMult M τ k = √(M⁻¹ (‖k‖² - τ²)² + M⁻¹ τ² k₂² + M τ²)`, and the periodic norms
  `crYHalf` / `crYNegHalf` (`Y^{±1/2}`), `coefL2`, `coefGradL2` on Fourier coefficients
  `c : ι → ℂ` at frequencies `κ : ι → ℝ³` (counting-measure `ℓ²`, any countable index type).
* `coefL2_le_crYHalf`: `‖v‖_{L²} ≤ M^{-1/4} τ^{-1/2} ‖v‖_{Y^{1/2}}`.
* `coefGradL2_le_crYHalf`: `‖∇v‖_{L²} ≤ √2 (τ^{1/2} M^{-1/4} + M^{1/4}) ‖v‖_{Y^{1/2}}`.
* `crBilinear_bound`, `crBilinear_absorb`: a pairing obeying the first-order bound of the
  Lipschitz potential (`A = ‖∇ log γ‖_∞`) is `≤ 3 (A + A²) M^{-1/2} ‖u‖_{Y^{1/2}} ‖v‖_{Y^{1/2}}`
  for `1 ≤ M ≤ τ`, and `≤ ½ ‖u‖_{Y^{1/2}} ‖v‖_{Y^{1/2}}` once `M ≥ 36 (A + A²)²`; no smallness
  condition on `A`.
* `crMult_le_of_transverse_eq` (**Lemma 2.2**, pointwise ratio, `0 < M ≤ τ`):
  `m(ξ', ξ₂) ≤ 4 (1 + |ξ₂ - η₂| / M)² m(ξ', η₂)`.
* `crYHalf_crMul2_le` (**Lemma 2.2**, multiplication by `f(x₂) = ∑_{j ∈ J} f̂ⱼ e^{iπ j x₂/L}`):
  `‖f u‖_{Y^{1/2}} ≤ (∑ⱼ 2 (1 + (π/L)|j|/M) |f̂ⱼ|) ‖u‖_{Y^{1/2}}`.
* `crMult_shift_equiv_htWeight3D`: on `tauBox3D L`, the shifted symbol `m_{M,β}(k̃)` is two-sided
  equivalent to `htWeight3D²` with constants depending only on `M, L` (not on `s, β, τ`).
* `crConjOp_sq_integral_eq` (commutator identity) and `crConvexCarleman1D`: for
  `φ = τ x₂ + M x₂²/2`, `2 M R ≤ τ`, and `w ∈ C²` with `w = w' = 0` at `±R`,
  `M τ² ‖w‖² + 4 M ‖w'‖² + ‖S w‖² + ‖A w‖² ≤ ‖e^{φ}(-∂² + μ)(e^{-φ} w)‖²` on `[-R, R]`;
  `crConvexCarleman_transverse_sum` sums it over transverse Fourier modes.
* `crConvexCarlemanY1_1D`, `crConvexCarlemanY1_transverse_sum`: Caro–Rogers **Proposition 4.1**
  (step 1 of Theorem 2) per transverse mode and summed, `‖u‖²_{Y¹} ≤ 16 R² ‖e^{φ}(-Δ)(e^{-φ}u)‖²`
  with the `Y¹` symbol read in physical space, for `1 ≤ M`, `1 ≤ R`, `2 M R ≤ τ`.

## Scope (what is NOT proved here)

* Caro–Rogers **Theorem 2** in its `Y^{1/2} ← Y^{-1/2}` form
  (`‖u‖_{Y^{1/2}} ≤ C R ‖e^{φ}(-Δ)(e^{-φ}u)‖_{Y^{-1/2}}`) is not proved. Its step 2 (Lemmas
  4.2–4.6: the commutator `[e^{φ}(-Δ)e^{-φ}, m(D)^{-1/2}]`, pseudo-locality of `m(D)^{-1/2}` via
  `∂^d_{ξ₂} m^{-1/2}` for `d ≥ 7`) needs the Fourier transform on `ℝ` in `x₂`; the convex weight is
  not periodic, so the lattice `Y^{±1/2}` norms of Section 1 do not carry it.
* The identification of the per-mode sums with `3D` functions (transverse Plancherel) is left as
  the reading of `crConvexCarlemanY1_transverse_sum`; no `3D` function space is built.
* Lemma 2.1 enters only through its symbol step: the first-order bound on `⟨T^* q u, v⟩` is a
  hypothesis of `crBilinear_bound`, not derived from a concrete `γ`.
* The multiplication lemma is for trigonometric polynomials `f(x₂)`; its instantiation on
  `e^{± M x₂²/2} χ(x₂)` (infinite Fourier support), Lemma 2.3 and **Proposition 2.4** are not
  attempted.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CaroRogersMultiplierAnd1DCarleman3D

open MeasureTheory Filter Real
open scoped ENNReal RealInnerProductSpace
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.LipschitzCalderon3DHabermanTataru

/-! ## Section 1: The Caro–Rogers symbol, Lemma 2.2, and `Y^{±1/2}` norms -/

section Symbol
/-- Caro–Rogers symbol `m_{M,τ}(k)`. -/
noncomputable def crMult (M τ : ℝ) (k : R3) : ℝ :=
  Real.sqrt (M⁻¹ * (‖k‖ ^ 2 - τ ^ 2) ^ 2 + M⁻¹ * τ ^ 2 * (k 2) ^ 2 + M * τ ^ 2)

theorem crMult_nonneg (M τ : ℝ) (k : R3) : 0 ≤ crMult M τ k := Real.sqrt_nonneg _

theorem crMult_sq {M : ℝ} (hM : 0 < M) (τ : ℝ) (k : R3) :
    crMult M τ k ^ 2 =
      M⁻¹ * (‖k‖ ^ 2 - τ ^ 2) ^ 2 + M⁻¹ * τ ^ 2 * (k 2) ^ 2 + M * τ ^ 2 := by
  unfold crMult
  rw [Real.sq_sqrt]
  have hMi : 0 ≤ M⁻¹ := inv_nonneg.mpr hM.le
  positivity

/-- Lower bound `√M τ ≤ m_{M,τ}(k)`. -/
theorem sqrt_mul_le_crMult {M τ : ℝ} (hM : 0 < M) (hτ : 0 ≤ τ) (k : R3) :
    Real.sqrt M * τ ≤ crMult M τ k := by
  have hMi : 0 ≤ M⁻¹ := inv_nonneg.mpr hM.le
  have h1 : Real.sqrt M * τ = Real.sqrt (M * τ ^ 2) := by
    rw [Real.sqrt_mul hM.le, Real.sqrt_sq hτ]
  rw [h1]
  unfold crMult
  refine Real.sqrt_le_sqrt ?_
  have : 0 ≤ M⁻¹ * (‖k‖ ^ 2 - τ ^ 2) ^ 2 + M⁻¹ * τ ^ 2 * (k 2) ^ 2 := by positivity
  linarith

theorem crMult_pos {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ) (k : R3) : 0 < crMult M τ k :=
  lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr hM) hτ) (sqrt_mul_le_crMult hM hτ.le k)

/-- Pointwise gradient symbol bound `‖k‖² ≤ 2 (τ / √M + √M) m_{M,τ}(k)`. -/
theorem norm_sq_le_crMult {M τ : ℝ} (hM : 0 < M) (hτ : 0 ≤ τ) (k : R3) :
    ‖k‖ ^ 2 ≤ 2 * (τ / Real.sqrt M + Real.sqrt M) * crMult M τ k := by
  have hsM := Real.sqrt_pos.mpr hM
  have hm := crMult_nonneg M τ k
  have hlow := sqrt_mul_le_crMult hM hτ k
  have hsq := crMult_sq hM τ k
  have hMs : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM.le
  rcases le_or_gt (‖k‖ ^ 2) (2 * τ ^ 2) with hk | hk
  · -- low frequencies: `‖k‖² ≤ 2 τ² ≤ 2 (τ / √M) m`
    have h1 : 2 * τ ^ 2 ≤ 2 * (τ / Real.sqrt M) * crMult M τ k := by
      have : τ * (Real.sqrt M * τ) ≤ τ * crMult M τ k := mul_le_mul_of_nonneg_left hlow hτ
      rw [div_eq_mul_inv]
      have hinv : Real.sqrt M * (Real.sqrt M)⁻¹ = 1 := mul_inv_cancel₀ hsM.ne'
      have hi : 0 < (Real.sqrt M)⁻¹ := inv_pos.mpr hsM
      nlinarith [mul_le_mul_of_nonneg_left this hi.le]
    have h2 : 0 ≤ 2 * Real.sqrt M * crMult M τ k := by positivity
    nlinarith
  · -- high frequencies: `(‖k‖² - τ²)² ≥ ‖k‖⁴ / 4`, so `m ≥ ‖k‖² / (2 √M)`
    have hge : ‖k‖ ^ 2 / 2 ≤ ‖k‖ ^ 2 - τ ^ 2 := by linarith
    have hk0 : 0 ≤ ‖k‖ ^ 2 / 2 := by positivity
    have hsq2 : (‖k‖ ^ 2 / 2) ^ 2 ≤ M * crMult M τ k ^ 2 := by
      rw [hsq]
      have hMi : M * M⁻¹ = 1 := mul_inv_cancel₀ hM.ne'
      have hp : (‖k‖ ^ 2 / 2) ^ 2 ≤ (‖k‖ ^ 2 - τ ^ 2) ^ 2 := pow_le_pow_left₀ hk0 hge 2
      have h3 : 0 ≤ τ ^ 2 * (k 2) ^ 2 + M * M * τ ^ 2 := by positivity
      have : M * (M⁻¹ * (‖k‖ ^ 2 - τ ^ 2) ^ 2 + M⁻¹ * τ ^ 2 * (k 2) ^ 2 + M * τ ^ 2) =
          (‖k‖ ^ 2 - τ ^ 2) ^ 2 + (τ ^ 2 * (k 2) ^ 2 + M * M * τ ^ 2) := by
        field_simp; ring
      rw [this]; linarith
    have hroot : ‖k‖ ^ 2 / 2 ≤ Real.sqrt M * crMult M τ k := by
      have := Real.sqrt_le_sqrt hsq2
      rwa [Real.sqrt_sq hk0, Real.sqrt_mul hM.le, Real.sqrt_sq hm] at this
    have h2 : 0 ≤ 2 * (τ / Real.sqrt M) * crMult M τ k := by positivity
    nlinarith

theorem sq_add_three_le (x y z : ℝ) : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]

/-- Scalar core of Lemma 2.2, multiplied through by `M`. -/
theorem crRatio_core {a η h t M τ : ℝ} (hM : 0 < M) (hMτ : M ≤ τ) (ht0 : 0 ≤ t)
    (hhM : h ^ 2 = t ^ 2 * M ^ 2) :
    (a + 2 * η * h + h ^ 2) ^ 2 + τ ^ 2 * (η + h) ^ 2 + M ^ 2 * τ ^ 2 ≤
      16 * (1 + t) ^ 4 * (a ^ 2 + τ ^ 2 * η ^ 2 + M ^ 2 * τ ^ 2) := by
  have hMτ2 : M ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ hM.le hMτ 2
  have e1 := sq_add_three_le a (2 * η * h) (h ^ 2)
  have e2 : τ ^ 2 * (η + h) ^ 2 ≤ 2 * (τ ^ 2 * η ^ 2) + 2 * (τ ^ 2 * h ^ 2) := by
    have : (η + h) ^ 2 ≤ 2 * η ^ 2 + 2 * h ^ 2 := by nlinarith [sq_nonneg (η - h)]
    have := mul_le_mul_of_nonneg_left this (sq_nonneg τ)
    linarith
  have e3 : (2 * η * h) ^ 2 ≤ 4 * (t ^ 2 * (τ ^ 2 * η ^ 2)) := by
    have : (2 * η * h) ^ 2 = 4 * (t ^ 2 * η ^ 2) * M ^ 2 := by
      rw [show (2 * η * h) ^ 2 = 4 * η ^ 2 * h ^ 2 by ring, hhM]; ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hMτ2 (by positivity : 0 ≤ 4 * (t ^ 2 * η ^ 2))
    linarith
  have e4 : (h ^ 2) ^ 2 ≤ t ^ 4 * (M ^ 2 * τ ^ 2) := by
    rw [hhM]
    have := mul_le_mul_of_nonneg_left hMτ2 (by positivity : 0 ≤ t ^ 4 * M ^ 2)
    nlinarith
  have e5 : τ ^ 2 * h ^ 2 = t ^ 2 * (M ^ 2 * τ ^ 2) := by rw [hhM]; ring
  set A := a ^ 2
  set B := τ ^ 2 * η ^ 2
  set C := M ^ 2 * τ ^ 2
  have hA : 0 ≤ A := sq_nonneg a
  have hB : 0 ≤ B := by positivity
  have hC : 0 ≤ C := by positivity
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have ht4 : 0 ≤ t ^ 4 := by positivity
  have hsum : (a + 2 * η * h + h ^ 2) ^ 2 + τ ^ 2 * (η + h) ^ 2 + C ≤
      (3 + 12 * t ^ 2 + 3 * t ^ 4) * (A + B + C) := by
    have p1 := mul_nonneg ht2 hA
    have p2 := mul_nonneg ht4 hA
    have p3 := mul_nonneg ht4 hB
    have p4 := mul_nonneg ht2 hC
    have p5 : t ^ 2 * B + t ^ 2 * C + t ^ 4 * A + t ^ 4 * B + t ^ 4 * C ≥ 0 := by positivity
    nlinarith
  have hpoly : 3 + 12 * t ^ 2 + 3 * t ^ 4 ≤ 16 * (1 + t) ^ 4 := by
    nlinarith [pow_nonneg ht0 3, pow_nonneg ht0 4, sq_nonneg t]
  exact hsum.trans (mul_le_mul_of_nonneg_right hpoly (by positivity))

/-- **Caro–Rogers Lemma 2.2** (pointwise ratio): for `0 < M ≤ τ` and frequencies
`k, k'` with the same transverse part, `m(k) ≤ 4 (1 + |k₂ - k'₂| / M)² m(k')`. -/
theorem crMult_le_of_transverse_eq {M τ : ℝ} (hM : 0 < M) (hMτ : M ≤ τ) {k k' : R3}
    (h0 : k 0 = k' 0) (h1 : k 1 = k' 1) :
    crMult M τ k ≤ 4 * (1 + |k 2 - k' 2| / M) ^ 2 * crMult M τ k' := by
  have hnk : ‖k‖ ^ 2 = k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [sq_abs]
  have hnk' : ‖k'‖ ^ 2 = k' 0 ^ 2 + k' 1 ^ 2 + k' 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [sq_abs]
  have ht0 : 0 ≤ |k 2 - k' 2| / M := by positivity
  have hhM : (k 2 - k' 2) ^ 2 = (|k 2 - k' 2| / M) ^ 2 * M ^ 2 := by
    rw [div_pow, sq_abs]; field_simp
  have hX := crRatio_core (a := ‖k'‖ ^ 2 - τ ^ 2) (η := k' 2) hM hMτ ht0 hhM
  have hshift : ‖k‖ ^ 2 - τ ^ 2 =
      (‖k'‖ ^ 2 - τ ^ 2) + 2 * k' 2 * (k 2 - k' 2) + (k 2 - k' 2) ^ 2 := by
    rw [hnk, hnk', h0, h1]; ring
  have hk2 : k 2 = k' 2 + (k 2 - k' 2) := by ring
  have hMi : 0 < M⁻¹ := inv_pos.mpr hM
  have hm_k : crMult M τ k ^ 2 = M⁻¹ * (((‖k'‖ ^ 2 - τ ^ 2) + 2 * k' 2 * (k 2 - k' 2) +
      (k 2 - k' 2) ^ 2) ^ 2 + τ ^ 2 * (k' 2 + (k 2 - k' 2)) ^ 2 + M ^ 2 * τ ^ 2) := by
    rw [crMult_sq hM, hshift, ← hk2]; field_simp
  have hm_k' : crMult M τ k' ^ 2 =
      M⁻¹ * ((‖k'‖ ^ 2 - τ ^ 2) ^ 2 + τ ^ 2 * k' 2 ^ 2 + M ^ 2 * τ ^ 2) := by
    rw [crMult_sq hM]; field_simp
  set t := |k 2 - k' 2| / M
  have hsq_le : crMult M τ k ^ 2 ≤ (4 * (1 + t) ^ 2 * crMult M τ k') ^ 2 := by
    rw [mul_pow, hm_k', hm_k]
    have : (4 * (1 + t) ^ 2) ^ 2 = 16 * (1 + t) ^ 4 := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hX hMi.le
    linarith
  have hr : 0 ≤ 4 * (1 + t) ^ 2 * crMult M τ k' := by
    have := crMult_nonneg M τ k'; positivity
  exact (pow_le_pow_iff_left₀ (crMult_nonneg M τ k) hr two_ne_zero).mp hsq_le


/-- Modulus of the exponentially conjugated Laplacian symbol
`|‖k‖² - τ² + 2 i τ k₂| = √((‖k‖² - τ²)² + 4 τ² k₂²)`. -/
noncomputable def crPlainAbs (τ : ℝ) (k : R3) : ℝ :=
  Real.sqrt ((‖k‖ ^ 2 - τ ^ 2) ^ 2 + 4 * τ ^ 2 * (k 2) ^ 2)

/-- Lower half of the `crMult` / conjugated-symbol equivalence: `|p(k)| / (2 √M) ≤ m(k)`. -/
theorem crPlainAbs_div_le_crMult {M : ℝ} (hM : 0 < M) (τ : ℝ) (k : R3) :
    crPlainAbs τ k / (2 * Real.sqrt M) ≤ crMult M τ k := by
  have hsM := Real.sqrt_pos.mpr hM
  have hm := crMult_nonneg M τ k
  rw [div_le_iff₀ (by positivity)]
  unfold crPlainAbs
  have hrhs : 0 ≤ crMult M τ k * (2 * Real.sqrt M) := by positivity
  refine (Real.sqrt_le_left hrhs).mpr ?_
  rw [mul_pow, crMult_sq hM, mul_pow, Real.sq_sqrt hM.le]
  have hMi : M⁻¹ * M = 1 := inv_mul_cancel₀ hM.ne'
  have e : (M⁻¹ * (‖k‖ ^ 2 - τ ^ 2) ^ 2 + M⁻¹ * τ ^ 2 * (k 2) ^ 2 + M * τ ^ 2) * (2 ^ 2 * M) =
      4 * (‖k‖ ^ 2 - τ ^ 2) ^ 2 + 4 * τ ^ 2 * (k 2) ^ 2 + 4 * M ^ 2 * τ ^ 2 := by
    field_simp; ring
  rw [e]
  nlinarith [sq_nonneg (‖k‖ ^ 2 - τ ^ 2), sq_nonneg (M * τ), sq_nonneg (τ * k 2)]

/-- Upper half of the equivalence under a spectral gap `g ≤ |p(k)|`:
`m(k) ≤ √(1/M + M τ² / g²) |p(k)|`. -/
theorem crMult_le_crPlainAbs {M τ g : ℝ} (hM : 0 < M) (hg : 0 < g) (k : R3)
    (hgap : g ≤ crPlainAbs τ k) :
    crMult M τ k ≤ Real.sqrt (M⁻¹ + M * τ ^ 2 / g ^ 2) * crPlainAbs τ k := by
  have hP0 : 0 ≤ crPlainAbs τ k := Real.sqrt_nonneg _
  have hPsq : crPlainAbs τ k ^ 2 = (‖k‖ ^ 2 - τ ^ 2) ^ 2 + 4 * τ ^ 2 * (k 2) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hrhs : 0 ≤ Real.sqrt (M⁻¹ + M * τ ^ 2 / g ^ 2) * crPlainAbs τ k := by positivity
  refine (pow_le_pow_iff_left₀ (crMult_nonneg M τ k) hrhs two_ne_zero).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), crMult_sq hM, add_mul]
  have hMi : 0 < M⁻¹ := inv_pos.mpr hM
  have hg2 : g ^ 2 ≤ crPlainAbs τ k ^ 2 := pow_le_pow_left₀ hg.le hgap 2
  have h1 : M⁻¹ * (‖k‖ ^ 2 - τ ^ 2) ^ 2 + M⁻¹ * τ ^ 2 * (k 2) ^ 2 ≤
      M⁻¹ * crPlainAbs τ k ^ 2 := by
    rw [hPsq]; nlinarith [sq_nonneg (τ * k 2)]
  have h2 : M * τ ^ 2 ≤ M * τ ^ 2 / g ^ 2 * crPlainAbs τ k ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hg2 (by positivity)
  linarith

end Symbol

/-! ## Section 2: Periodic `Y^{±1/2}` norms, symbol bounds, Lemma 2.1, multiplication -/


section Norms

variable {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]

theorem aesm_count (f : ι → ℂ) : AEStronglyMeasurable f (Measure.count : Measure ι) :=
  (measurable_of_countable f).aestronglyMeasurable

/-- `Y^{1/2}` norm `(∑ₙ m(κₙ) |cₙ|²)^{1/2}` of Fourier coefficients `c` at frequencies `κ`. -/
noncomputable def crYHalf (M τ : ℝ) (κ : ι → R3) (c : ι → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun n => ((Real.sqrt (crMult M τ (κ n)) : ℝ) : ℂ) * c n) 2 Measure.count

/-- `Y^{-1/2}` norm `(∑ₙ m(κₙ)⁻¹ |cₙ|²)^{1/2}`. -/
noncomputable def crYNegHalf (M τ : ℝ) (κ : ι → R3) (c : ι → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun n => (((Real.sqrt (crMult M τ (κ n)))⁻¹ : ℝ) : ℂ) * c n) 2 Measure.count

/-- Plancherel `L²` norm `(∑ₙ |cₙ|²)^{1/2}`. -/
noncomputable def coefL2 (c : ι → ℂ) : ℝ≥0∞ := eLpNorm c 2 Measure.count

/-- Plancherel gradient norm `(∑ₙ ‖κₙ‖² |cₙ|²)^{1/2}` (`∇ e^{iκ·x} = i κ e^{iκ·x}`). -/
noncomputable def coefGradL2 (κ : ι → R3) (c : ι → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun n => ((‖κ n‖ : ℝ) : ℂ) * c n) 2 Measure.count

theorem rpow_neg_quarter {M : ℝ} (hM : 0 ≤ M) :
    M ^ (-(1 / 4 : ℝ)) = (Real.sqrt (Real.sqrt M))⁻¹ := by
  rw [Real.rpow_neg hM, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hM]
  norm_num

theorem rpow_quarter {M : ℝ} (hM : 0 ≤ M) : M ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt M) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hM]; norm_num

theorem rpow_neg_half {τ : ℝ} (hτ : 0 ≤ τ) : τ ^ (-(1 / 2 : ℝ)) = (Real.sqrt τ)⁻¹ := by
  rw [Real.rpow_neg hτ, Real.sqrt_eq_rpow]

theorem rpow_half (τ : ℝ) : τ ^ (1 / 2 : ℝ) = Real.sqrt τ := by
  rw [Real.sqrt_eq_rpow]

/-- Pointwise: `1 ≤ M^{-1/4} τ^{-1/2} √(m(k))`. -/
theorem one_le_crMult_sqrt {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ) (k : R3) :
    1 ≤ M ^ (-(1 / 4 : ℝ)) * τ ^ (-(1 / 2 : ℝ)) * Real.sqrt (crMult M τ k) := by
  rw [rpow_neg_quarter hM.le, rpow_neg_half hτ.le]
  have h := Real.sqrt_le_sqrt (sqrt_mul_le_crMult hM hτ.le k)
  rw [Real.sqrt_mul (Real.sqrt_nonneg _)] at h
  have hp : 0 < Real.sqrt (Real.sqrt M) * Real.sqrt τ :=
    mul_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hM)) (Real.sqrt_pos.mpr hτ)
  rw [← mul_inv, le_inv_mul_iff₀ hp, mul_one]
  exact h

/-- **`L²` symbol bound**: `‖v‖_{L²} ≤ M^{-1/4} τ^{-1/2} ‖v‖_{Y^{1/2}}`. -/
theorem coefL2_le_crYHalf {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ) (κ : ι → R3) (c : ι → ℂ) :
    coefL2 c ≤ ENNReal.ofReal (M ^ (-(1 / 4 : ℝ)) * τ ^ (-(1 / 2 : ℝ))) * crYHalf M τ κ c := by
  unfold coefL2 crYHalf
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (aesm_count c) (Filter.Eventually.of_forall ?_) _
  intro n
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    ← mul_assoc]
  have := one_le_crMult_sqrt hM hτ (κ n)
  have h0 := norm_nonneg (c n)
  nlinarith

/-- Pointwise: `‖k‖ ≤ √2 (τ^{1/2} M^{-1/4} + M^{1/4}) √(m(k))`. -/
theorem norm_le_crMult_sqrt {M τ : ℝ} (hM : 0 < M) (hτ : 0 ≤ τ) (k : R3) :
    ‖k‖ ≤ Real.sqrt 2 * (τ ^ (1 / 2 : ℝ) * M ^ (-(1 / 4 : ℝ)) + M ^ (1 / 4 : ℝ)) *
      Real.sqrt (crMult M τ k) := by
  rw [rpow_half τ, rpow_neg_quarter hM.le, rpow_quarter hM.le]
  set p := Real.sqrt (Real.sqrt M)
  set q := Real.sqrt τ
  have hp : 0 < p := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hM)
  have hq : 0 ≤ q := Real.sqrt_nonneg τ
  have hp2 : p ^ 2 = Real.sqrt M := Real.sq_sqrt (Real.sqrt_nonneg M)
  have hq2 : q ^ 2 = τ := Real.sq_sqrt hτ
  have hm := crMult_nonneg M τ k
  have hb := norm_sq_le_crMult hM hτ k
  have hcst : τ / Real.sqrt M + Real.sqrt M = q ^ 2 / p ^ 2 + p ^ 2 := by rw [hp2, hq2]
  rw [hcst] at hb
  have hrhs : 0 ≤ Real.sqrt 2 * (q * p⁻¹ + p) * Real.sqrt (crMult M τ k) := by positivity
  refine (pow_le_pow_iff_left₀ (norm_nonneg k) hrhs two_ne_zero).mp ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hm]
  have hinv : p * p⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  have hx : q ^ 2 / p ^ 2 + p ^ 2 ≤ (q * p⁻¹ + p) ^ 2 := by
    have : q ^ 2 / p ^ 2 = (q * p⁻¹) ^ 2 := by rw [mul_pow, inv_pow, div_eq_mul_inv]
    rw [this]
    nlinarith [mul_nonneg hq (inv_nonneg.mpr hp.le), hp.le]
  nlinarith [mul_le_mul_of_nonneg_right hx hm]

/-- **`H¹` symbol bound**: `‖∇v‖_{L²} ≤ √2 (τ^{1/2} M^{-1/4} + M^{1/4}) ‖v‖_{Y^{1/2}}`. -/
theorem coefGradL2_le_crYHalf {M τ : ℝ} (hM : 0 < M) (hτ : 0 ≤ τ) (κ : ι → R3)
    (c : ι → ℂ) :
    coefGradL2 κ c ≤ ENNReal.ofReal (Real.sqrt 2 *
      (τ ^ (1 / 2 : ℝ) * M ^ (-(1 / 4 : ℝ)) + M ^ (1 / 4 : ℝ))) * crYHalf M τ κ c := by
  unfold coefGradL2 crYHalf
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (aesm_count _) (Filter.Eventually.of_forall ?_) _
  intro n
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_norm,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have := norm_le_crMult_sqrt hM hτ (κ n)
  have h0 := norm_nonneg (c n)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right this h0

/-- **Caro–Rogers Lemma 2.1, symbol step** (bilinear perturbation bound). Any pairing
`b = ⟨T^* q u, v⟩` obeying the first-order distributional bound of the Lipschitz potential
`q = Δγ^{1/2}/γ^{1/2}` with `A = ‖∇ log γ‖_∞`,
`|b| ≤ (A/2)(‖∇u‖‖v‖ + ‖u‖‖∇v‖) + (A²/4)‖u‖‖v‖`, satisfies
`|b| ≤ 3 (A + A²) M^{-1/2} ‖u‖_{Y^{1/2}} ‖v‖_{Y^{1/2}}` for `1 ≤ M ≤ τ`, with no
smallness condition on `A`. -/
theorem crBilinear_bound {M τ A : ℝ} (hM : 1 ≤ M) (hMτ : M ≤ τ) (hA : 0 ≤ A)
    (κ : ι → R3) (u v : ι → ℂ) (b : ℂ)
    (hb : ‖b‖ₑ ≤ ENNReal.ofReal (A / 2) *
        (coefGradL2 κ u * coefL2 v + coefL2 u * coefGradL2 κ v) +
      ENNReal.ofReal (A ^ 2 / 4) * (coefL2 u * coefL2 v)) :
    ‖b‖ₑ ≤ ENNReal.ofReal (3 * (A + A ^ 2) * (Real.sqrt M)⁻¹) *
      (crYHalf M τ κ u * crYHalf M τ κ v) := by
  have hM0 : 0 < M := lt_of_lt_of_le one_pos hM
  have hτ0 : 0 < τ := lt_of_lt_of_le hM0 hMτ
  set cN := M ^ (-(1 / 4 : ℝ)) * τ ^ (-(1 / 2 : ℝ))
  set cG := Real.sqrt 2 * (τ ^ (1 / 2 : ℝ) * M ^ (-(1 / 4 : ℝ)) + M ^ (1 / 4 : ℝ))
  have hcN : 0 ≤ cN := by positivity
  have hcG : 0 ≤ cG := by positivity
  have hNu := coefL2_le_crYHalf hM0 hτ0 κ u
  have hNv := coefL2_le_crYHalf hM0 hτ0 κ v
  have hGu := coefGradL2_le_crYHalf hM0 hτ0.le κ u
  have hGv := coefGradL2_le_crYHalf hM0 hτ0.le κ v
  set Yu := crYHalf M τ κ u
  set Yv := crYHalf M τ κ v
  have hstep : ‖b‖ₑ ≤ ENNReal.ofReal (A * (cG * cN) + A ^ 2 / 4 * (cN * cN)) * (Yu * Yv) := by
    refine hb.trans ?_
    calc ENNReal.ofReal (A / 2) * (coefGradL2 κ u * coefL2 v + coefL2 u * coefGradL2 κ v) +
          ENNReal.ofReal (A ^ 2 / 4) * (coefL2 u * coefL2 v)
        ≤ ENNReal.ofReal (A / 2) * ((ENNReal.ofReal cG * Yu) * (ENNReal.ofReal cN * Yv) +
            (ENNReal.ofReal cN * Yu) * (ENNReal.ofReal cG * Yv)) +
          ENNReal.ofReal (A ^ 2 / 4) * ((ENNReal.ofReal cN * Yu) * (ENNReal.ofReal cN * Yv)) := by
          gcongr
      _ = ENNReal.ofReal (A * (cG * cN) + A ^ 2 / 4 * (cN * cN)) * (Yu * Yv) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul hA, ENNReal.ofReal_mul hcG,
            ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ A ^ 2 / 4), ENNReal.ofReal_mul hcN]
          have h2 : ENNReal.ofReal A = 2 * ENNReal.ofReal (A / 2) := by
            rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; ring_nf
          rw [h2]; ring
  refine hstep.trans ?_
  gcongr
  -- real arithmetic on the constants
  simp only [cN, cG]
  rw [rpow_neg_quarter hM0.le, rpow_neg_half hτ0.le, rpow_half τ, rpow_quarter hM0.le]
  set p := Real.sqrt (Real.sqrt M)
  set q := Real.sqrt τ
  have hp : 0 < p := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hM0)
  have hq : 0 < q := Real.sqrt_pos.mpr hτ0
  have hp2 : p ^ 2 = Real.sqrt M := Real.sq_sqrt (Real.sqrt_nonneg M)
  have hpq : p ^ 2 ≤ q := by
    rw [hp2]; exact Real.sqrt_le_sqrt hMτ
  have hp1 : 1 ≤ p ^ 2 := by rw [hp2]; exact Real.one_le_sqrt.mpr hM
  have hq1 : 1 ≤ q := Real.one_le_sqrt.mpr (hM.trans hMτ)
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs20 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  -- `cG * cN = √2 (1/p² + 1/q) ≤ 2√2 / p²` and `cN² = 1/(p² q²) ≤ 1/p²`
  have hGN : Real.sqrt 2 * (q * p⁻¹ + p) * (p⁻¹ * q⁻¹) ≤ 3 * (p ^ 2)⁻¹ := by
    have he : Real.sqrt 2 * (q * p⁻¹ + p) * (p⁻¹ * q⁻¹) =
        Real.sqrt 2 * ((p ^ 2)⁻¹ + q⁻¹) := by field_simp
    rw [he]
    have : q⁻¹ ≤ (p ^ 2)⁻¹ := inv_anti₀ (by positivity) hpq
    nlinarith [inv_pos.mpr (pow_pos hp 2)]
  have hNN : p⁻¹ * q⁻¹ * (p⁻¹ * q⁻¹) ≤ (p ^ 2)⁻¹ := by
    have he : p⁻¹ * q⁻¹ * (p⁻¹ * q⁻¹) = (p ^ 2)⁻¹ * (q ^ 2)⁻¹ := by field_simp
    rw [he]
    have : (q ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    nlinarith [inv_pos.mpr (pow_pos hp 2)]
  rw [← hp2]
  have hA2 : 0 ≤ A ^ 2 := sq_nonneg A
  nlinarith [mul_le_mul_of_nonneg_left hGN hA, mul_le_mul_of_nonneg_left hNN hA2,
    inv_pos.mpr (pow_pos hp 2)]

/-- **Lemma 2.1 absorption at fixed `M`**: once `M ≥ 36 (A + A²)²` (Caro–Rogers fix
`M = C R² A⁴`-type sizes), the Lipschitz perturbation is at most half the `Y^{1/2}` product,
for every `τ ≥ M`, with no smallness condition on `A`. -/
theorem crBilinear_absorb {M τ A : ℝ} (hM : 1 ≤ M) (hMτ : M ≤ τ) (hA : 0 ≤ A)
    (hMA : 36 * (A + A ^ 2) ^ 2 ≤ M) (κ : ι → R3) (u v : ι → ℂ) (b : ℂ)
    (hb : ‖b‖ₑ ≤ ENNReal.ofReal (A / 2) *
        (coefGradL2 κ u * coefL2 v + coefL2 u * coefGradL2 κ v) +
      ENNReal.ofReal (A ^ 2 / 4) * (coefL2 u * coefL2 v)) :
    ‖b‖ₑ ≤ ENNReal.ofReal (1 / 2) * (crYHalf M τ κ u * crYHalf M τ κ v) := by
  refine (crBilinear_bound hM hMτ hA κ u v b hb).trans ?_
  gcongr
  have hM0 : 0 < M := lt_of_lt_of_le one_pos hM
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM0
  have h6 : 6 * (A + A ^ 2) ≤ Real.sqrt M := by
    rw [Real.le_sqrt (by positivity) hM0.le]; nlinarith
  rw [← div_eq_mul_inv, div_le_iff₀ hsM]
  linarith

end Norms


/-! ### Lemma 2.2, multiplication by a `1D` factor `f(x₂)` -/

section Lattice

/-- Shifted lattice frequency `κ_{n,τ} = (π/L) n + τ` of the `2L`-periodic Fourier basis. -/
noncomputable def crFreq (L : ℝ) (τv : Fin 3 → ℝ) (n : Fin 3 → ℤ) : R3 :=
  WithLp.toLp 2 (fun j => Real.pi / L * (n j : ℝ) + τv j)

/-- Fourier coefficients of `f(x₂) u(x)` for `f(x₂) = ∑_{j ∈ J} f̂ⱼ e^{i π j x₂ / L}`. -/
noncomputable def crMul2 (J : Finset ℤ) (f : ℤ → ℂ) (u : (Fin 3 → ℤ) → ℂ) (n : Fin 3 → ℤ) : ℂ :=
  ∑ j ∈ J, f j * u (n - Pi.single 2 j)

theorem crFreq_sub_single (L : ℝ) (τv : Fin 3 → ℝ) (n : Fin 3 → ℤ) (j : ℤ) :
    crFreq L τv n 0 = crFreq L τv (n - Pi.single 2 j) 0 ∧
    crFreq L τv n 1 = crFreq L τv (n - Pi.single 2 j) 1 ∧
    crFreq L τv n 2 - crFreq L τv (n - Pi.single 2 j) 2 = Real.pi / L * (j : ℝ) := by
  simp [crFreq, Pi.single_apply]
  ring

theorem eLpNorm_count_comp_sub (g : (Fin 3 → ℤ) → ℂ) (s : Fin 3 → ℤ) :
    eLpNorm (fun n => g (n - s)) 2 Measure.count = eLpNorm g 2 Measure.count :=
  eLpNorm_comp_measurePreserving (g := g) (aesm_count g)
    (measurePreserving_sub_right Measure.count s)

/-- **Caro–Rogers Lemma 2.2, multiplication form**: for `0 < M ≤ τ`,
`‖f(x₂) u‖_{Y^{1/2}} ≤ (∑ⱼ p(j) |f̂ⱼ|) ‖u‖_{Y^{1/2}}` with `p(j) = 2 (1 + (π/L)|j| / M)`. -/
theorem crYHalf_crMul2_le {M τ L : ℝ} (hM : 0 < M) (hMτ : M ≤ τ) (hL : 0 < L)
    (τv : Fin 3 → ℝ) (J : Finset ℤ) (f : ℤ → ℂ) (u : (Fin 3 → ℤ) → ℂ) :
    crYHalf M τ (crFreq L τv) (crMul2 J f u) ≤
      (∑ j ∈ J, ENNReal.ofReal (2 * (1 + Real.pi / L * |(j : ℝ)| / M) * ‖f j‖)) *
        crYHalf M τ (crFreq L τv) u := by
  set w : (Fin 3 → ℤ) → ℂ := fun n => ((Real.sqrt (crMult M τ (crFreq L τv n)) : ℝ) : ℂ)
    with hw
  clear_value w
  have hsplit : (fun n => w n * crMul2 J f u n) =
      ∑ j ∈ J, fun n => w n * (f j * u (n - Pi.single 2 j)) := by
    funext n; simp [crMul2, Finset.mul_sum, Finset.sum_apply]
  unfold crYHalf
  rw [show (fun n => (((Real.sqrt (crMult M τ (crFreq L τv n)) : ℝ) : ℂ)) * crMul2 J f u n) =
      fun n => w n * crMul2 J f u n by rw [hw],
    show (fun n => (((Real.sqrt (crMult M τ (crFreq L τv n)) : ℝ) : ℂ)) * u n) =
      fun n => w n * u n by rw [hw]]
  rw [hsplit, Finset.sum_mul]
  refine (eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun j _ => ?_)
  have hpt : ∀ n, ‖w n * (f j * u (n - Pi.single 2 j))‖ ≤
      (2 * (1 + Real.pi / L * |(j : ℝ)| / M) * ‖f j‖) *
        ‖w (n - Pi.single 2 j) * u (n - Pi.single 2 j)‖ := by
    intro n
    obtain ⟨h0, h1, h2⟩ := crFreq_sub_single L τv n j
    have hr := crMult_le_of_transverse_eq hM hMτ h0 h1
    rw [h2, abs_mul, abs_of_pos (div_pos Real.pi_pos hL)] at hr
    have ht : 0 ≤ 1 + Real.pi / L * |(j : ℝ)| / M := by positivity
    have hsq : Real.sqrt (crMult M τ (crFreq L τv n)) ≤
        2 * (1 + Real.pi / L * |(j : ℝ)| / M) *
          Real.sqrt (crMult M τ (crFreq L τv (n - Pi.single 2 j))) := by
      have := Real.sqrt_le_sqrt hr
      rwa [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        Real.sqrt_sq ht, show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at this
    simp only [hw, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    generalize Real.sqrt (crMult M τ (crFreq L τv n)) = a at hsq ⊢
    generalize Real.sqrt (crMult M τ (crFreq L τv (n - Pi.single 2 j))) = a' at hsq ⊢
    generalize 2 * (1 + Real.pi / L * |(j : ℝ)| / M) = c at hsq ⊢
    have := mul_le_mul_of_nonneg_right hsq
      (mul_nonneg (norm_nonneg (f j)) (norm_nonneg (u (n - Pi.single 2 j))))
    linarith
  have hae : ∀ᵐ n ∂(Measure.count : Measure (Fin 3 → ℤ)),
      ‖w n * (f j * u (n - Pi.single 2 j))‖ ≤
      (2 * (1 + Real.pi / L * |(j : ℝ)| / M) * ‖f j‖) *
        ‖w (n - Pi.single 2 j) * u (n - Pi.single 2 j)‖ := Filter.Eventually.of_forall hpt
  have hm : AEStronglyMeasurable (fun n => w n * (f j * u (n - Pi.single 2 j)))
      (Measure.count : Measure (Fin 3 → ℤ)) := aesm_count _
  have hstep := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm hae 2
  have hsh := eLpNorm_count_comp_sub (fun n => w n * u n) (Pi.single 2 j)
  exact hstep.trans_eq (by rw [hsh])

end Lattice


/-! ## Section 3: Equivalence of the frequency-shifted Caro–Rogers weight with `htWeight3D` -/

section HTEquivalence

/-- Frequency shift `k̃ = (κ₀ - ‖ξ‖/2, κ₁ + σ s, κ₂)` (rotated-frame coordinates) carrying
`AH60`'s eigenvalue `λ_{n,τ}` to the exponentially conjugated symbol at `τ = β(ξ, s)`. -/
noncomputable def crShiftFreq3D (ξ : R3) (s σ L : ℝ) (τv : Fin 3 → ℝ) (n : Fin 3 → ℤ) : R3 :=
  WithLp.toLp 2 ![tauFreq3D L τv n 0 - ‖ξ‖ / 2, tauFreq3D L τv n 1 + σ * s, tauFreq3D L τv n 2]

/-- `AH60`'s eigenvalue is the conjugated symbol at the shifted frequency:
`‖λ_{n,τ}(ξ, s, θ, σ)‖ = |p_β(k̃)|` with `β = cgoBetaND ξ s`. -/
theorem norm_htEig3D_eq_crPlainAbs (ξ : R3) (s θ σ L : ℝ) (hσ : σ ^ 2 = 1)
    (τv : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
    ‖htEig3D ξ s θ σ L τv n‖ = crPlainAbs (cgoBetaND ξ s) (crShiftFreq3D ξ s σ L τv n) := by
  have ⟨he0, he1, he2⟩ := evalRND_rotCgoVec3D_frame ξ s θ σ
  set k := crShiftFreq3D ξ s σ L τv n
  set β := cgoBetaND ξ s
  have hβ : β ^ 2 = s ^ 2 + ‖ξ‖ ^ 2 / 4 := by
    simp only [β, cgoBetaND]; rw [Real.sq_sqrt (by positivity)]
  have hk : ‖k‖ ^ 2 = (tauFreq3D L τv n 0 - ‖ξ‖ / 2) ^ 2 +
      (tauFreq3D L τv n 1 + σ * s) ^ 2 + tauFreq3D L τv n 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [k, crShiftFreq3D, sq_abs]
  have hk2 : k 2 = tauFreq3D L τv n 2 := by simp [k, crShiftFreq3D]
  have hσC : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  have hβC : (β : ℂ) ^ 2 = (s : ℂ) ^ 2 + ((‖ξ‖ : ℝ) : ℂ) ^ 2 / 4 := by exact_mod_cast hβ
  have hval : htEig3D ξ s θ σ L τv n =
      (((‖k‖ ^ 2 - β ^ 2 : ℝ)) : ℂ) + Complex.I * ((2 * σ * β * k 2 : ℝ) : ℂ) := by
    rw [htEig3D_eq_sum, Fin.sum_univ_three, he0, he1, he2, hk, hk2]
    push_cast
    linear_combination (-(s : ℂ) ^ 2) * hσC + hβC
  rw [hval, Complex.norm_eq_sqrt_sq_add_sq]
  unfold crPlainAbs
  congr 1
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have hσ2 : σ ^ 2 = 1 := hσ
  linear_combination (4 * β ^ 2 * k 2 ^ 2) * hσ2

/-- **Caro–Rogers / Haberman–Tataru weight equivalence** (`AH74a` item 4): on the `τ`-shift box,
the frequency-shifted Caro–Rogers symbol at `τ = β` is two-sided equivalent to the square of the
`X^{1/2}_{ζ,τ}` weight `htWeight3D`, with constants depending only on `M` and `L`
(independent of `s`, `β`, `τ`):
`ω_n² / (2 √M) ≤ m_{M,β}(k̃) ≤ √(1/M + M (2L/π)²) ω_n²`. -/
theorem crMult_shift_equiv_htWeight3D (ξ : R3) {s L M : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hM : 0 < M) (θ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) {τv : Fin 3 → ℝ} (hτ : τv ∈ tauBox3D L)
    (n : Fin 3 → ℤ) :
    htWeight3D ξ s θ σ L τv n ^ 2 / (2 * Real.sqrt M) ≤
        crMult M (cgoBetaND ξ s) (crShiftFreq3D ξ s σ L τv n) ∧
      crMult M (cgoBetaND ξ s) (crShiftFreq3D ξ s σ L τv n) ≤
        Real.sqrt (M⁻¹ + M * (2 * L / Real.pi) ^ 2) * htWeight3D ξ s θ σ L τv n ^ 2 := by
  have hβ := cgoBetaND_pos ξ hs
  have hw2 : htWeight3D ξ s θ σ L τv n ^ 2 = ‖htEig3D ξ s θ σ L τv n‖ := by
    unfold htWeight3D; rw [Real.sq_sqrt (norm_nonneg _)]
  rw [hw2, norm_htEig3D_eq_crPlainAbs ξ s θ σ L hσ τv n]
  refine ⟨crPlainAbs_div_le_crMult hM _ _, ?_⟩
  have hgap := norm_htEig3D_ge ξ hs hL θ hσ hτ n
  rw [norm_htEig3D_eq_crPlainAbs ξ s θ σ L hσ τv n] at hgap
  have hg : 0 < Real.pi / (2 * L) * cgoBetaND ξ s := by positivity
  have h := crMult_le_crPlainAbs hM hg _ hgap
  have hc : M * cgoBetaND ξ s ^ 2 / (Real.pi / (2 * L) * cgoBetaND ξ s) ^ 2 =
      M * (2 * L / Real.pi) ^ 2 := by
    field_simp
  rwa [hc] at h

end HTEquivalence

/-! ## Section 4: The `1D` convex-weight Carleman engine (Caro–Rogers Section 4) -/

section Carleman1D

open intervalIntegral


/-- Gradient of the convex Caro–Rogers weight `φ(x₂) = τ x₂ + M x₂² / 2`. -/
noncomputable def crPhiDeriv (τ M x : ℝ) : ℝ := τ + M * x

/-- Conjugated `1D` operator `e^{φ} (-∂² + μ) (e^{-φ} w)` at transverse frequency `μ = |ξ'|²`,
written as `-w'' + 2 φ' w' + (φ'' - φ'² + μ) w` (`φ'' = M`). -/
noncomputable def crConjOp (τ M μ : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (deriv w) x + 2 * crPhiDeriv τ M x * deriv w x +
    (M - crPhiDeriv τ M x ^ 2 + μ) * w x

/-- Symmetric part `S w = -w'' + (μ - φ'²) w`. -/
noncomputable def crSymPart (τ M μ : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (deriv w) x + (μ - crPhiDeriv τ M x ^ 2) * w x

/-- Antisymmetric part `A w = 2 φ' w' + φ'' w`. -/
noncomputable def crAntiPart (τ M : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * crPhiDeriv τ M x * deriv w x + M * w x

theorem crConjOp_eq_add (τ M μ : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    crConjOp τ M μ w x = crSymPart τ M μ w x + crAntiPart τ M w x := by
  unfold crConjOp crSymPart crAntiPart; ring

/-- Boundary flux `F` with `2 S A = F' + 4 M (w')² + 4 M φ'² w²`. -/
noncomputable def crFlux (τ M μ : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  -2 * crPhiDeriv τ M x * deriv w x ^ 2 - 2 * M * w x * deriv w x +
    2 * (μ * crPhiDeriv τ M x - crPhiDeriv τ M x ^ 3) * w x ^ 2

theorem hasDerivAt_crFlux {τ M μ : ℝ} {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) (x : ℝ) :
    HasDerivAt (crFlux τ M μ w)
      (2 * crSymPart τ M μ w x * crAntiPart τ M w x - 4 * M * deriv w x ^ 2 -
        4 * M * crPhiDeriv τ M x ^ 2 * w x ^ 2) x := by
  have h2 : ContDiff ℝ (1 + 1) w := hw.of_le (by norm_num)
  obtain ⟨hdiff, -, hd1⟩ := contDiff_succ_iff_deriv.mp h2
  have hw' : HasDerivAt w (deriv w x) x := (hdiff x).hasDerivAt
  have hd1' : HasDerivAt (deriv w) (deriv (deriv w) x) x :=
    ((hd1.differentiable one_ne_zero) x).hasDerivAt
  have hφ : HasDerivAt (crPhiDeriv τ M) M x := by
    unfold crPhiDeriv
    simpa using ((hasDerivAt_id x).const_mul M).const_add τ
  have hF := ((((hφ.const_mul (-2)).mul (hd1'.pow 2)).sub
      (((hw'.const_mul (2 * M)).mul hd1'))).add
    ((((hφ.const_mul μ).sub (hφ.pow 3)).const_mul 2).mul (hw'.pow 2)))
  unfold crFlux
  convert hF using 1
  unfold crSymPart crAntiPart
  simp only [Pi.pow_apply, Pi.sub_apply, Nat.cast_ofNat]
  norm_num
  ring

/-- **Caro–Rogers convex-weight commutator identity** (`1D`, transverse frequency `μ`): for
`w ∈ C²` with `w = w' = 0` at `±R`,
`‖P w‖² = ‖S w‖² + ‖A w‖² + 4M ‖w'‖² + 4M ‖φ' w‖²` on `[-R, R]`. -/
theorem crConjOp_sq_integral_eq {τ M μ R : ℝ} {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hR0 : w (-R) = 0) (hR1 : w R = 0) (hd0 : deriv w (-R) = 0) (hd1 : deriv w R = 0) :
    ∫ x in (-R)..R, crConjOp τ M μ w x ^ 2 =
      (∫ x in (-R)..R, crSymPart τ M μ w x ^ 2) + (∫ x in (-R)..R, crAntiPart τ M w x ^ 2) +
        4 * M * (∫ x in (-R)..R, deriv w x ^ 2) +
        4 * M * (∫ x in (-R)..R, crPhiDeriv τ M x ^ 2 * w x ^ 2) := by
  have h2 : ContDiff ℝ (1 + 1) w := hw.of_le (by norm_num)
  obtain ⟨-, -, hd1c⟩ := contDiff_succ_iff_deriv.mp h2
  have cw : Continuous w := hw.continuous
  have cd : Continuous (deriv w) := hd1c.continuous
  have cdd : Continuous (deriv (deriv w)) := by
    have h1 : ContDiff ℝ (0 + 1) (deriv w) := hd1c.of_le (by norm_num)
    exact (contDiff_succ_iff_deriv.mp h1).2.2.continuous
  have cφ : Continuous (crPhiDeriv τ M) := by unfold crPhiDeriv; fun_prop
  have cS : Continuous (crSymPart τ M μ w) := by unfold crSymPart; fun_prop
  have cA : Continuous (crAntiPart τ M w) := by unfold crAntiPart; fun_prop
  -- the flux integrates to zero
  have hF : ∫ x in (-R)..R, (2 * crSymPart τ M μ w x * crAntiPart τ M w x -
      4 * M * deriv w x ^ 2 - 4 * M * crPhiDeriv τ M x ^ 2 * w x ^ 2) = 0 := by
    rw [integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_crFlux hw x)
      ((by fun_prop : Continuous fun x => 2 * crSymPart τ M μ w x * crAntiPart τ M w x -
        4 * M * deriv w x ^ 2 - 4 * M * crPhiDeriv τ M x ^ 2 * w x ^ 2).intervalIntegrable _ _)]
    simp [crFlux, hR0, hR1, hd0, hd1]
  have hpt : (fun x => crConjOp τ M μ w x ^ 2) = fun x =>
      (crSymPart τ M μ w x ^ 2 + crAntiPart τ M w x ^ 2 + 4 * M * deriv w x ^ 2 +
        4 * M * (crPhiDeriv τ M x ^ 2 * w x ^ 2)) +
      (2 * crSymPart τ M μ w x * crAntiPart τ M w x -
        4 * M * deriv w x ^ 2 - 4 * M * crPhiDeriv τ M x ^ 2 * w x ^ 2) := by
    funext x; rw [crConjOp_eq_add]; ring
  have ii : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume (-R) R :=
    fun f hf => hf.intervalIntegrable _ _
  rw [hpt, integral_add (ii _ (by fun_prop)) (ii _ (by fun_prop)), hF, add_zero,
    integral_add (ii _ (by fun_prop)) (ii _ (by fun_prop)),
    integral_add (ii _ (by fun_prop)) (ii _ (by fun_prop)),
    integral_add (ii _ (by fun_prop)) (ii _ (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- **Caro–Rogers `1D` convex-weight Carleman estimate** (`L²` level): for
`φ = τ x₂ + M x₂² / 2` with `M ≥ 0`, `2 M R ≤ τ`, transverse frequency `μ`, and `w ∈ C²`
with `w = w' = 0` at `±R`,
`M τ² ‖w‖² + 4M ‖w'‖² + ‖S w‖² + ‖A w‖² ≤ ‖e^{φ}(-∂² + μ)(e^{-φ} w)‖²` on `[-R, R]`. -/
theorem crConvexCarleman1D {τ M μ R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) (hτ : 2 * M * R ≤ τ)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hR0 : w (-R) = 0) (hR1 : w R = 0) (hd0 : deriv w (-R) = 0) (hd1 : deriv w R = 0) :
    M * τ ^ 2 * (∫ x in (-R)..R, w x ^ 2) + 4 * M * (∫ x in (-R)..R, deriv w x ^ 2) +
        (∫ x in (-R)..R, crSymPart τ M μ w x ^ 2) + (∫ x in (-R)..R, crAntiPart τ M w x ^ 2) ≤
      ∫ x in (-R)..R, crConjOp τ M μ w x ^ 2 := by
  rw [crConjOp_sq_integral_eq hw hR0 hR1 hd0 hd1]
  have hφ : ∀ x ∈ Set.Icc (-R) R, τ ^ 2 * w x ^ 2 ≤ 4 * (crPhiDeriv τ M x ^ 2 * w x ^ 2) := by
    intro x hx
    have hlow : τ / 2 ≤ crPhiDeriv τ M x := by
      unfold crPhiDeriv
      have : -(M * R) ≤ M * x := by nlinarith [hx.1]
      linarith
    have hτ0 : 0 ≤ τ := le_trans (by positivity) hτ
    have : τ ^ 2 ≤ 4 * crPhiDeriv τ M x ^ 2 := by nlinarith
    nlinarith [sq_nonneg (w x)]
  have hmono : τ ^ 2 * (∫ x in (-R)..R, w x ^ 2) ≤
      4 * (∫ x in (-R)..R, crPhiDeriv τ M x ^ 2 * w x ^ 2) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    have cw : Continuous w := hw.continuous
    exact integral_mono_on (by linarith) ((by fun_prop : Continuous fun x => τ ^ 2 * w x ^ 2)
      |>.intervalIntegrable _ _) ((by unfold crPhiDeriv; fun_prop :
        Continuous fun x => 4 * (crPhiDeriv τ M x ^ 2 * w x ^ 2)) |>.intervalIntegrable _ _) hφ
  nlinarith [mul_le_mul_of_nonneg_left hmono hM]

/-- The `1D` estimate summed over finitely many transverse Fourier modes `ξ'ᵢ` (frequency
`μᵢ = |ξ'ᵢ|²`): the per-mode form of the `L²`-level `3D` convex-weight Carleman estimate after a
transverse Fourier decomposition `u(x', x₂) = ∑ᵢ e^{i ξ'ᵢ · x'} wᵢ(x₂)`. -/
theorem crConvexCarleman_transverse_sum {ι : Type*} (S : Finset ι) {τ M R : ℝ} (hM : 0 ≤ M)
    (hR : 0 ≤ R) (hτ : 2 * M * R ≤ τ) (μ : ι → ℝ) (w : ι → ℝ → ℝ)
    (hw : ∀ i ∈ S, ContDiff ℝ 2 (w i)) (hR0 : ∀ i ∈ S, w i (-R) = 0) (hR1 : ∀ i ∈ S, w i R = 0)
    (hd0 : ∀ i ∈ S, deriv (w i) (-R) = 0) (hd1 : ∀ i ∈ S, deriv (w i) R = 0) :
    ∑ i ∈ S, (M * τ ^ 2 * (∫ x in (-R)..R, w i x ^ 2) +
        4 * M * (∫ x in (-R)..R, deriv (w i) x ^ 2)) ≤
      ∑ i ∈ S, ∫ x in (-R)..R, crConjOp τ M (μ i) (w i) x ^ 2 := by
  refine Finset.sum_le_sum fun i hi => ?_
  have h := crConvexCarleman1D (μ := μ i) hM hR hτ (hw i hi) (hR0 i hi) (hR1 i hi)
    (hd0 i hi) (hd1 i hi)
  have hS : 0 ≤ ∫ x in (-R)..R, crSymPart τ M (μ i) (w i) x ^ 2 :=
    integral_nonneg (by linarith) fun x _ => sq_nonneg _
  have hA : 0 ≤ ∫ x in (-R)..R, crAntiPart τ M (w i) x ^ 2 :=
    integral_nonneg (by linarith) fun x _ => sq_nonneg _
  linarith

/-- The **Caro–Rogers Proposition 4.1** at one transverse mode (`Y¹` level): with the
`Y¹` symbol read in physical space, `M⁻¹ ‖(-∂² + μ - τ²) w‖² + M⁻¹ τ² ‖w'‖² + M τ² ‖w‖²`, the
convex-weight conjugate controls it with constant `16 R²`, for `1 ≤ M`, `1 ≤ R`, `2 M R ≤ τ`. -/
theorem crConvexCarlemanY1_1D {τ M μ R : ℝ} (hM : 1 ≤ M) (hR : 1 ≤ R) (hτ : 2 * M * R ≤ τ)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hR0 : w (-R) = 0) (hR1 : w R = 0) (hd0 : deriv w (-R) = 0) (hd1 : deriv w R = 0) :
    M⁻¹ * (∫ x in (-R)..R, (-deriv (deriv w) x + (μ - τ ^ 2) * w x) ^ 2) +
        M⁻¹ * τ ^ 2 * (∫ x in (-R)..R, deriv w x ^ 2) + M * τ ^ 2 * (∫ x in (-R)..R, w x ^ 2) ≤
      16 * R ^ 2 * ∫ x in (-R)..R, crConjOp τ M μ w x ^ 2 := by
  have hM0 : 0 ≤ M := by linarith
  have hR0' : 0 ≤ R := by linarith
  have hτ1 : 2 ≤ τ := by nlinarith
  have hτ0 : 0 ≤ τ := by linarith
  have hC := crConvexCarleman1D (μ := μ) hM0 hR0' hτ hw hR0 hR1 hd0 hd1
  have h2 : ContDiff ℝ (1 + 1) w := hw.of_le (by norm_num)
  obtain ⟨-, -, hd1c⟩ := contDiff_succ_iff_deriv.mp h2
  have cw : Continuous w := hw.continuous
  have cd : Continuous (deriv w) := hd1c.continuous
  have cdd : Continuous (deriv (deriv w)) := by
    have h1 : ContDiff ℝ (0 + 1) (deriv w) := hd1c.of_le (by norm_num)
    exact (contDiff_succ_iff_deriv.mp h1).2.2.continuous
  have ii : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume (-R) R :=
    fun f hf => hf.intervalIntegrable _ _
  have hle : -R ≤ R := by linarith
  -- pointwise bounds on `[-R, R]`
  have hlow : ∀ x ∈ Set.Icc (-R) R, τ / 2 ≤ crPhiDeriv τ M x := by
    intro x hx; unfold crPhiDeriv
    have : -(M * R) ≤ M * x := by nlinarith [hx.1]
    linarith
  have hL : ∀ x ∈ Set.Icc (-R) R, (-deriv (deriv w) x + (μ - τ ^ 2) * w x) ^ 2 ≤
      2 * crSymPart τ M μ w x ^ 2 + 25 / 2 * M ^ 2 * R ^ 2 * τ ^ 2 * w x ^ 2 := by
    intro x hx
    have hx1 : |M * x| ≤ M * R := by
      rw [abs_le]; constructor <;> nlinarith [hx.1, hx.2]
    have hx2 : |2 * τ + M * x| ≤ 5 / 2 * τ := by
      rw [abs_le]; constructor <;> nlinarith [hx.1, hx.2]
    have hb : (crPhiDeriv τ M x ^ 2 - τ ^ 2) ^ 2 ≤ 25 / 4 * M ^ 2 * R ^ 2 * τ ^ 2 := by
      have he : crPhiDeriv τ M x ^ 2 - τ ^ 2 = (M * x) * (2 * τ + M * x) := by
        unfold crPhiDeriv; ring
      rw [he, mul_pow]
      have a1 : (M * x) ^ 2 ≤ (M * R) ^ 2 := by
        rw [← sq_abs (M * x)]; exact pow_le_pow_left₀ (abs_nonneg _) hx1 2
      have a2 : (2 * τ + M * x) ^ 2 ≤ (5 / 2 * τ) ^ 2 := by
        rw [← sq_abs (2 * τ + M * x)]; exact pow_le_pow_left₀ (abs_nonneg _) hx2 2
      nlinarith [sq_nonneg (M * x), sq_nonneg (2 * τ + M * x), sq_nonneg (M * R)]
    have he : -deriv (deriv w) x + (μ - τ ^ 2) * w x =
        crSymPart τ M μ w x + (crPhiDeriv τ M x ^ 2 - τ ^ 2) * w x := by
      unfold crSymPart; ring
    rw [he]
    nlinarith [sq_nonneg (crSymPart τ M μ w x - (crPhiDeriv τ M x ^ 2 - τ ^ 2) * w x),
      mul_le_mul_of_nonneg_right hb (sq_nonneg (w x)), sq_nonneg (w x)]
  have hD : ∀ x ∈ Set.Icc (-R) R,
      τ ^ 2 * deriv w x ^ 2 ≤ 2 * crAntiPart τ M w x ^ 2 + 2 * M ^ 2 * w x ^ 2 := by
    intro x hx
    have h1 := hlow x hx
    have : τ ^ 2 ≤ 4 * crPhiDeriv τ M x ^ 2 := by nlinarith
    have he : 2 * crPhiDeriv τ M x * deriv w x = crAntiPart τ M w x - M * w x := by
      unfold crAntiPart; ring
    have h3 : (2 * crPhiDeriv τ M x * deriv w x) ^ 2 ≤
        2 * crAntiPart τ M w x ^ 2 + 2 * M ^ 2 * w x ^ 2 := by
      rw [he]; nlinarith [sq_nonneg (crAntiPart τ M w x + M * w x)]
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg (deriv w x))]
  have cS : Continuous (crSymPart τ M μ w) := by unfold crSymPart crPhiDeriv; fun_prop
  have cA : Continuous (crAntiPart τ M w) := by unfold crAntiPart crPhiDeriv; fun_prop
  have iL := integral_mono_on hle (ii _ (by fun_prop)) (ii _ (by fun_prop)) hL
  have iD := integral_mono_on hle (ii _ (by fun_prop)) (ii _ (by fun_prop)) hD
  rw [integral_add (ii _ (by fun_prop)) (ii _ (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at iL
  rw [integral_add (ii _ (by fun_prop)) (ii _ (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at iD
  set IL := ∫ x in (-R)..R, (-deriv (deriv w) x + (μ - τ ^ 2) * w x) ^ 2
  set ID := ∫ x in (-R)..R, deriv w x ^ 2
  set IW := ∫ x in (-R)..R, w x ^ 2
  set IS := ∫ x in (-R)..R, crSymPart τ M μ w x ^ 2
  set IA := ∫ x in (-R)..R, crAntiPart τ M w x ^ 2
  set IP := ∫ x in (-R)..R, crConjOp τ M μ w x ^ 2
  have pW : 0 ≤ IW := integral_nonneg hle fun x _ => sq_nonneg _
  have pD : 0 ≤ ID := integral_nonneg hle fun x _ => sq_nonneg _
  have pS : 0 ≤ IS := integral_nonneg hle fun x _ => sq_nonneg _
  have pA : 0 ≤ IA := integral_nonneg hle fun x _ => sq_nonneg _
  have hMp : 0 < M := by linarith
  -- multiply through by `M`
  have key : IL + τ ^ 2 * ID + M ^ 2 * τ ^ 2 * IW ≤ M * (16 * R ^ 2 * IP) := by
    have e1 : M ^ 2 * IW ≤ M ^ 2 * τ ^ 2 * IW := by
      have : (1 : ℝ) ≤ τ ^ 2 := by nlinarith
      nlinarith [mul_nonneg (sq_nonneg M) pW]
    have hR2 : (1 : ℝ) ≤ R ^ 2 := by nlinarith
    have hMτW : 0 ≤ M * τ ^ 2 * IW := by positivity
    have hP : M * τ ^ 2 * IW + IS + IA ≤ IP := by nlinarith [mul_nonneg hM0 pD]
    nlinarith [mul_le_mul_of_nonneg_left hP hM0, mul_le_mul_of_nonneg_left hR2 hMτW,
      mul_nonneg hM0 pS, mul_nonneg hM0 pA, mul_le_mul_of_nonneg_left hR2 (mul_nonneg hM0 pS),
      mul_le_mul_of_nonneg_left hR2 (mul_nonneg hM0 pA)]
  have : M⁻¹ * IL + M⁻¹ * τ ^ 2 * ID + M * τ ^ 2 * IW =
      M⁻¹ * (IL + τ ^ 2 * ID + M ^ 2 * τ ^ 2 * IW) := by field_simp
  rw [this]
  calc M⁻¹ * (IL + τ ^ 2 * ID + M ^ 2 * τ ^ 2 * IW) ≤ M⁻¹ * (M * (16 * R ^ 2 * IP)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = 16 * R ^ 2 * IP := by field_simp

/-- **Proposition 4.1, transverse sum**: the `Y¹`-level estimate summed over finitely many
transverse modes `μᵢ = |ξ'ᵢ|²`, i.e. the per-mode Plancherel form of
`‖u‖²_{Y¹} ≤ 16 R² ‖e^{φ}(-Δ)(e^{-φ} u)‖²_{L²}` for `u = ∑ᵢ e^{i ξ'ᵢ · x'} wᵢ(x₂)`. -/
theorem crConvexCarlemanY1_transverse_sum {ι : Type*} (S : Finset ι) {τ M R : ℝ}
    (hM : 1 ≤ M) (hR : 1 ≤ R) (hτ : 2 * M * R ≤ τ) (μ : ι → ℝ) (w : ι → ℝ → ℝ)
    (hw : ∀ i ∈ S, ContDiff ℝ 2 (w i)) (hR0 : ∀ i ∈ S, w i (-R) = 0) (hR1 : ∀ i ∈ S, w i R = 0)
    (hd0 : ∀ i ∈ S, deriv (w i) (-R) = 0) (hd1 : ∀ i ∈ S, deriv (w i) R = 0) :
    ∑ i ∈ S, (M⁻¹ * (∫ x in (-R)..R, (-deriv (deriv (w i)) x + (μ i - τ ^ 2) * w i x) ^ 2) +
        M⁻¹ * τ ^ 2 * (∫ x in (-R)..R, deriv (w i) x ^ 2) +
        M * τ ^ 2 * (∫ x in (-R)..R, w i x ^ 2)) ≤
      16 * R ^ 2 * ∑ i ∈ S, ∫ x in (-R)..R, crConjOp τ M (μ i) (w i) x ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => crConvexCarlemanY1_1D hM hR hτ (hw i hi) (hR0 i hi)
    (hR1 i hi) (hd0 i hi) (hd1 i hi)

end Carleman1D

end MathlibExt.Analysis.Scattering.CaroRogersMultiplierAnd1DCarleman3D
