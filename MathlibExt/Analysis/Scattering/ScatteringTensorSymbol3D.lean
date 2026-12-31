/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Curved 3D Scattering Symmetric 2-Tensor Principal Symbol (BR-T3-SCAT-1)

This file formalizes the principal symbol of the concrete half-space `ℝ³₊` scattering geodesic
X-ray normal operator on symmetric 2-tensors with curved parabolic geodesics
`x(t) = x + x λ̂ t + κ(ω) t²`, `y(t) = y + ω t`, under exponential conjugation `u = e^{-F/x} f`
(`F > 0`).

## Main results

* `rayEval_dScatCurved_eq_zero`: exact curved gauge invariance `v(ξ, η, ω)ᵀ d_F^{curv}(a) = 0`
  (including the curvature term `2 κ(ω) a₀`) for all `F > 0`, all anisotropic bends `(a₁, a₂, b)`,
  and all `(ξ, η, θ)`.
* `inner_dScatCurved_eq_inner_divScatCurved`: exact Hermitian adjoint identity between the curved
  scattering symmetric gradient `dScatCurved` and solenoidal divergence `divScatCurved`.
* `schur3Det_exact_sos`: exact general-anisotropic `(a₁, a₂, b)` sum-of-squares identity for the
  `3 × 3` Schur complement determinant (equivalently the `6 × 6` symbol+solenoidal determinant),
  showing `-2 z³ det(S) = (|z|² + e²)(|z|⁴ + 2 e² |z|² + (e² - 2 a₁ F)² + 4 a₁² ξ² +
  4 a₂² |z|² + 8 a₂² e²) + 8 b² |z|² (|z|² + 2 e²) ≥ |z|⁶`, hence `|det(S)| ≥ |z|³ / 2`
  universally with zero complex zeros and zero bend restrictions.
* `scattering_tensor_symbol_order_minus_one_coercive`: uniform optimal **Order `-1`** ellipticity
  of `scatNormalQuad + gaugePenalty` across all `(ξ, e₁, e₂) ∈ ℝ³` and all positive-definite
  anisotropic bends `κ_min ≤ κ(ω) ≤ κ_max`, with constant depending only on `(F, κ_min, κ_max)`.
* `scatNormalQuadWeighted_bounds` and
  `scattering_tensor_symbol_chiWeighted_order_minus_one_coercive`:
  two-sided comparison and Order `-1` ellipticity for the true frozen `x = 0` normal-operator
  weight `w_χ(κ) = (π / κ) ∫_{-S}^S χ(λ)² exp(F λ² / (2 κ)) dλ` arising from `N = I_F^* χ² I_F`.
* `normalGauge_tangential_symbol_anisotropic_coercive`: companion `3 × 3` tangential normal-gauge
  symbol bound with explicit weights `(|z|⁴/R⁴, 1, |z|²/R²) · R⁻¹` (Orders `(-5, -1, -3)`).

## Honest scope

This module proves the **principal-symbol** algebraic and Fourier-angle ellipticity engine
(`BR-T3-SCAT-1`) on the frozen `x = 0` half-space model `ℝ³₊`, completely standalone off `Mathlib`.
Exact `λ̂`-factorization into `w_χ(κ(θ)) · (1/|z|) e^{-F q²/(2 κ |z|²)} |vᵀ u|²` holds for the
frozen `x = 0` normal operator `N = I_F^* χ² I_F` (the physical-space derivation is formalized in
`SCAT-2`, `ScatteringTensorFrozenOp3D`, while this file proves the symbol-level comparison and
ellipticity). For the normal gauge, the `η ⊗ η` component degenerates by 4 orders to `-5` as
`e ≫ |z|` (consistent with Stefanov–Uhlmann–Vasy 2021's observation that normal gauge is not
elliptic even on tangential-tangential tensors); downstream operator modules `SCAT-2..4` therefore
use the isotropic Order `-1` solenoidal theorem. Connecting this symbol ellipticity to a curved 3D
shell symmetric 2-tensor X-ray injectivity theorem requires the downstream collar/operator modules
(`SCAT-2..6`: frozen normal operator, nested Dirichlet collar, freezing perturbation error, and
layer-stripping assembly).

## References

* G. Uhlmann and A. Vasy, *The inverse problem for the local geodesic ray transform*,
  Invent. Math. 205 (2016), 83–120.
* P. Stefanov, G. Uhlmann, and A. Vasy, *Inverting the local geodesic X-ray transform on tensors*,
  J. Anal. Math. 136 (2018), 151–208.
* P. Stefanov, G. Uhlmann, and A. Vasy, *Local and global boundary rigidity and the geodesic X-ray
  transform in the normal gauge*, Ann. of Math. 194 (2021), 1–95.
-/

@[expose] public section

namespace MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D

open Real MeasureTheory Set Filter

/-! ## Section 1: Core Definitions -/

/-- Frobenius squared norm on `ℂ⁶` (orthonormal `Sym²(ℝ³)` basis:
`(u₀₀, u₁₁, u₂₂, √2 u₀₁, √2 u₀₂, √2 u₁₂)`). -/
noncomputable def normSq6 (u : Fin 6 → ℂ) : ℝ :=
  ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 + ‖u 2‖ ^ 2 + ‖u 3‖ ^ 2 + ‖u 4‖ ^ 2 + ‖u 5‖ ^ 2

/-- Euclidean squared norm on `ℂ³`. -/
noncomputable def normSq3 (v : Fin 3 → ℂ) : ℝ :=
  ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2

lemma normSq6_nonneg (u : Fin 6 → ℂ) : 0 ≤ normSq6 u := by
  unfold normSq6; positivity

lemma normSq3_nonneg (v : Fin 3 → ℂ) : 0 ≤ normSq3 v := by
  unfold normSq3; positivity

/-- Quadratic bend form `κ(ω) = a₁ ω₁² + 2 b ω₁ ω₂ + a₂ ω₂²` along a parabolic curved geodesic. -/
def bendForm (a₁ a₂ b w₁ w₂ : ℝ) : ℝ :=
  a₁ * w₁ ^ 2 + 2 * b * w₁ * w₂ + a₂ * w₂ ^ 2

/-- Complex scattering spectral parameter `z = F - i ξ` (`Re z = F > 0`). -/
def zParam (F ξ : ℝ) : ℂ := ⟨F, -ξ⟩

lemma norm_sq_zParam (F ξ : ℝ) : ‖zParam F ξ‖ ^ 2 = F ^ 2 + ξ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [zParam, sq]

lemma le_norm_zParam {F : ℝ} (hF : 0 < F) (ξ : ℝ) : F ≤ ‖zParam F ξ‖ := by
  have h1 : F ^ 2 ≤ ‖zParam F ξ‖ ^ 2 := by
    rw [norm_sq_zParam]; nlinarith [sq_nonneg ξ]
  nlinarith [norm_nonneg (zParam F ξ)]

lemma zParam_ne_zero {F : ℝ} (hF : 0 < F) (ξ : ℝ) : zParam F ξ ≠ 0 := by
  intro h
  have h1 : ‖zParam F ξ‖ = 0 := by simp [h]
  linarith [le_norm_zParam hF ξ]

lemma norm_zParam_pos {F : ℝ} (hF : 0 < F) (ξ : ℝ) : 0 < ‖zParam F ξ‖ :=
  lt_of_lt_of_le hF (le_norm_zParam hF ξ)

lemma zParam_mul_conj (F ξ : ℝ) :
    zParam F ξ * starRingEnd ℂ (zParam F ξ) = ((‖zParam F ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Exact `λ̂`-independent curved scattering ray vector `v(ξ, η, ω(θ)) ∈ ℂ⁶`. -/
noncomputable def rayVec (F a₁ a₂ b ξ e₁ e₂ θ : ℝ) : Fin 6 → ℂ :=
  let w₁ : ℝ := Real.cos θ
  let w₂ : ℝ := Real.sin θ
  let z : ℂ := zParam F ξ
  let q : ℂ := ((e₁ * w₁ + e₂ * w₂ : ℝ) : ℂ)
  let κ : ℂ := ((bendForm a₁ a₂ b w₁ w₂ : ℝ) : ℂ)
  let c₀ : ℂ := Complex.I * q / z
  let c₀₀ : ℂ := -(q / z) ^ 2 + 2 * κ / z
  let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  fun i => match i with
    | 0 => c₀₀
    | 1 => ((w₁ ^ 2 : ℝ) : ℂ)
    | 2 => ((w₂ ^ 2 : ℝ) : ℂ)
    | 3 => s2 * ((w₁ : ℂ) * c₀)
    | 4 => s2 * ((w₂ : ℂ) * c₀)
    | 5 => s2 * ((w₁ * w₂ : ℝ) : ℂ)

/-- Bilinear pairing `v(ξ, η, ω(θ))ᵀ u` for `u ∈ ℂ⁶`. -/
noncomputable def rayEval (F a₁ a₂ b ξ e₁ e₂ θ : ℝ) (u : Fin 6 → ℂ) : ℂ :=
  let v := rayVec F a₁ a₂ b ξ e₁ e₂ θ
  v 0 * u 0 + v 1 * u 1 + v 2 * u 2 + v 3 * u 3 + v 4 * u 4 + v 5 * u 5

/-- Curved scattering symmetric gradient symbol `d_F^{curv}(ξ, η) : ℂ³ → ℂ⁶` in orthonormal
`Sym²(ℝ³)` coordinates, including the curvature coupling `(2 a₁, 2 a₂, 2 √2 b) a₀`. -/
noncomputable def dScatCurved (F a₁ a₂ b ξ e₁ e₂ : ℝ) (a : Fin 3 → ℂ) : Fin 6 → ℂ :=
  let z : ℂ := zParam F ξ
  let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  fun i => match i with
    | 0 => -z * a 0
    | 1 => 2 * (a₁ : ℂ) * a 0 + Complex.I * (e₁ : ℂ) * a 1
    | 2 => 2 * (a₂ : ℂ) * a 0 + Complex.I * (e₂ : ℂ) * a 2
    | 3 => (Complex.I * (e₁ : ℂ) * a 0 - z * a 1) / s2
    | 4 => (Complex.I * (e₂ : ℂ) * a 0 - z * a 2) / s2
    | 5 => 2 * s2 * (b : ℂ) * a 0 + (Complex.I * (e₂ : ℂ) * a 1 + Complex.I * (e₁ : ℂ) * a 2) / s2

/-- Hermitian adjoint (solenoidal divergence symbol) `(d_F^{curv})^* : ℂ⁶ → ℂ³`. -/
noncomputable def divScatCurved (F a₁ a₂ b ξ e₁ e₂ : ℝ) (u : Fin 6 → ℂ) : Fin 3 → ℂ :=
  let zb : ℂ := starRingEnd ℂ (zParam F ξ)
  let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  fun j => match j with
    | 0 => -zb * u 0 + 2 * (a₁ : ℂ) * u 1 + 2 * (a₂ : ℂ) * u 2 -
        Complex.I * (e₁ : ℂ) / s2 * u 3 - Complex.I * (e₂ : ℂ) / s2 * u 4 +
        2 * s2 * (b : ℂ) * u 5
    | 1 => -Complex.I * (e₁ : ℂ) * u 1 - zb / s2 * u 3 - Complex.I * (e₂ : ℂ) / s2 * u 5
    | 2 => -Complex.I * (e₂ : ℂ) * u 2 - zb / s2 * u 4 - Complex.I * (e₁ : ℂ) / s2 * u 5

/-- Principal symbol quadratic form of the concrete `ℝ³₊` curved scattering normal operator
after exact analytic `λ̂`-factorization. -/
noncomputable def scatNormalQuad (F a₁ a₂ b ξ e₁ e₂ : ℝ) (u : Fin 6 → ℂ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    (1 / ‖zParam F ξ‖) *
      Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
        (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2)) *
      ‖rayEval F a₁ a₂ b ξ e₁ e₂ θ u‖ ^ 2

/-- Order `-1` solenoidal gauge penalty `(‖z‖² + |η|²)^{-3/2} ‖(d_F^{curv})^* u‖²`. -/
noncomputable def gaugePenalty (F a₁ a₂ b ξ e₁ e₂ : ℝ) (u : Fin 6 → ℂ) : ℝ :=
  (1 / Real.sqrt (‖zParam F ξ‖ ^ 2 + e₁ ^ 2 + e₂ ^ 2) ^ 3) *
    normSq3 (divScatCurved F a₁ a₂ b ξ e₁ e₂ u)

/-! ## Section 2: Exact Curved Gauge Invariance, Adjointness, and `SO(2)` Equivariance -/

private lemma sqrt2_sq_complex : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma sqrt2_ne_zero_complex : (((Real.sqrt 2 : ℝ) : ℂ)) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'

/-- **Exact curved scattering gauge invariance**: the curved ray symbol annihilates the range
of `dScatCurved` identically for every `F > 0`, every anisotropic bend `(a₁, a₂, b)`, and
every frequency `(ξ, e₁, e₂, θ)`. -/
theorem rayEval_dScatCurved_eq_zero {F : ℝ} (hF : 0 < F) (a₁ a₂ b ξ e₁ e₂ θ : ℝ)
    (a : Fin 3 → ℂ) :
    rayEval F a₁ a₂ b ξ e₁ e₂ θ (dScatCurved F a₁ a₂ b ξ e₁ e₂ a) = 0 := by
  have hz : zParam F ξ ≠ 0 := zParam_ne_zero hF ξ
  have hs2 : (((Real.sqrt 2 : ℝ) : ℂ)) ≠ 0 := sqrt2_ne_zero_complex
  have hs2sq : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := sqrt2_sq_complex
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  unfold rayEval rayVec dScatCurved bendForm
  dsimp only
  push_cast
  field_simp [hz, hs2]
  ring_nf
  simp only [hs2sq, hI2]
  ring

/-- Exact Hermitian adjoint identity `⟨dScatCurved a, u⟩ = ⟨a, divScatCurved u⟩`. -/
theorem inner_dScatCurved_eq_inner_divScatCurved (F a₁ a₂ b ξ e₁ e₂ : ℝ)
    (a : Fin 3 → ℂ) (u : Fin 6 → ℂ) :
    (∑ i : Fin 6, starRingEnd ℂ (dScatCurved F a₁ a₂ b ξ e₁ e₂ a i) * u i) =
      ∑ j : Fin 3, starRingEnd ℂ (a j) * divScatCurved F a₁ a₂ b ξ e₁ e₂ u j := by
  simp only [Fin.sum_univ_six, Fin.sum_univ_three, dScatCurved, divScatCurved]
  simp only [map_add, map_sub, map_mul, map_div₀, map_neg, Complex.conj_ofReal, Complex.conj_I,
    map_ofNat]
  ring

/-- `SO(2)` rotation of `u ∈ ℂ⁶` in the tangential `(y₁, y₂)` plane by angle `φ`. -/
noncomputable def rotU (φ : ℝ) (u : Fin 6 → ℂ) : Fin 6 → ℂ :=
  let c : ℂ := ((Real.cos φ : ℝ) : ℂ)
  let s : ℂ := ((Real.sin φ : ℝ) : ℂ)
  let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  fun i => match i with
    | 0 => u 0
    | 1 => c ^ 2 * u 1 + s2 * c * s * u 5 + s ^ 2 * u 2
    | 2 => s ^ 2 * u 1 - s2 * c * s * u 5 + c ^ 2 * u 2
    | 3 => c * u 3 + s * u 4
    | 4 => -s * u 3 + c * u 4
    | 5 => -s2 * c * s * u 1 + (c ^ 2 - s ^ 2) * u 5 + s2 * c * s * u 2

/-- Rotated anisotropic bend coefficients `(a₁', a₂', b')` under `ω ↦ R_φ ω`. -/
noncomputable def rotA1 (φ a₁ a₂ b : ℝ) : ℝ :=
  Real.cos φ ^ 2 * a₁ + 2 * Real.cos φ * Real.sin φ * b + Real.sin φ ^ 2 * a₂

noncomputable def rotA2 (φ a₁ a₂ b : ℝ) : ℝ :=
  Real.sin φ ^ 2 * a₁ - 2 * Real.cos φ * Real.sin φ * b + Real.cos φ ^ 2 * a₂

noncomputable def rotB (φ a₁ a₂ b : ℝ) : ℝ :=
  -Real.cos φ * Real.sin φ * a₁ + (Real.cos φ ^ 2 - Real.sin φ ^ 2) * b +
    Real.cos φ * Real.sin φ * a₂

private lemma normSq_add_normSq_rot2 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (x y : ℂ) :
    ‖(c : ℂ) * x + (s : ℂ) * y‖ ^ 2 + ‖-(s : ℂ) * x + (c : ℂ) * y‖ ^ 2 =
      ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im]
  linear_combination (x.re ^ 2 + x.im ^ 2 + y.re ^ 2 + y.im ^ 2) * hcs

lemma normSq6_rotU (φ : ℝ) (u : Fin 6 → ℂ) : normSq6 (rotU φ u) = normSq6 u := by
  have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hs2c : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by linarith only [hcs]
  have hs4c : Real.sin φ ^ 4 = (1 - Real.cos φ ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs2c]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  unfold normSq6 rotU
  dsimp only
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]
  ring_nf
  simp only [hs2, hs2c, hs4c]
  ring

lemma bendForm_rot (φ a₁ a₂ b θ : ℝ) :
    bendForm (rotA1 φ a₁ a₂ b) (rotA2 φ a₁ a₂ b) (rotB φ a₁ a₂ b)
        (Real.cos θ) (Real.sin θ) =
      bendForm a₁ a₂ b (Real.cos (θ + φ)) (Real.sin (θ + φ)) := by
  unfold bendForm rotA1 rotA2 rotB
  rw [Real.cos_add, Real.sin_add]
  ring

lemma rayEval_rot (F a₁ a₂ b ξ e φ θ : ℝ) (u : Fin 6 → ℂ) :
    rayEval F (rotA1 φ a₁ a₂ b) (rotA2 φ a₁ a₂ b) (rotB φ a₁ a₂ b) ξ e 0 θ (rotU φ u) =
      rayEval F a₁ a₂ b ξ (e * Real.cos φ) (e * Real.sin φ) (θ + φ) u := by
  have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hs2 : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := sqrt2_sq_complex
  have hq : e * Real.cos θ + 0 * Real.sin θ =
      e * Real.cos φ * Real.cos (θ + φ) + e * Real.sin φ * Real.sin (θ + φ) := by
    rw [Real.cos_add, Real.sin_add]
    linear_combination -e * Real.cos θ * hcs
  have hb := bendForm_rot φ a₁ a₂ b θ
  unfold rayEval rayVec rotU
  dsimp only
  rw [hq, hb, Real.cos_add, Real.sin_add]
  push_cast
  ring_nf
  simp only [hs2]
  ring

lemma normSq3_divScatCurved_rot (F a₁ a₂ b ξ e φ : ℝ) (u : Fin 6 → ℂ) :
    normSq3 (divScatCurved F (rotA1 φ a₁ a₂ b) (rotA2 φ a₁ a₂ b) (rotB φ a₁ a₂ b) ξ e 0
        (rotU φ u)) =
      normSq3 (divScatCurved F a₁ a₂ b ξ (e * Real.cos φ) (e * Real.sin φ) u) := by
  have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hs2 : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := sqrt2_sq_complex
  have hs2_3 : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 3 = 2 * ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [pow_succ, hs2]
  have hs2ne : (((Real.sqrt 2 : ℝ) : ℂ)) ≠ 0 := sqrt2_ne_zero_complex
  set g := divScatCurved F a₁ a₂ b ξ (e * Real.cos φ) (e * Real.sin φ) u
  set g' := divScatCurved F (rotA1 φ a₁ a₂ b) (rotA2 φ a₁ a₂ b) (rotB φ a₁ a₂ b) ξ e 0
    (rotU φ u)
  have h0 : g' 0 = g 0 := by
    have hsC : Complex.sin (φ : ℂ) ^ 2 = 1 - Complex.cos (φ : ℂ) ^ 2 := by
      linear_combination Complex.cos_sq_add_sin_sq (φ : ℂ)
    have hs3C : Complex.sin (φ : ℂ) ^ 3 =
        Complex.sin (φ : ℂ) * (1 - Complex.cos (φ : ℂ) ^ 2) := by
      rw [pow_succ, hsC]; ring
    have hs4C : Complex.sin (φ : ℂ) ^ 4 = (1 - Complex.cos (φ : ℂ) ^ 2) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsC]
    simp only [g', g, divScatCurved, rotU, rotA1, rotA2, rotB]
    push_cast
    field_simp [hs2ne]
    ring_nf
    simp only [hs2, hs2_3, hsC, hs3C, hs4C]
    ring
  have h1 : g' 1 = (Real.cos φ : ℂ) * g 1 + (Real.sin φ : ℂ) * g 2 := by
    simp only [g', g, divScatCurved, rotU]
    push_cast
    field_simp [hs2ne]
    ring_nf
    simp only [hs2]
    ring
  have h2 : g' 2 = -(Real.sin φ : ℂ) * g 1 + (Real.cos φ : ℂ) * g 2 := by
    simp only [g', g, divScatCurved, rotU]
    push_cast
    field_simp [hs2ne]
    ring_nf
  unfold normSq3
  rw [h0, h1, h2, add_assoc, normSq_add_normSq_rot2 (Real.cos φ) (Real.sin φ) hcs (g 1) (g 2),
    ← add_assoc]

lemma scatNormalQuad_rot (F a₁ a₂ b ξ e φ : ℝ) (u : Fin 6 → ℂ) :
    scatNormalQuad F (rotA1 φ a₁ a₂ b) (rotA2 φ a₁ a₂ b) (rotB φ a₁ a₂ b) ξ e 0 (rotU φ u) =
      scatNormalQuad F a₁ a₂ b ξ (e * Real.cos φ) (e * Real.sin φ) u := by
  unfold scatNormalQuad
  let F_int : ℝ → ℝ := fun θ =>
    (1 / ‖zParam F ξ‖) *
      Real.exp (-(F * (e * Real.cos φ * Real.cos θ + e * Real.sin φ * Real.sin θ) ^ 2) /
        (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2)) *
      ‖rayEval F a₁ a₂ b ξ (e * Real.cos φ) (e * Real.sin φ) θ u‖ ^ 2
  have hper : Function.Periodic F_int (2 * Real.pi) := by
    intro θ
    simp only [F_int, Real.cos_add_two_pi, Real.sin_add_two_pi, rayEval, rayVec, bendForm]
  have hcongr : ∀ θ : ℝ,
      (1 / ‖zParam F ξ‖) *
        Real.exp (-(F * (e * Real.cos θ + 0 * Real.sin θ) ^ 2) /
          (2 * bendForm (rotA1 φ a₁ a₂ b) (rotA2 φ a₁ a₂ b) (rotB φ a₁ a₂ b)
            (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2)) *
        ‖rayEval F (rotA1 φ a₁ a₂ b) (rotA2 φ a₁ a₂ b) (rotB φ a₁ a₂ b) ξ e 0 θ
            (rotU φ u)‖ ^ 2 = F_int (θ + φ) := by
    intro θ
    have hq : e * Real.cos θ + 0 * Real.sin θ =
        e * Real.cos φ * Real.cos (θ + φ) + e * Real.sin φ * Real.sin (θ + φ) := by
      rw [Real.cos_add, Real.sin_add]
      linear_combination -e * Real.cos θ * Real.cos_sq_add_sin_sq φ
    dsimp only [F_int]
    rw [hq, bendForm_rot, rayEval_rot]
  simp_rw [hcongr]
  rw [intervalIntegral.integral_comp_add_right F_int φ]
  have hshift := hper.intervalIntegral_add_eq (0 + φ) 0
  simpa [add_comm, F_int] using hshift

/-! ## Section 3: Exact General-Anisotropic `3 × 3` Schur Complement & Sum-of-Squares Determinant -/

/-- Exact trigonometric coefficients of `rayEval` in the rotated frame `η = (e, 0)`. -/
noncomputable def coeffA (F a₁ ξ e : ℝ) (u : Fin 6 → ℂ) : ℂ :=
  let z := zParam F ξ
  (-(e / z) ^ 2 + 2 * (a₁ : ℂ) / z) * u 0 + u 1 +
    ((Real.sqrt 2 : ℝ) : ℂ) * Complex.I * (e : ℂ) / z * u 3

noncomputable def coeffB (F b ξ e : ℝ) (u : Fin 6 → ℂ) : ℂ :=
  let z := zParam F ξ
  2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) / z * u 0 + Complex.I * (e : ℂ) / z * u 4 + u 5

noncomputable def coeffC (F a₂ ξ : ℝ) (u : Fin 6 → ℂ) : ℂ :=
  2 * (a₂ : ℂ) / zParam F ξ * u 0 + u 2

lemma rayEval_rotated_eq_trig (F a₁ a₂ b ξ e θ : ℝ) (u : Fin 6 → ℂ) :
    rayEval F a₁ a₂ b ξ e 0 θ u =
      coeffA F a₁ ξ e u * ((Real.cos θ ^ 2 : ℝ) : ℂ) +
      ((Real.sqrt 2 : ℝ) : ℂ) * coeffB F b ξ e u * ((Real.cos θ * Real.sin θ : ℝ) : ℂ) +
      coeffC F a₂ ξ u * ((Real.sin θ ^ 2 : ℝ) : ℂ) := by
  have hs2 : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := sqrt2_sq_complex
  unfold rayEval rayVec coeffA coeffB coeffC bendForm
  dsimp only
  push_cast
  ring_nf
  simp only [hs2]
  ring

/-- Entries of the `3 × 3` arrow-structured Schur complement eliminating `(u₁, u₂, u₅)`. -/
noncomputable def schurS00 (F a₁ a₂ b ξ e : ℝ) : ℂ :=
  let z := zParam F ξ;
  -starRingEnd ℂ z - 2 * (a₁ : ℂ) * (-(e / z) ^ 2 + 2 * (a₁ : ℂ) / z) -
    4 * (a₂ : ℂ) ^ 2 / z - 8 * (b : ℂ) ^ 2 / z

noncomputable def schurS01 (F a₁ ξ e : ℝ) : ℂ :=
  let z := zParam F ξ
  let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ);
  -2 * (a₁ : ℂ) * (s2 * Complex.I * (e : ℂ) / z) - Complex.I * (e : ℂ) / s2

noncomputable def schurS02 (F b ξ e : ℝ) : ℂ :=
  -2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) * (Complex.I * (e : ℂ) / zParam F ξ)

noncomputable def schurS10 (F a₁ ξ e : ℝ) : ℂ :=
  let z := zParam F ξ;
  Complex.I * (e : ℂ) * (-(e / z) ^ 2 + 2 * (a₁ : ℂ) / z)

noncomputable def schurS11 (F ξ e : ℝ) : ℂ :=
  let z := zParam F ξ
  let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ);
  -(s2 * (e : ℂ) ^ 2 / z + starRingEnd ℂ z / s2)

noncomputable def schurS20 (F b ξ e : ℝ) : ℂ :=
  2 * Complex.I * (e : ℂ) * (b : ℂ) / zParam F ξ

noncomputable def schurS22 (F ξ e : ℝ) : ℂ :=
  let z := zParam F ξ
  let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ);
  -(starRingEnd ℂ z / s2 + (e : ℂ) ^ 2 / (s2 * z))

/-- Arrow-matrix `3 × 3` Schur determinant (only 3 products!). -/
noncomputable def schur3Det (F a₁ a₂ b ξ e : ℝ) : ℂ :=
  schurS00 F a₁ a₂ b ξ e * schurS11 F ξ e * schurS22 F ξ e -
  schurS01 F a₁ ξ e * schurS10 F a₁ ξ e * schurS22 F ξ e -
  schurS02 F b ξ e * schurS20 F b ξ e * schurS11 F ξ e

/-- **Exact general-anisotropic `(a₁, a₂, b)` sum-of-squares determinant identity**:
`-2 z³ det(S)` is a purely real nonnegative sum of squares bounded below by `‖z‖⁶` for ALL
`F > 0`, ALL `(ξ, e) ∈ ℝ²`, and ALL `(a₁, a₂, b) ∈ ℝ³` (including nonzero off-diagonal `b`). -/
theorem schur3Det_exact_sos {F : ℝ} (hF : 0 < F) (a₁ a₂ b ξ e : ℝ) :
    -2 * zParam F ξ ^ 3 * schur3Det F a₁ a₂ b ξ e =
      (((‖zParam F ξ‖ ^ 2 + e ^ 2) *
          (‖zParam F ξ‖ ^ 4 + 2 * e ^ 2 * ‖zParam F ξ‖ ^ 2 + (e ^ 2 - 2 * a₁ * F) ^ 2 +
            4 * a₁ ^ 2 * ξ ^ 2 + 4 * a₂ ^ 2 * ‖zParam F ξ‖ ^ 2 + 8 * a₂ ^ 2 * e ^ 2) +
        8 * b ^ 2 * ‖zParam F ξ‖ ^ 2 * (‖zParam F ξ‖ ^ 2 + 2 * e ^ 2) : ℝ) : ℂ) := by
  have hz : zParam F ξ ≠ 0 := zParam_ne_zero hF ξ
  have hs2 : (((Real.sqrt 2 : ℝ) : ℂ)) ≠ 0 := sqrt2_ne_zero_complex
  have hs2sq : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := sqrt2_sq_complex
  have hs2_4 : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs2sq]; norm_num
  have hzn : (‖zParam F ξ‖ ^ 2 : ℝ) = F ^ 2 + ξ ^ 2 := norm_sq_zParam F ξ
  have hzn4 : (‖zParam F ξ‖ ^ 4 : ℝ) = (F ^ 2 + ξ ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hzn]
  have hzb : starRingEnd ℂ (zParam F ξ) = (F : ℂ) + Complex.I * (ξ : ℂ) := by
    apply Complex.ext <;> simp [zParam]
  have hze : zParam F ξ = (F : ℂ) - Complex.I * (ξ : ℂ) := by
    apply Complex.ext <;> simp [zParam]
  unfold schur3Det schurS00 schurS01 schurS02 schurS10 schurS11 schurS20 schurS22
  rw [hzn, hzn4]
  field_simp [hz, hs2]
  rw [hzb, hze]
  push_cast
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
  have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hI2]; norm_num
  have hI5 : (Complex.I : ℂ) ^ 5 = Complex.I := by rw [pow_succ, hI4, one_mul]
  have hI6 : (Complex.I : ℂ) ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hI2]; norm_num
  have hI7 : (Complex.I : ℂ) ^ 7 = -Complex.I := by rw [pow_succ, hI6]; ring
  ring_nf
  simp only [hs2sq, hs2_4, hI2, hI3, hI4, hI5, hI6, hI7]
  ring

/-- Universal determinant lower bound `‖z‖³ / 2 ≤ ‖schur3Det‖`,
independent of `(ξ, e, a₁, a₂, b)`. -/
theorem norm_schur3Det_ge {F : ℝ} (hF : 0 < F) (a₁ a₂ b ξ e : ℝ) :
    ‖zParam F ξ‖ ^ 3 / 2 ≤ ‖schur3Det F a₁ a₂ b ξ e‖ := by
  have hzpos : 0 < ‖zParam F ξ‖ := norm_zParam_pos hF ξ
  have hrest : 0 ≤ 2 * e ^ 2 * ‖zParam F ξ‖ ^ 2 + (e ^ 2 - 2 * a₁ * F) ^ 2 +
      4 * a₁ ^ 2 * ξ ^ 2 + 4 * a₂ ^ 2 * ‖zParam F ξ‖ ^ 2 + 8 * a₂ ^ 2 * e ^ 2 := by positivity
  have hB : 0 ≤ 8 * b ^ 2 * ‖zParam F ξ‖ ^ 2 * (‖zParam F ξ‖ ^ 2 + 2 * e ^ 2) := by positivity
  have hreal : ‖zParam F ξ‖ ^ 6 ≤
      (‖zParam F ξ‖ ^ 2 + e ^ 2) *
          (‖zParam F ξ‖ ^ 4 + 2 * e ^ 2 * ‖zParam F ξ‖ ^ 2 + (e ^ 2 - 2 * a₁ * F) ^ 2 +
            4 * a₁ ^ 2 * ξ ^ 2 + 4 * a₂ ^ 2 * ‖zParam F ξ‖ ^ 2 + 8 * a₂ ^ 2 * e ^ 2) +
        8 * b ^ 2 * ‖zParam F ξ‖ ^ 2 * (‖zParam F ξ‖ ^ 2 + 2 * e ^ 2) := by
    nlinarith only [hrest, hB, sq_nonneg e, sq_nonneg (‖zParam F ξ‖ ^ 2), sq_nonneg ‖zParam F ξ‖]
  have hnorm : ‖-2 * zParam F ξ ^ 3 * schur3Det F a₁ a₂ b ξ e‖ =
      2 * ‖zParam F ξ‖ ^ 3 * ‖schur3Det F a₁ a₂ b ξ e‖ := by
    simp [norm_pow]
  have hrhs_nn : 0 ≤ (‖zParam F ξ‖ ^ 2 + e ^ 2) *
      (‖zParam F ξ‖ ^ 4 + 2 * e ^ 2 * ‖zParam F ξ‖ ^ 2 + (e ^ 2 - 2 * a₁ * F) ^ 2 +
        4 * a₁ ^ 2 * ξ ^ 2 + 4 * a₂ ^ 2 * ‖zParam F ξ‖ ^ 2 + 8 * a₂ ^ 2 * e ^ 2) +
      8 * b ^ 2 * ‖zParam F ξ‖ ^ 2 * (‖zParam F ξ‖ ^ 2 + 2 * e ^ 2) := by positivity
  have hge : ‖zParam F ξ‖ ^ 6 ≤ 2 * ‖zParam F ξ‖ ^ 3 * ‖schur3Det F a₁ a₂ b ξ e‖ := by
    rw [← hnorm, schur3Det_exact_sos hF, Complex.norm_real, Real.norm_of_nonneg hrhs_nn]
    exact hreal
  have hz3 : 0 < ‖zParam F ξ‖ ^ 3 := pow_pos hzpos 3
  nlinarith only [hge, hz3]

lemma norm_schurS11_ge {F : ℝ} (hF : 0 < F) (ξ e : ℝ) :
    ‖zParam F ξ‖ / Real.sqrt 2 ≤ ‖schurS11 F ξ e‖ := by
  have hz : zParam F ξ ≠ 0 := zParam_ne_zero hF ξ
  have hs2 : (((Real.sqrt 2 : ℝ) : ℂ)) ≠ 0 := sqrt2_ne_zero_complex
  have hs2sq : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := sqrt2_sq_complex
  have hmul : -(((Real.sqrt 2 : ℝ) : ℂ) * zParam F ξ) * schurS11 F ξ e =
      ((‖zParam F ξ‖ ^ 2 + 2 * e ^ 2 : ℝ) : ℂ) := by
    unfold schurS11
    field_simp [hz, hs2]
    rw [zParam_mul_conj F ξ]
    push_cast
    rw [hs2sq]; ring
  have hn := congrArg norm hmul
  simp only [norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2),
    Real.norm_of_nonneg (by positivity : 0 ≤ ‖zParam F ξ‖ ^ 2 + 2 * e ^ 2)] at hn
  have hle : ‖zParam F ξ‖ ^ 2 ≤ Real.sqrt 2 * ‖zParam F ξ‖ * ‖schurS11 F ξ e‖ := by
    rw [hn]; nlinarith only [sq_nonneg e]
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  have hzp : 0 < ‖zParam F ξ‖ := norm_zParam_pos hF ξ
  nlinarith only [hle, hzp]

lemma norm_schurS22_ge {F : ℝ} (hF : 0 < F) (ξ e : ℝ) :
    ‖zParam F ξ‖ / Real.sqrt 2 ≤ ‖schurS22 F ξ e‖ := by
  have hz : zParam F ξ ≠ 0 := zParam_ne_zero hF ξ
  have hs2 : (((Real.sqrt 2 : ℝ) : ℂ)) ≠ 0 := sqrt2_ne_zero_complex
  have hmul : -(((Real.sqrt 2 : ℝ) : ℂ) * zParam F ξ) * schurS22 F ξ e =
      ((‖zParam F ξ‖ ^ 2 + e ^ 2 : ℝ) : ℂ) := by
    unfold schurS22
    field_simp [hz, hs2]
    rw [zParam_mul_conj F ξ]
    push_cast; ring
  have hn := congrArg norm hmul
  simp only [norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2),
    Real.norm_of_nonneg (by positivity : 0 ≤ ‖zParam F ξ‖ ^ 2 + e ^ 2)] at hn
  have hle : ‖zParam F ξ‖ ^ 2 ≤ Real.sqrt 2 * ‖zParam F ξ‖ * ‖schurS22 F ξ e‖ := by
    rw [hn]; nlinarith only [sq_nonneg e]
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  have hzp : 0 < ‖zParam F ξ‖ := norm_zParam_pos hF ξ
  nlinarith only [hle, hzp]

/-- Exact `3 × 3` Schur linear system satisfied by `(u 0, u 3, u 4)`. -/
private lemma schur_system_eqs {F : ℝ} (hF : 0 < F) (a₁ a₂ b ξ e : ℝ) (u : Fin 6 → ℂ) :
    let A := coeffA F a₁ ξ e u
    let B := coeffB F b ξ e u
    let C := coeffC F a₂ ξ u
    let g := divScatCurved F a₁ a₂ b ξ e 0 u
    let r₀ := g 0 - 2 * (a₁ : ℂ) * A - 2 * (a₂ : ℂ) * C -
      2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) * B
    let r₁ := g 1 + Complex.I * (e : ℂ) * A
    let r₂ := g 2 + Complex.I * (e : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * B
    schurS00 F a₁ a₂ b ξ e * u 0 + schurS01 F a₁ ξ e * u 3 + schurS02 F b ξ e * u 4 = r₀ ∧
    schurS10 F a₁ ξ e * u 0 + schurS11 F ξ e * u 3 = r₁ ∧
    schurS20 F b ξ e * u 0 + schurS22 F ξ e * u 4 = r₂ := by
  have hz : zParam F ξ ≠ 0 := zParam_ne_zero hF ξ
  have hs2 : (((Real.sqrt 2 : ℝ) : ℂ)) ≠ 0 := sqrt2_ne_zero_complex
  have hs2sq : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := sqrt2_sq_complex
  have hs2_3 : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 3 = 2 * ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [pow_succ, hs2sq]
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  refine ⟨?_, ?_, ?_⟩
  · unfold schurS00 schurS01 schurS02 coeffA coeffB coeffC divScatCurved
    dsimp only; push_cast; field_simp [hz, hs2]; ring_nf; simp only [hs2sq, hs2_3]; ring
  · unfold schurS10 schurS11 coeffA divScatCurved
    dsimp only; push_cast; field_simp [hz, hs2]; ring_nf; simp only [hs2sq, hI2]; ring
  · unfold schurS20 schurS22 coeffB divScatCurved
    dsimp only; push_cast; field_simp [hz, hs2]; ring_nf; simp only [hI2]; ring

/-- Scalar elimination identity for `u 0` directly from the arrow Schur system. -/
private lemma schur_elim_u0 {F : ℝ} (hF : 0 < F) (a₁ a₂ b ξ e : ℝ) (u : Fin 6 → ℂ) :
    let A := coeffA F a₁ ξ e u
    let B := coeffB F b ξ e u
    let C := coeffC F a₂ ξ u
    let g := divScatCurved F a₁ a₂ b ξ e 0 u
    let r₀ := g 0 - 2 * (a₁ : ℂ) * A - 2 * (a₂ : ℂ) * C -
      2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) * B
    let r₁ := g 1 + Complex.I * (e : ℂ) * A
    let r₂ := g 2 + Complex.I * (e : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * B
    schur3Det F a₁ a₂ b ξ e * u 0 =
      schurS11 F ξ e * schurS22 F ξ e * r₀ -
      schurS01 F a₁ ξ e * schurS22 F ξ e * r₁ -
      schurS02 F b ξ e * schurS11 F ξ e * r₂ := by
  obtain ⟨h0, h1, h2⟩ := schur_system_eqs hF a₁ a₂ b ξ e u
  unfold schur3Det
  linear_combination
    schurS11 F ξ e * schurS22 F ξ e * h0 -
    schurS01 F a₁ ξ e * schurS22 F ξ e * h1 -
    schurS02 F b ξ e * schurS11 F ξ e * h2

/-! ## Section 4: Exact 1D Trig, Legendre, and `sin`-Substitution Lemmas -/

private lemma sin_eight_pi : Real.sin (4 * (2 * Real.pi)) = 0 := by
  have : 4 * (2 * Real.pi) = ((8 : ℕ) : ℝ) * Real.pi := by norm_num; ring
  rw [this, Real.sin_nat_mul_pi]

private lemma arcsin_half_eq : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
  rw [← Real.sin_pi_div_six,
    Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

private lemma integral_cos_pow_four :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 4 = 3 * Real.pi / 4 := by
  have h1 : ∀ θ : ℝ, Real.cos θ ^ 4 = Real.cos θ ^ 2 - Real.sin θ ^ 2 * Real.cos θ ^ 2 := by
    intro θ; have hcs := Real.sin_sq_add_cos_sq θ; nlinarith only [hcs]
  simp_rw [h1]
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _),
    integral_cos_sq, integral_sin_sq_mul_cos_sq]
  simp [sin_eight_pi]; ring

private lemma integral_sin_pow_four :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 4 = 3 * Real.pi / 4 := by
  have h1 : ∀ θ : ℝ, Real.sin θ ^ 4 = Real.sin θ ^ 2 - Real.sin θ ^ 2 * Real.cos θ ^ 2 := by
    intro θ; have hcs := Real.sin_sq_add_cos_sq θ; nlinarith only [hcs]
  simp_rw [h1]
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _),
    integral_sin_sq, integral_sin_sq_mul_cos_sq]
  simp [sin_eight_pi]; ring

private lemma integral_cos_cube_mul_sin :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 3 * Real.sin θ = 0 := by
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t => -(Real.cos t ^ 4 / 4)) (Real.cos θ ^ 3 * Real.sin θ) θ := by
    intro θ _
    have h := ((Real.hasDerivAt_cos θ).pow 4).div_const 4 |>.neg
    convert h using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp

private lemma integral_sin_cube_mul_cos :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.sin θ ^ 3 = 0 := by
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t => Real.sin t ^ 4 / 4) (Real.cos θ * Real.sin θ ^ 3) θ := by
    intro θ _
    have h := ((Real.hasDerivAt_sin θ).pow 4).div_const 4
    convert h using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp

private lemma integral_sin_sq_cos_sq_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 2 * Real.cos θ ^ 2 = Real.pi / 4 := by
  rw [integral_sin_sq_mul_cos_sq]
  simp [sin_eight_pi]; ring

private lemma integral_quad_trig_real_ge (a b c : ℝ) :
    Real.pi / 2 * (a ^ 2 + b ^ 2 + c ^ 2) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (a * Real.cos θ ^ 2 + Real.sqrt 2 * b * (Real.cos θ * Real.sin θ) +
          c * Real.sin θ ^ 2) ^ 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hexp : ∀ θ : ℝ,
      (a * Real.cos θ ^ 2 + Real.sqrt 2 * b * (Real.cos θ * Real.sin θ) +
        c * Real.sin θ ^ 2) ^ 2 =
      a ^ 2 * Real.cos θ ^ 4 + c ^ 2 * Real.sin θ ^ 4 +
      (2 * a * c + 2 * b ^ 2) * (Real.sin θ ^ 2 * Real.cos θ ^ 2) +
      (2 * Real.sqrt 2 * a * b) * (Real.cos θ ^ 3 * Real.sin θ) +
      (2 * Real.sqrt 2 * b * c) * (Real.cos θ * Real.sin θ ^ 3) := fun θ => by
    ring_nf; rw [hs2]; ring
  simp_rw [hexp]
  have hi1 : IntervalIntegrable (fun θ => a ^ 2 * Real.cos θ ^ 4) volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ => c ^ 2 * Real.sin θ ^ 4) volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi3 : IntervalIntegrable
      (fun θ => (2 * a * c + 2 * b ^ 2) * (Real.sin θ ^ 2 * Real.cos θ ^ 2))
      volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi4 : IntervalIntegrable
      (fun θ => (2 * Real.sqrt 2 * a * b) * (Real.cos θ ^ 3 * Real.sin θ))
      volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi5 : IntervalIntegrable
      (fun θ => (2 * Real.sqrt 2 * b * c) * (Real.cos θ * Real.sin θ ^ 3))
      volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (((hi1.add hi2).add hi3).add hi4) hi5,
    intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
    intervalIntegral.integral_add (hi1.add hi2) hi3,
    intervalIntegral.integral_add hi1 hi2]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [integral_cos_pow_four, integral_sin_pow_four, integral_sin_sq_cos_sq_two_pi,
    integral_cos_cube_mul_sin, integral_sin_cube_mul_cos]
  nlinarith only [Real.pi_pos, sq_nonneg (a + c)]

/-- Exact Fourier-angle coercivity on `[0, 2π]` for complex quadratic trig polynomials. -/
theorem integral_quad_trig_ge (A B C : ℂ) :
    Real.pi / 2 * (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖A * ((Real.cos θ ^ 2 : ℝ) : ℂ) +
          ((Real.sqrt 2 : ℝ) : ℂ) * B * ((Real.cos θ * Real.sin θ : ℝ) : ℂ) +
          C * ((Real.sin θ ^ 2 : ℝ) : ℂ)‖ ^ 2 := by
  have hre : ∀ θ : ℝ,
      ‖A * ((Real.cos θ ^ 2 : ℝ) : ℂ) +
        ((Real.sqrt 2 : ℝ) : ℂ) * B * ((Real.cos θ * Real.sin θ : ℝ) : ℂ) +
        C * ((Real.sin θ ^ 2 : ℝ) : ℂ)‖ ^ 2 =
      (A.re * Real.cos θ ^ 2 + Real.sqrt 2 * B.re * (Real.cos θ * Real.sin θ) +
        C.re * Real.sin θ ^ 2) ^ 2 +
      (A.im * Real.cos θ ^ 2 + Real.sqrt 2 * B.im * (Real.cos θ * Real.sin θ) +
        C.im * Real.sin θ ^ 2) ^ 2 := fun θ => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  simp_rw [hre]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have h1 := integral_quad_trig_real_ge A.re B.re C.re
  have h2 := integral_quad_trig_real_ge A.im B.im C.im
  have hnA : ‖A‖ ^ 2 = A.re ^ 2 + A.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hnB : ‖B‖ ^ 2 = B.re ^ 2 + B.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hnC : ‖C‖ ^ 2 = C.re ^ 2 + C.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hnA, hnB, hnC]
  linarith only [h1, h2]

private lemma integral_poly2_Icc_real_ge (a b c : ℝ) :
    (1 / 7 : ℝ) * (a ^ 2 + b ^ 2 + c ^ 2) ≤
      ∫ s in (-1 : ℝ)..1, (a + b * s + c * s ^ 2) ^ 2 := by
  have hexp : ∀ s : ℝ,
      (a + b * s + c * s ^ 2) ^ 2 =
      a ^ 2 * s ^ 0 + (2 * a * b) * s ^ 1 + (b ^ 2 + 2 * a * c) * s ^ 2 +
      (2 * b * c) * s ^ 3 + c ^ 2 * s ^ 4 := fun s => by ring
  simp_rw [hexp]
  have hi0 : IntervalIntegrable (fun s : ℝ => a ^ 2 * s ^ 0) volume (-1) 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi1 : IntervalIntegrable (fun s : ℝ => (2 * a * b) * s ^ 1) volume (-1) 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun s : ℝ => (b ^ 2 + 2 * a * c) * s ^ 2) volume (-1) 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun s : ℝ => (2 * b * c) * s ^ 3) volume (-1) 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi4 : IntervalIntegrable (fun s : ℝ => c ^ 2 * s ^ 4) volume (-1) 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (((hi0.add hi1).add hi2).add hi3) hi4,
    intervalIntegral.integral_add ((hi0.add hi1).add hi2) hi3,
    intervalIntegral.integral_add (hi0.add hi1) hi2,
    intervalIntegral.integral_add hi0 hi1]
  simp_rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  nlinarith only [sq_nonneg (39 * a + 14 * c), sq_nonneg b, sq_nonneg c]

/-- Exact Legendre polynomial coercivity on `[-1, 1]` for complex quadratics. -/
theorem integral_poly2_Icc_ge (c₀ c₁ c₂ : ℂ) :
    (1 / 7 : ℝ) * (‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2) ≤
      ∫ s in (-1 : ℝ)..1, ‖c₀ + c₁ * (s : ℂ) + c₂ * ((s ^ 2 : ℝ) : ℂ)‖ ^ 2 := by
  have hre : ∀ s : ℝ,
      ‖c₀ + c₁ * (s : ℂ) + c₂ * ((s ^ 2 : ℝ) : ℂ)‖ ^ 2 =
      (c₀.re + c₁.re * s + c₂.re * s ^ 2) ^ 2 +
      (c₀.im + c₁.im * s + c₂.im * s ^ 2) ^ 2 := fun s => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  simp_rw [hre]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have h1 := integral_poly2_Icc_real_ge c₀.re c₁.re c₂.re
  have h2 := integral_poly2_Icc_real_ge c₀.im c₁.im c₂.im
  have hn0 : ‖c₀‖ ^ 2 = c₀.re ^ 2 + c₀.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hn1 : ‖c₁‖ ^ 2 = c₁.re ^ 2 + c₁.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hn2 : ‖c₂‖ ^ 2 = c₂.re ^ 2 + c₂.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  linarith only [h1, h2, hn0, hn1, hn2]

/-- Shared `sin`-substitution lower bound for Regime B (`2 ‖z‖ ≤ e`), reducing `scatNormalQuad`
to an integral over `s ∈ [-1, 1]` with `cos θ = (‖z‖ / e) s` and exact Order `-1` weight `1 / e`. -/
private lemma scatNormalQuad_ge_sin_sub {F κ_min a₁ a₂ b ξ e : ℝ}
    (hF : 0 < F) (hκmin : 0 < κ_min)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))
    (heΛ : 2 * ‖zParam F ξ‖ ≤ e) (u : Fin 6 → ℂ) :
    Real.exp (-(F / (2 * κ_min))) / e *
      (∫ s in (-1 : ℝ)..1,
        ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin ((‖zParam F ξ‖ / e) * s)) u‖ ^ 2) ≤
      scatNormalQuad F a₁ a₂ b ξ e 0 u := by
  set z := zParam F ξ
  have hzp : 0 < ‖z‖ := norm_zParam_pos hF ξ
  have hep : 0 < e := by linarith
  set ε : ℝ := ‖z‖ / e
  have hεp : 0 < ε := div_pos hzp hep
  have hεhalf : ε ≤ 1 / 2 := (div_le_iff₀ hep).2 (by linarith)
  set α : ℝ := Real.arcsin ε
  have hαp : 0 < α := Real.arcsin_pos.2 hεp
  have hα_le : α ≤ Real.pi / 6 := by
    rw [← arcsin_half_eq]; exact Real.arcsin_le_arcsin hεhalf
  unfold scatNormalQuad
  set fθ : ℝ → ℝ := fun θ =>
    (1 / ‖z‖) * Real.exp (-(F * (e * Real.cos θ + 0 * Real.sin θ) ^ 2) /
      (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖z‖ ^ 2)) *
      ‖rayEval F a₁ a₂ b ξ e 0 θ u‖ ^ 2
  have hrc : Continuous (fun θ : ℝ => rayEval F a₁ a₂ b ξ e 0 θ u) := by
    simp_rw [rayEval_rotated_eq_trig]; fun_prop
  have hfθ_cont : Continuous fθ := by
    have hbc : Continuous (fun θ : ℝ => bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) := by
      unfold bendForm; fun_prop
    have hbne : ∀ θ, 2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖z‖ ^ 2 ≠ 0 := fun θ =>
      (mul_pos (mul_pos two_pos (lt_of_lt_of_le hκmin (hbend θ))) (sq_pos_of_pos hzp)).ne'
    exact Continuous.mul (Continuous.mul continuous_const
      (Real.continuous_exp.comp ((continuous_const.mul ((continuous_const.mul Real.continuous_cos
        |>.add (continuous_const.mul Real.continuous_sin)).pow 2)).neg.div
        ((continuous_const.mul hbc).mul continuous_const) hbne)))
      (hrc.norm.pow 2)
  have hfθ_nn : ∀ θ, 0 ≤ fθ θ := fun θ => by dsimp only [fθ]; positivity
  have hrest : ∫ θ in (Real.pi / 2 - α)..(Real.pi / 2 + α), fθ θ ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), fθ θ := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hfθ_cont.intervalIntegrable (μ := volume) 0 (Real.pi / 2 - α))
      (hfθ_cont.intervalIntegrable (μ := volume) (Real.pi / 2 - α) (Real.pi / 2 + α))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hfθ_cont.intervalIntegrable (μ := volume) 0 (Real.pi / 2 + α))
      (hfθ_cont.intervalIntegrable (μ := volume) (Real.pi / 2 + α) (2 * Real.pi))
    have hn1 : 0 ≤ ∫ θ in (0 : ℝ)..(Real.pi / 2 - α), fθ θ :=
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) (fun θ _ => hfθ_nn θ)
    have hn2 : 0 ≤ ∫ θ in (Real.pi / 2 + α)..(2 * Real.pi), fθ θ :=
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) (fun θ _ => hfθ_nn θ)
    linarith only [h1, h2, hn1, hn2]
  have hshift : ∫ θ in (Real.pi / 2 - α)..(Real.pi / 2 + α), fθ θ =
      ∫ t in (-α)..α, fθ (Real.pi / 2 - t) := by
    rw [intervalIntegral.integral_comp_sub_left fθ (Real.pi / 2) (a := -α) (b := α)]
    simp [sub_neg_eq_add]
  set g_u : ℝ → ℝ := fun y =>
    ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin y) u‖ ^ 2
  have hg_cont : Continuous g_u :=
    (hrc.comp (continuous_const.sub Real.continuous_arcsin)).norm.pow 2
  have hpt : ∀ t ∈ Set.Icc (-α) α,
      (Real.exp (-(F / (2 * κ_min))) / ‖z‖) * (g_u (Real.sin t) * Real.cos t) ≤
        fθ (Real.pi / 2 - t) := by
    intro t ht
    have ht_half : -(Real.pi / 2) ≤ t ∧ t ≤ Real.pi / 2 :=
      ⟨by linarith [ht.1, hα_le, Real.pi_pos], by linarith [ht.2, hα_le, Real.pi_pos]⟩
    have hsin_le : |Real.sin t| ≤ ε := by
      have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [hα_le, Real.pi_pos]) ht_half.2 ht.1
      have h2 := Real.sin_le_sin_of_le_of_le_pi_div_two
        ht_half.1 (by linarith [hα_le, Real.pi_pos]) ht.2
      rw [Real.sin_neg, Real.sin_arcsin (by linarith) (by linarith)] at h1
      rw [Real.sin_arcsin (by linarith) (by linarith)] at h2
      exact abs_le.2 ⟨h1, h2⟩
    have hEq : g_u (Real.sin t) = ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - t) u‖ ^ 2 := by
      dsimp only [g_u]; rw [Real.arcsin_sin ht_half.1 ht_half.2]
    have hExp : Real.exp (-(F / (2 * κ_min))) ≤
        Real.exp (-(F * (e * Real.cos (Real.pi / 2 - t) +
          0 * Real.sin (Real.pi / 2 - t)) ^ 2) /
          (2 * bendForm a₁ a₂ b (Real.cos (Real.pi / 2 - t))
            (Real.sin (Real.pi / 2 - t)) * ‖z‖ ^ 2)) := by
      apply Real.exp_le_exp.2
      rw [Real.cos_pi_div_two_sub, zero_mul, add_zero, neg_div, neg_le_neg_iff]
      have hκt : κ_min ≤ bendForm a₁ a₂ b (Real.sin t) (Real.sin (Real.pi / 2 - t)) := by
        simpa [Real.cos_pi_div_two_sub] using hbend (Real.pi / 2 - t)
      have hnum : (e * Real.sin t) ^ 2 ≤ ‖z‖ ^ 2 := by
        have h1 : |e * Real.sin t| ≤ ‖z‖ := by
          rw [abs_mul, abs_of_pos hep]
          exact (mul_le_mul_of_nonneg_left hsin_le hep.le).trans_eq (mul_div_cancel₀ _ hep.ne')
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rwa [sq_abs] at h2
      calc F * (e * Real.sin t) ^ 2 /
            (2 * bendForm a₁ a₂ b (Real.sin t) (Real.sin (Real.pi / 2 - t)) * ‖z‖ ^ 2)
          ≤ F * ‖z‖ ^ 2 / (2 * κ_min * ‖z‖ ^ 2) := by gcongr
        _ = F / (2 * κ_min) := by field_simp [hzp.ne']
    rw [hEq]; dsimp only [fθ]
    calc (Real.exp (-(F / (2 * κ_min))) / ‖z‖) *
          (‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - t) u‖ ^ 2 * Real.cos t)
        ≤ (Real.exp (-(F / (2 * κ_min))) / ‖z‖) *
            ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - t) u‖ ^ 2 := by
          gcongr; exact mul_le_of_le_one_right (sq_nonneg _) (Real.cos_le_one t)
      _ = (1 / ‖z‖) * Real.exp (-(F / (2 * κ_min))) *
            ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - t) u‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hsub1 : ∫ t in (-α)..α, g_u (Real.sin t) * Real.cos t = ∫ y in (-ε)..ε, g_u y := by
    have h := intervalIntegral.integral_comp_mul_deriv
      (f := Real.sin) (f' := Real.cos) (g := g_u) (a := -α) (b := α)
      (fun t _ => Real.hasDerivAt_sin t) Real.continuous_cos.continuousOn hg_cont
    rw [Real.sin_neg, Real.sin_arcsin (by linarith) (by linarith)] at h
    exact h
  have hsub2 : ∫ y in (-ε)..ε, g_u y = ε * ∫ s in (-1 : ℝ)..1, g_u (ε * s) := by
    have h := intervalIntegral.integral_comp_mul_left (f := g_u) hεp.ne' (a := -1) (b := 1)
    rw [h, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hεp.ne', one_mul, mul_neg, mul_one]
  have hmono_int : (Real.exp (-(F / (2 * κ_min))) / ‖z‖) *
      ∫ t in (-α)..α, g_u (Real.sin t) * Real.cos t ≤
      ∫ t in (-α)..α, fθ (Real.pi / 2 - t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith)
      ((continuous_const.mul ((hg_cont.comp Real.continuous_sin).mul
        Real.continuous_cos)).intervalIntegrable _ _)
      ((hfθ_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _) hpt
  have hcoef : (Real.exp (-(F / (2 * κ_min))) / ‖z‖) * ε =
      Real.exp (-(F / (2 * κ_min))) / e := by
    dsimp only [ε]; field_simp [hzp.ne', hep.ne']
  calc Real.exp (-(F / (2 * κ_min))) / e * ∫ s in (-1 : ℝ)..1, g_u (ε * s)
      = (Real.exp (-(F / (2 * κ_min))) / ‖z‖) * (ε * ∫ s in (-1 : ℝ)..1, g_u (ε * s)) := by
        rw [← mul_assoc, hcoef]
    _ = (Real.exp (-(F / (2 * κ_min))) / ‖z‖) *
          ∫ t in (-α)..α, g_u (Real.sin t) * Real.cos t := by rw [← hsub2, ← hsub1]
    _ ≤ ∫ t in (-α)..α, fθ (Real.pi / 2 - t) := hmono_int
    _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), fθ θ := by rw [← hshift]; exact hrest

/-! ## Section 5: Regime A (`e ≤ Λ₀ ‖z‖`) and Regime B (`e ≥ Λ₀ ‖z‖`) Coercivity -/

private lemma bend_coeff_bounds {a₁ a₂ b κ_max : ℝ}
    (hbd : ∀ θ : ℝ, 0 < bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) :
    |a₁| ≤ κ_max ∧ |a₂| ≤ κ_max ∧ |b| ≤ κ_max := by
  have ha1 : 0 < a₁ ∧ a₁ ≤ κ_max := by simpa [bendForm] using hbd 0
  have ha2 : 0 < a₂ ∧ a₂ ≤ κ_max := by simpa [bendForm] using hbd (Real.pi / 2)
  have hp4 := hbd (Real.pi / 4)
  have hm4 := hbd (-(Real.pi / 4))
  have hc4 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hs4 : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hplus : (a₁ + a₂) / 2 + b = bendForm a₁ a₂ b (Real.cos (Real.pi / 4))
      (Real.sin (Real.pi / 4)) := by
    unfold bendForm; rw [hc4, hs4]; ring_nf; rw [hsq2]; ring
  have hminus : (a₁ + a₂) / 2 - b = bendForm a₁ a₂ b (Real.cos (-(Real.pi / 4)))
      (Real.sin (-(Real.pi / 4))) := by
    unfold bendForm; rw [Real.cos_neg, Real.sin_neg, hc4, hs4]; ring_nf; rw [hsq2]; ring
  refine ⟨abs_le.2 ⟨by linarith, ha1.2⟩, abs_le.2 ⟨by linarith, ha2.2⟩, abs_le.2 ⟨?_, ?_⟩⟩
  · linarith [hp4.1, ha1.2, ha2.2]
  · linarith [hm4.1, ha1.2, ha2.2]

private lemma norm_sq_add_le_two (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h := norm_add_le x y
  nlinarith only [h, sq_nonneg (‖x‖ - ‖y‖), norm_nonneg x, norm_nonneg y, norm_nonneg (x + y)]

private lemma norm_sq_sub_le_two (x y : ℂ) : ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h := norm_sub_le x y
  nlinarith only [h, sq_nonneg (‖x‖ - ‖y‖), norm_nonneg x, norm_nonneg y, norm_nonneg (x - y)]

private lemma norm_sq_sum3_le (x y z : ℂ) :
    ‖x + y + z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have h1 : ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ :=
    (norm_add_le _ _).trans (by gcongr; exact norm_add_le x y)
  nlinarith only [h1, sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖y‖ - ‖z‖), sq_nonneg (‖x‖ - ‖z‖),
    norm_nonneg x, norm_nonneg y, norm_nonneg z, norm_nonneg (x + y + z)]

private lemma norm_sq_sum4_le (w x y z : ℂ) :
    ‖w + x + y + z‖ ^ 2 ≤ 4 * (‖w‖ ^ 2 + ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have h1 := norm_sq_add_le_two (w + x) (y + z)
  have h2 := norm_sq_add_le_two w x
  have h3 := norm_sq_add_le_two y z
  have heq : w + x + y + z = (w + x) + (y + z) := by ring
  rw [heq]; linarith only [h1, h2, h3]

private lemma norm_sq_sum6_le (x₀ x₁ x₂ x₃ x₄ x₅ : ℂ) :
    ‖x₀ + x₁ + x₂ + x₃ + x₄ + x₅‖ ^ 2 ≤
      6 * (‖x₀‖ ^ 2 + ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 + ‖x₃‖ ^ 2 + ‖x₄‖ ^ 2 + ‖x₅‖ ^ 2) := by
  have h1 := norm_sq_add_le_two (x₀ + x₁ + x₂) (x₃ + x₄ + x₅)
  have h2 := norm_sq_sum3_le x₀ x₁ x₂
  have h3 := norm_sq_sum3_le x₃ x₄ x₅
  have heq : x₀ + x₁ + x₂ + x₃ + x₄ + x₅ = (x₀ + x₁ + x₂) + (x₃ + x₄ + x₅) := by ring
  rw [heq]; linarith only [h1, h2, h3]

private def regA_Cr0 (K : ℝ) : ℝ := 4 * (1 + (2 * K) ^ 2 + (2 * K) ^ 2 + (4 * K) ^ 2)
private def regA_Cr1 (Λ₀ : ℝ) : ℝ := 2 * (1 + Λ₀ ^ 2)
private def regA_MS11 (Λ₀ : ℝ) : ℝ := 2 * Λ₀ ^ 2 + 1
private def regA_MS22 (Λ₀ : ℝ) : ℝ := Λ₀ ^ 2 + 1
private def regA_MS01 (K Λ₀ : ℝ) : ℝ := (2 * K + 1) * 2 * Λ₀
private def regA_MS02 (K Λ₀ : ℝ) : ℝ := 4 * K * Λ₀
private def regA_MS10 (K Λ₀ : ℝ) : ℝ := Λ₀ * (Λ₀ ^ 2 + 2 * K)
private def regA_MS20 (K Λ₀ : ℝ) : ℝ := 2 * K * Λ₀

private def regA_Cu0 (K Λ₀ : ℝ) : ℝ :=
  12 * ((regA_MS11 Λ₀ * regA_MS22 Λ₀) ^ 2 * regA_Cr0 K +
    (regA_MS01 K Λ₀ * regA_MS22 Λ₀) ^ 2 * regA_Cr1 Λ₀ +
    (regA_MS02 K Λ₀ * regA_MS11 Λ₀) ^ 2 * regA_Cr1 Λ₀)

private def regA_Cu3 (K Λ₀ : ℝ) : ℝ :=
  4 * (regA_Cr1 Λ₀ + regA_MS10 K Λ₀ ^ 2 * regA_Cu0 K Λ₀)

private def regA_Cu4 (K Λ₀ : ℝ) : ℝ :=
  4 * (regA_Cr1 Λ₀ + regA_MS20 K Λ₀ ^ 2 * regA_Cu0 K Λ₀)

private def regA_Cu1 (K Λ₀ : ℝ) : ℝ :=
  3 * (1 + (Λ₀ ^ 2 + 2 * K) ^ 2 * regA_Cu0 K Λ₀ + 2 * Λ₀ ^ 2 * regA_Cu3 K Λ₀)

private def regA_Cu2 (K Λ₀ : ℝ) : ℝ :=
  2 * (1 + (2 * K) ^ 2 * regA_Cu0 K Λ₀)

private def regA_Cu5 (K Λ₀ : ℝ) : ℝ :=
  3 * (1 + (4 * K) ^ 2 * regA_Cu0 K Λ₀ + Λ₀ ^ 2 * regA_Cu4 K Λ₀)

private def regA_Ctot (K Λ₀ : ℝ) : ℝ :=
  regA_Cu0 K Λ₀ + regA_Cu1 K Λ₀ + regA_Cu2 K Λ₀ +
  regA_Cu3 K Λ₀ + regA_Cu4 K Λ₀ + regA_Cu5 K Λ₀

private lemma regA_Ctot_pos {K Λ₀ : ℝ} (_hK : 0 < K) (_hΛ : 1 ≤ Λ₀) :
    0 < regA_Ctot K Λ₀ := by
  have hCr0 : 0 ≤ regA_Cr0 K := by unfold regA_Cr0; positivity
  have hCr1 : 0 ≤ regA_Cr1 Λ₀ := by unfold regA_Cr1; positivity
  have hCu0 : 0 ≤ regA_Cu0 K Λ₀ := by unfold regA_Cu0; positivity
  have hCu3 : 0 ≤ regA_Cu3 K Λ₀ := by unfold regA_Cu3; positivity
  have hCu4 : 0 ≤ regA_Cu4 K Λ₀ := by unfold regA_Cu4; positivity
  have hCu1 : 0 ≤ regA_Cu1 K Λ₀ := by unfold regA_Cu1; positivity
  have hCu2 : 0 < regA_Cu2 K Λ₀ := by unfold regA_Cu2; positivity
  have hCu5 : 0 ≤ regA_Cu5 K Λ₀ := by unfold regA_Cu5; positivity
  unfold regA_Ctot
  linarith only [hCu0, hCu1, hCu2, hCu3, hCu4, hCu5]

/-- Helper 1 for Regime A: arrow-Schur inversion bounds on `(u 0, u 3, u 4)`. -/
private lemma regimeA_schur_u0_u3_u4 {F K Λ₀ a₁ a₂ b ξ e : ℝ}
    (hF : 0 < F) (hK : 0 < K) (hΛ : 1 ≤ Λ₀)
    (ha1K : |a₁| / ‖zParam F ξ‖ ≤ K) (ha2K : |a₂| / ‖zParam F ξ‖ ≤ K)
    (hbK : |b| / ‖zParam F ξ‖ ≤ K) (he0 : 0 ≤ e) (heΛ : e ≤ Λ₀ * ‖zParam F ξ‖)
    (u : Fin 6 → ℂ) :
    let E_ABC := ‖coeffA F a₁ ξ e u‖ ^ 2 + ‖coeffB F b ξ e u‖ ^ 2 + ‖coeffC F a₂ ξ u‖ ^ 2 +
      normSq3 (divScatCurved F a₁ a₂ b ξ e 0 u) / ‖zParam F ξ‖ ^ 2
    ‖u 0‖ ^ 2 ≤ regA_Cu0 K Λ₀ * E_ABC ∧
    ‖u 3‖ ^ 2 ≤ regA_Cu3 K Λ₀ * E_ABC ∧
    ‖u 4‖ ^ 2 ≤ regA_Cu4 K Λ₀ * E_ABC := by
  intro E_ABC
  set z := zParam F ξ
  have hzp : 0 < ‖z‖ := norm_zParam_pos hF ξ
  have hez : e / ‖z‖ ≤ Λ₀ := (div_le_iff₀ hzp).2 heΛ
  have hs2_gt1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs2_le2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  set A := coeffA F a₁ ξ e u
  set B := coeffB F b ξ e u
  set C := coeffC F a₂ ξ u
  set g := divScatCurved F a₁ a₂ b ξ e 0 u
  have hg_nn : 0 ≤ normSq3 g / ‖z‖ ^ 2 := div_nonneg (normSq3_nonneg g) (sq_nonneg _)
  have hE_nn : 0 ≤ E_ABC := by dsimp only [E_ABC]; positivity
  have hA_le : ‖A‖ ^ 2 ≤ E_ABC := by dsimp only [E_ABC]; linarith [sq_nonneg ‖B‖, sq_nonneg ‖C‖]
  have hB_le : ‖B‖ ^ 2 ≤ E_ABC := by dsimp only [E_ABC]; linarith [sq_nonneg ‖A‖, sq_nonneg ‖C‖]
  have hC_le : ‖C‖ ^ 2 ≤ E_ABC := by dsimp only [E_ABC]; linarith [sq_nonneg ‖A‖, sq_nonneg ‖B‖]
  have hG_le : normSq3 g / ‖z‖ ^ 2 ≤ E_ABC := by
    dsimp only [E_ABC]; linarith [sq_nonneg ‖A‖, sq_nonneg ‖B‖, sq_nonneg ‖C‖]
  set r₀ : ℂ := g 0 - 2 * (a₁ : ℂ) * A - 2 * (a₂ : ℂ) * C -
    2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) * B
  set r₁ : ℂ := g 1 + Complex.I * (e : ℂ) * A
  set r₂ : ℂ := g 2 + Complex.I * (e : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * B
  have hr0 : ‖r₀‖ ^ 2 ≤ regA_Cr0 K * ‖z‖ ^ 2 * E_ABC := by
    have h1 : ‖r₀‖ ^ 2 ≤ 4 * (‖g 0‖ ^ 2 + ‖-2 * (a₁ : ℂ) * A‖ ^ 2 +
        ‖-2 * (a₂ : ℂ) * C‖ ^ 2 + ‖-2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) * B‖ ^ 2) := by
      have hr0_eq : r₀ = g 0 + (-2 * (a₁ : ℂ) * A) + (-2 * (a₂ : ℂ) * C) +
          (-2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) * B) := by ring
      rw [hr0_eq]; exact norm_sq_sum4_le _ _ _ _
    have ht1 : ‖-2 * (a₁ : ℂ) * A‖ ^ 2 ≤ (2 * K) ^ 2 * ‖z‖ ^ 2 * E_ABC := by
      simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        mul_pow]
      have h : |a₁| ≤ K * ‖z‖ := (div_le_iff₀ hzp).1 ha1K
      have hsq : (2 * |a₁|) ^ 2 ≤ (2 * K * ‖z‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hmul := mul_le_mul hsq hA_le (sq_nonneg _) (by positivity)
      linarith only [hmul]
    have ht2 : ‖-2 * (a₂ : ℂ) * C‖ ^ 2 ≤ (2 * K) ^ 2 * ‖z‖ ^ 2 * E_ABC := by
      simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        mul_pow]
      have h : |a₂| ≤ K * ‖z‖ := (div_le_iff₀ hzp).1 ha2K
      have hsq : (2 * |a₂|) ^ 2 ≤ (2 * K * ‖z‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hmul := mul_le_mul hsq hC_le (sq_nonneg _) (by positivity)
      linarith only [hmul]
    have ht3 : ‖-2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) * B‖ ^ 2 ≤
        (4 * K) ^ 2 * ‖z‖ ^ 2 * E_ABC := by
      simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_eq_abs, mul_pow]
      have h : Real.sqrt 2 * |b| ≤ 2 * (K * ‖z‖) :=
        mul_le_mul hs2_le2 ((div_le_iff₀ hzp).1 hbK) (abs_nonneg b) (by norm_num)
      have hsq : (2 * Real.sqrt 2 * |b|) ^ 2 ≤ (4 * K * ‖z‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hmul := mul_le_mul hsq hB_le (sq_nonneg _) (by positivity)
      linarith only [hmul]
    have hg0 : ‖g 0‖ ^ 2 ≤ ‖z‖ ^ 2 * E_ABC := by
      have h0 : ‖g 0‖ ^ 2 ≤ ‖z‖ ^ 2 * (normSq3 g / ‖z‖ ^ 2) := by
        rw [mul_div_cancel₀ _ (pow_ne_zero 2 hzp.ne')]
        unfold normSq3; nlinarith only [sq_nonneg ‖g 1‖, sq_nonneg ‖g 2‖]
      exact h0.trans (mul_le_mul_of_nonneg_left hG_le (sq_nonneg _))
    unfold regA_Cr0
    linarith only [h1, ht1, ht2, ht3, hg0]
  have hr1 : ‖r₁‖ ^ 2 ≤ regA_Cr1 Λ₀ * ‖z‖ ^ 2 * E_ABC := by
    have h1 := norm_sq_add_le_two (g 1) (Complex.I * (e : ℂ) * A)
    have ht : ‖Complex.I * (e : ℂ) * A‖ ^ 2 ≤ Λ₀ ^ 2 * ‖z‖ ^ 2 * E_ABC := by
      simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg he0,
        mul_pow]
      have hsq : e ^ 2 ≤ (Λ₀ * ‖z‖) ^ 2 := pow_le_pow_left₀ he0 heΛ 2
      have hmul := mul_le_mul hsq hA_le (sq_nonneg _) (by positivity)
      linarith only [hmul]
    have hg1 : ‖g 1‖ ^ 2 ≤ ‖z‖ ^ 2 * E_ABC := by
      have h0 : ‖g 1‖ ^ 2 ≤ ‖z‖ ^ 2 * (normSq3 g / ‖z‖ ^ 2) := by
        rw [mul_div_cancel₀ _ (pow_ne_zero 2 hzp.ne')]
        unfold normSq3; nlinarith only [sq_nonneg ‖g 0‖, sq_nonneg ‖g 2‖]
      exact h0.trans (mul_le_mul_of_nonneg_left hG_le (sq_nonneg _))
    unfold regA_Cr1
    linarith only [h1, ht, hg1]
  have hr2 : ‖r₂‖ ^ 2 ≤ regA_Cr1 Λ₀ * ‖z‖ ^ 2 * E_ABC := by
    have h1 := norm_sq_add_le_two (g 2) (Complex.I * (e : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * B)
    have ht : ‖Complex.I * (e : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * B‖ ^ 2 ≤
        Λ₀ ^ 2 * ‖z‖ ^ 2 * E_ABC := by
      simp only [norm_mul, norm_div, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg he0, Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow]
      have hd : e / Real.sqrt 2 ≤ e := div_le_self he0 hs2_gt1
      have hsq : (e / Real.sqrt 2) ^ 2 ≤ (Λ₀ * ‖z‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hd.trans heΛ) 2
      have hmul := mul_le_mul hsq hB_le (sq_nonneg _) (by positivity)
      linarith only [hmul]
    have hg2 : ‖g 2‖ ^ 2 ≤ ‖z‖ ^ 2 * E_ABC := by
      have h0 : ‖g 2‖ ^ 2 ≤ ‖z‖ ^ 2 * (normSq3 g / ‖z‖ ^ 2) := by
        rw [mul_div_cancel₀ _ (pow_ne_zero 2 hzp.ne')]
        unfold normSq3; nlinarith only [sq_nonneg ‖g 0‖, sq_nonneg ‖g 1‖]
      exact h0.trans (mul_le_mul_of_nonneg_left hG_le (sq_nonneg _))
    unfold regA_Cr1
    linarith only [h1, ht, hg2]
  have hS11 : ‖schurS11 F ξ e‖ ≤ regA_MS11 Λ₀ * ‖z‖ := by
    unfold schurS11 regA_MS11; rw [norm_neg]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_of_nonneg he0, Complex.norm_conj]
    have h1 : Real.sqrt 2 * e ^ 2 / ‖z‖ ≤ 2 * Λ₀ ^ 2 * ‖z‖ := by
      rw [div_le_iff₀ hzp]
      have hsq : e ^ 2 ≤ (Λ₀ * ‖z‖) ^ 2 := pow_le_pow_left₀ he0 heΛ 2
      nlinarith only [hsq, hs2_le2, sq_nonneg e]
    have h2 : ‖z‖ / Real.sqrt 2 ≤ ‖z‖ := div_le_self hzp.le hs2_gt1
    linarith only [h1, h2]
  have hS22 : ‖schurS22 F ξ e‖ ≤ regA_MS22 Λ₀ * ‖z‖ := by
    unfold schurS22 regA_MS22; rw [norm_neg]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_of_nonneg he0, Complex.norm_conj]
    have h1 : ‖z‖ / Real.sqrt 2 ≤ ‖z‖ := div_le_self hzp.le hs2_gt1
    have h2 : e ^ 2 / (Real.sqrt 2 * ‖z‖) ≤ Λ₀ ^ 2 * ‖z‖ := by
      rw [div_le_iff₀ (mul_pos (Real.sqrt_pos.2 (by norm_num)) hzp)]
      have hsq : e ^ 2 ≤ (Λ₀ * ‖z‖) ^ 2 := pow_le_pow_left₀ he0 heΛ 2
      nlinarith only [hsq, hs2_gt1, sq_nonneg ‖z‖, sq_nonneg Λ₀]
    linarith only [h1, h2]
  have hS01 : ‖schurS01 F a₁ ξ e‖ ≤ regA_MS01 K Λ₀ * ‖z‖ := by
    unfold schurS01 regA_MS01
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, norm_div, norm_neg, Complex.norm_ofNat, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_of_nonneg he0, Real.norm_eq_abs,
      mul_one, one_mul]
    have ht1 : 2 * |a₁| * (Real.sqrt 2 * e / ‖z‖) ≤ 4 * K * Λ₀ * ‖z‖ := by
      have ha : |a₁| ≤ K * ‖z‖ := (div_le_iff₀ hzp).1 ha1K
      have he : Real.sqrt 2 * e / ‖z‖ ≤ 2 * Λ₀ := by
        rw [div_le_iff₀ hzp]
        have hm := mul_le_mul hs2_le2 heΛ he0 (by norm_num)
        linarith only [hm]
      have := mul_le_mul ha he (by positivity) (by positivity)
      linarith only [this]
    have ht2 : e / Real.sqrt 2 ≤ 2 * Λ₀ * ‖z‖ :=
      ((div_le_self he0 hs2_gt1).trans heΛ).trans (by nlinarith only [hΛ, hzp])
    have heq : (2 * K + 1) * 2 * Λ₀ * ‖z‖ = 4 * K * Λ₀ * ‖z‖ + 2 * Λ₀ * ‖z‖ := by ring
    dsimp only [z] at ht1 ht2 heq ⊢
    linarith only [ht1, ht2, heq]
  have hS02 : ‖schurS02 F b ξ e‖ ≤ regA_MS02 K Λ₀ * ‖z‖ := by
    unfold schurS02 regA_MS02
    simp only [norm_mul, norm_div, norm_neg, Complex.norm_ofNat, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_of_nonneg he0, Real.norm_eq_abs, one_mul]
    have hb' : |b| ≤ K * ‖z‖ := (div_le_iff₀ hzp).1 hbK
    have h1 : Real.sqrt 2 * |b| ≤ 2 * K * ‖z‖ := by
      have := mul_le_mul hs2_le2 hb' (abs_nonneg b) (by norm_num); linarith only [this]
    have h2 := mul_le_mul h1 hez (by positivity) (by positivity)
    linarith only [h2]
  have hquad_bd : ‖-(e / z) ^ 2 + 2 * (a₁ : ℂ) / z‖ ≤ Λ₀ ^ 2 + 2 * K := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_neg, norm_pow, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg he0, Real.norm_eq_abs]
    have hsq : (e / ‖z‖) ^ 2 ≤ Λ₀ ^ 2 := pow_le_pow_left₀ (by positivity) hez 2
    rw [mul_div_assoc]; linarith only [hsq, ha1K]
  have hS10 : ‖schurS10 F a₁ ξ e‖ ≤ regA_MS10 K Λ₀ * ‖z‖ := by
    unfold schurS10 regA_MS10
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg he0]
    exact (mul_le_mul heΛ hquad_bd (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hS20 : ‖schurS20 F b ξ e‖ ≤ regA_MS20 K Λ₀ * ‖z‖ := by
    unfold schurS20 regA_MS20
    simp only [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg he0, Real.norm_eq_abs]
    have hb' : |b| ≤ K * ‖z‖ := (div_le_iff₀ hzp).1 hbK
    have h1 := mul_le_mul hez hb' (abs_nonneg b) (by positivity)
    have h2 : 2 * e * |b| / ‖z‖ = 2 * ((e / ‖z‖) * |b|) := by ring
    rw [h2]; linarith only [h1]
  have hMS11_nn : 0 ≤ regA_MS11 Λ₀ := by unfold regA_MS11; positivity
  have hMS22_nn : 0 ≤ regA_MS22 Λ₀ := by unfold regA_MS22; positivity
  have hMS01_nn : 0 ≤ regA_MS01 K Λ₀ := by unfold regA_MS01; positivity
  have hMS02_nn : 0 ≤ regA_MS02 K Λ₀ := by unfold regA_MS02; positivity
  have hMS10_nn : 0 ≤ regA_MS10 K Λ₀ := by unfold regA_MS10; positivity
  have hMS20_nn : 0 ≤ regA_MS20 K Λ₀ := by unfold regA_MS20; positivity
  have hu0 : ‖u 0‖ ^ 2 ≤ regA_Cu0 K Λ₀ * E_ABC := by
    have helim := schur_elim_u0 hF a₁ a₂ b ξ e u
    have hdet := norm_schur3Det_ge hF a₁ a₂ b ξ e
    have hlhs : (‖z‖ ^ 3 / 2) ^ 2 * ‖u 0‖ ^ 2 ≤ ‖schur3Det F a₁ a₂ b ξ e * u 0‖ ^ 2 := by
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hdet 2) (sq_nonneg _)
    have hrhs : ‖schur3Det F a₁ a₂ b ξ e * u 0‖ ^ 2 ≤
        3 * ((regA_MS11 Λ₀ * regA_MS22 Λ₀) ^ 2 * regA_Cr0 K +
          (regA_MS01 K Λ₀ * regA_MS22 Λ₀) ^ 2 * regA_Cr1 Λ₀ +
          (regA_MS02 K Λ₀ * regA_MS11 Λ₀) ^ 2 * regA_Cr1 Λ₀) * ‖z‖ ^ 6 * E_ABC := by
      rw [helim]
      have hrew : schurS11 F ξ e * schurS22 F ξ e * r₀ -
          schurS01 F a₁ ξ e * schurS22 F ξ e * r₁ -
          schurS02 F b ξ e * schurS11 F ξ e * r₂ =
        schurS11 F ξ e * schurS22 F ξ e * r₀ +
          (-(schurS01 F a₁ ξ e * schurS22 F ξ e * r₁)) +
          (-(schurS02 F b ξ e * schurS11 F ξ e * r₂)) := by ring
      have htri := hrew ▸ norm_sq_sum3_le (schurS11 F ξ e * schurS22 F ξ e * r₀)
        (-(schurS01 F a₁ ξ e * schurS22 F ξ e * r₁))
        (-(schurS02 F b ξ e * schurS11 F ξ e * r₂))
      have ht0 : ‖schurS11 F ξ e * schurS22 F ξ e * r₀‖ ^ 2 ≤
          (regA_MS11 Λ₀ * regA_MS22 Λ₀) ^ 2 * regA_Cr0 K * ‖z‖ ^ 6 * E_ABC := by
        simp only [norm_mul, mul_pow]
        have h12 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hS11 2)
          (pow_le_pow_left₀ (norm_nonneg _) hS22 2) (sq_nonneg _) (by positivity)
        have h123 := mul_le_mul h12 hr0 (sq_nonneg _) (by positivity)
        linarith only [h123]
      have ht1 : ‖-(schurS01 F a₁ ξ e * schurS22 F ξ e * r₁)‖ ^ 2 ≤
          (regA_MS01 K Λ₀ * regA_MS22 Λ₀) ^ 2 * regA_Cr1 Λ₀ * ‖z‖ ^ 6 * E_ABC := by
        simp only [norm_neg, norm_mul, mul_pow]
        have h12 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hS01 2)
          (pow_le_pow_left₀ (norm_nonneg _) hS22 2) (sq_nonneg _) (by positivity)
        have h123 := mul_le_mul h12 hr1 (sq_nonneg _) (by positivity)
        linarith only [h123]
      have ht2 : ‖-(schurS02 F b ξ e * schurS11 F ξ e * r₂)‖ ^ 2 ≤
          (regA_MS02 K Λ₀ * regA_MS11 Λ₀) ^ 2 * regA_Cr1 Λ₀ * ‖z‖ ^ 6 * E_ABC := by
        simp only [norm_neg, norm_mul, mul_pow]
        have h12 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hS02 2)
          (pow_le_pow_left₀ (norm_nonneg _) hS11 2) (sq_nonneg _) (by positivity)
        have h123 := mul_le_mul h12 hr2 (sq_nonneg _) (by positivity)
        linarith only [h123]
      linarith only [htri, ht0, ht1, ht2]
    have hz6 : 0 < ‖z‖ ^ 6 := pow_pos hzp 6
    unfold regA_Cu0
    nlinarith only [hlhs, hrhs, hz6]
  obtain ⟨_, hrow1, hrow2⟩ := schur_system_eqs hF a₁ a₂ b ξ e u
  have hu3 : ‖u 3‖ ^ 2 ≤ regA_Cu3 K Λ₀ * E_ABC := by
    have hlow := norm_schurS11_ge hF ξ e
    have hsq : ‖z‖ ^ 2 / 2 * ‖u 3‖ ^ 2 ≤ ‖schurS11 F ξ e * u 3‖ ^ 2 := by
      rw [norm_mul, mul_pow]
      have h2 := pow_le_pow_left₀ (by positivity) hlow 2
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h2
      exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    have heq : schurS11 F ξ e * u 3 = r₁ - schurS10 F a₁ ξ e * u 0 := eq_sub_of_add_eq' hrow1
    have hup : ‖schurS11 F ξ e * u 3‖ ^ 2 ≤
        2 * (regA_Cr1 Λ₀ + regA_MS10 K Λ₀ ^ 2 * regA_Cu0 K Λ₀) * ‖z‖ ^ 2 * E_ABC := by
      rw [heq]
      have h1 := norm_sq_sub_le_two r₁ (schurS10 F a₁ ξ e * u 0)
      have h2 : ‖schurS10 F a₁ ξ e * u 0‖ ^ 2 ≤
          regA_MS10 K Λ₀ ^ 2 * ‖z‖ ^ 2 * (regA_Cu0 K Λ₀ * E_ABC) := by
        rw [norm_mul, mul_pow]
        exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hS10 2) hu0
          (sq_nonneg _) (by positivity)).trans_eq (by ring)
      linarith only [h1, hr1, h2]
    have hz2 : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hzp
    unfold regA_Cu3; nlinarith only [hsq, hup, hz2]
  have hu4 : ‖u 4‖ ^ 2 ≤ regA_Cu4 K Λ₀ * E_ABC := by
    have hlow := norm_schurS22_ge hF ξ e
    have hsq : ‖z‖ ^ 2 / 2 * ‖u 4‖ ^ 2 ≤ ‖schurS22 F ξ e * u 4‖ ^ 2 := by
      rw [norm_mul, mul_pow]
      have h2 := pow_le_pow_left₀ (by positivity) hlow 2
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h2
      exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    have heq : schurS22 F ξ e * u 4 = r₂ - schurS20 F b ξ e * u 0 := eq_sub_of_add_eq' hrow2
    have hup : ‖schurS22 F ξ e * u 4‖ ^ 2 ≤
        2 * (regA_Cr1 Λ₀ + regA_MS20 K Λ₀ ^ 2 * regA_Cu0 K Λ₀) * ‖z‖ ^ 2 * E_ABC := by
      rw [heq]
      have h1 := norm_sq_sub_le_two r₂ (schurS20 F b ξ e * u 0)
      have h2 : ‖schurS20 F b ξ e * u 0‖ ^ 2 ≤
          regA_MS20 K Λ₀ ^ 2 * ‖z‖ ^ 2 * (regA_Cu0 K Λ₀ * E_ABC) := by
        rw [norm_mul, mul_pow]
        exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hS20 2) hu0
          (sq_nonneg _) (by positivity)).trans_eq (by ring)
      linarith only [h1, hr2, h2]
    have hz2 : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hzp
    unfold regA_Cu4; nlinarith only [hsq, hup, hz2]
  exact ⟨hu0, hu3, hu4⟩

/-- Helper 2 for Regime A: back-substitution bounds on `(u 1, u 2, u 5)` and total `normSq6`. -/
private lemma regimeA_normSq6_le {F K Λ₀ a₁ a₂ b ξ e : ℝ}
    (hF : 0 < F) (hK : 0 < K) (hΛ : 1 ≤ Λ₀)
    (ha1K : |a₁| / ‖zParam F ξ‖ ≤ K) (ha2K : |a₂| / ‖zParam F ξ‖ ≤ K)
    (hbK : |b| / ‖zParam F ξ‖ ≤ K) (he0 : 0 ≤ e) (heΛ : e ≤ Λ₀ * ‖zParam F ξ‖)
    (u : Fin 6 → ℂ) :
    normSq6 u ≤ regA_Ctot K Λ₀ *
      (‖coeffA F a₁ ξ e u‖ ^ 2 + ‖coeffB F b ξ e u‖ ^ 2 + ‖coeffC F a₂ ξ u‖ ^ 2 +
        normSq3 (divScatCurved F a₁ a₂ b ξ e 0 u) / ‖zParam F ξ‖ ^ 2) := by
  set z := zParam F ξ
  have hzp : 0 < ‖z‖ := norm_zParam_pos hF ξ
  have hez : e / ‖z‖ ≤ Λ₀ := (div_le_iff₀ hzp).2 heΛ
  have hs2_le2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  set A := coeffA F a₁ ξ e u
  set B := coeffB F b ξ e u
  set C := coeffC F a₂ ξ u
  set g := divScatCurved F a₁ a₂ b ξ e 0 u
  set E_ABC : ℝ := ‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2 + normSq3 g / ‖z‖ ^ 2
  have hg_nn : 0 ≤ normSq3 g / ‖z‖ ^ 2 := div_nonneg (normSq3_nonneg g) (sq_nonneg _)
  have hA_le : ‖A‖ ^ 2 ≤ E_ABC := by dsimp only [E_ABC]; linarith [sq_nonneg ‖B‖, sq_nonneg ‖C‖]
  have hB_le : ‖B‖ ^ 2 ≤ E_ABC := by dsimp only [E_ABC]; linarith [sq_nonneg ‖A‖, sq_nonneg ‖C‖]
  have hC_le : ‖C‖ ^ 2 ≤ E_ABC := by dsimp only [E_ABC]; linarith [sq_nonneg ‖A‖, sq_nonneg ‖B‖]
  obtain ⟨hu0, hu3, hu4⟩ := regimeA_schur_u0_u3_u4 hF hK hΛ ha1K ha2K hbK he0 heΛ u
  have hquad_bd : ‖-(e / z) ^ 2 + 2 * (a₁ : ℂ) / z‖ ≤ Λ₀ ^ 2 + 2 * K := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_neg, norm_pow, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg he0, Real.norm_eq_abs]
    have hsq : (e / ‖z‖) ^ 2 ≤ Λ₀ ^ 2 := pow_le_pow_left₀ (by positivity) hez 2
    rw [mul_div_assoc]; linarith only [hsq, ha1K]
  have hu1 : ‖u 1‖ ^ 2 ≤ regA_Cu1 K Λ₀ * E_ABC := by
    have heq : u 1 = A + (-((-(e / z) ^ 2 + 2 * (a₁ : ℂ) / z) * u 0)) +
        (-(((Real.sqrt 2 : ℝ) : ℂ) * Complex.I * (e : ℂ) / z * u 3)) := by
      dsimp only [A, coeffA]; ring
    rw [heq]
    have h1 := norm_sq_sum3_le A (-((-(e / z) ^ 2 + 2 * (a₁ : ℂ) / z) * u 0))
      (-(((Real.sqrt 2 : ℝ) : ℂ) * Complex.I * (e : ℂ) / z * u 3))
    have ht1 : ‖-((-(e / z) ^ 2 + 2 * (a₁ : ℂ) / z) * u 0)‖ ^ 2 ≤
        (Λ₀ ^ 2 + 2 * K) ^ 2 * (regA_Cu0 K Λ₀ * E_ABC) := by
      rw [norm_neg, norm_mul, mul_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hquad_bd 2) hu0
        (sq_nonneg _) (by positivity)
    have ht2 : ‖-(((Real.sqrt 2 : ℝ) : ℂ) * Complex.I * (e : ℂ) / z * u 3)‖ ^ 2 ≤
        2 * Λ₀ ^ 2 * (regA_Cu3 K Λ₀ * E_ABC) := by
      rw [norm_neg, norm_mul, mul_pow]
      have hc : ‖((Real.sqrt 2 : ℝ) : ℂ) * Complex.I * (e : ℂ) / z‖ ^ 2 ≤ 2 * Λ₀ ^ 2 := by
        simp only [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_of_nonneg he0]
        rw [mul_div_assoc, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hez 2) (by norm_num)
      exact mul_le_mul hc hu3 (sq_nonneg _) (by positivity)
    unfold regA_Cu1; linarith only [h1, ht1, ht2, hA_le]
  have hu2 : ‖u 2‖ ^ 2 ≤ regA_Cu2 K Λ₀ * E_ABC := by
    have heq : u 2 = C - 2 * (a₂ : ℂ) / z * u 0 := by dsimp only [C, coeffC]; ring
    rw [heq]
    have h1 := norm_sq_sub_le_two C (2 * (a₂ : ℂ) / z * u 0)
    have ht : ‖2 * (a₂ : ℂ) / z * u 0‖ ^ 2 ≤ (2 * K) ^ 2 * (regA_Cu0 K Λ₀ * E_ABC) := by
      rw [norm_mul, mul_pow]
      have hc : ‖2 * (a₂ : ℂ) / z‖ ^ 2 ≤ (2 * K) ^ 2 := by
        simp only [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
        rw [mul_div_assoc]
        exact pow_le_pow_left₀ (by positivity) (by linarith only [ha2K]) 2
      exact mul_le_mul hc hu0 (sq_nonneg _) (by positivity)
    unfold regA_Cu2; linarith only [h1, ht, hC_le]
  have hu5 : ‖u 5‖ ^ 2 ≤ regA_Cu5 K Λ₀ * E_ABC := by
    have heq : u 5 = B + (-(2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) / z * u 0)) +
        (-(Complex.I * (e : ℂ) / z * u 4)) := by dsimp only [B, coeffB]; ring
    rw [heq]
    have h1 := norm_sq_sum3_le B (-(2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) / z * u 0))
      (-(Complex.I * (e : ℂ) / z * u 4))
    have ht1 : ‖-(2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) / z * u 0)‖ ^ 2 ≤
        (4 * K) ^ 2 * (regA_Cu0 K Λ₀ * E_ABC) := by
      rw [norm_neg, norm_mul, mul_pow]
      have hc : ‖2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) / z‖ ^ 2 ≤ (4 * K) ^ 2 := by
        simp only [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_eq_abs]
        have hle : 2 * Real.sqrt 2 * |b| / ‖z‖ ≤ 4 * K := by
          rw [mul_div_assoc]
          have := mul_le_mul hs2_le2 hbK (by positivity) (by norm_num)
          linarith only [this]
        exact pow_le_pow_left₀ (by positivity) hle 2
      exact mul_le_mul hc hu0 (sq_nonneg _) (by positivity)
    have ht2 : ‖-(Complex.I * (e : ℂ) / z * u 4)‖ ^ 2 ≤ Λ₀ ^ 2 * (regA_Cu4 K Λ₀ * E_ABC) := by
      rw [norm_neg, norm_mul, mul_pow]
      have hc : ‖Complex.I * (e : ℂ) / z‖ ^ 2 ≤ Λ₀ ^ 2 := by
        simp only [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg he0]
        exact pow_le_pow_left₀ (by positivity) hez 2
      exact mul_le_mul hc hu4 (sq_nonneg _) (by positivity)
    unfold regA_Cu5; linarith only [h1, ht1, ht2, hB_le]
  unfold normSq6 regA_Ctot; linarith only [hu0, hu1, hu2, hu3, hu4, hu5]

/-- **Regime A (`0 ≤ e ≤ Λ₀ ‖z‖`)**: algebraic inversion via the arrow `3 × 3` Schur complement
and exact `‖schur3Det‖ ≥ ‖z‖³ / 2` bound. -/
theorem regimeA_coercive {F κ_min κ_max Λ₀ : ℝ}
    (hF : 0 < F) (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hΛ : 1 ≤ Λ₀) :
    ∃ cA > 0, ∀ (a₁ a₂ b ξ e : ℝ),
      (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      0 ≤ e → e ≤ Λ₀ * ‖zParam F ξ‖ →
      ∀ u : Fin 6 → ℂ,
        cA / Real.sqrt (‖zParam F ξ‖ ^ 2 + e ^ 2) * normSq6 u ≤
          scatNormalQuad F a₁ a₂ b ξ e 0 u + gaugePenalty F a₁ a₂ b ξ e 0 u := by
  set K : ℝ := κ_max / F
  have hK : 0 < K := div_pos (lt_of_lt_of_le hκmin hκle) hF
  set C_tot : ℝ := regA_Ctot K Λ₀
  have hCtot : 0 < C_tot := regA_Ctot_pos hK hΛ
  set wA : ℝ := Real.exp (-(F * Λ₀ ^ 2) / (2 * κ_min)) * (Real.pi / 2)
  set wG : ℝ := 1 / (1 + Λ₀ ^ 2)
  have hwA : 0 < wA := mul_pos (Real.exp_pos _) (half_pos Real.pi_pos)
  have hwG : 0 < wG := by positivity
  refine ⟨min wA wG / C_tot, by positivity, fun a₁ a₂ b ξ e hbend he0 heΛ u => ?_⟩
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκmin hκle
  have hzb : F ≤ ‖zParam F ξ‖ := le_norm_zParam hF ξ
  have hzp : 0 < ‖zParam F ξ‖ := norm_zParam_pos hF ξ
  obtain ⟨ha1, ha2, hb⟩ :=
    bend_coeff_bounds (fun θ => ⟨lt_of_lt_of_le hκmin (hbend θ).1, (hbend θ).2⟩)
  have ha1K : |a₁| / ‖zParam F ξ‖ ≤ K :=
    (div_le_div_of_nonneg_right ha1 hzp.le).trans (div_le_div_of_nonneg_left hκmax.le hF hzb)
  have ha2K : |a₂| / ‖zParam F ξ‖ ≤ K :=
    (div_le_div_of_nonneg_right ha2 hzp.le).trans (div_le_div_of_nonneg_left hκmax.le hF hzb)
  have hbK : |b| / ‖zParam F ξ‖ ≤ K :=
    (div_le_div_of_nonneg_right hb hzp.le).trans (div_le_div_of_nonneg_left hκmax.le hF hzb)
  have hnorm_le := regimeA_normSq6_le hF hK hΛ ha1K ha2K hbK he0 heΛ u
  set z := zParam F ξ
  set A := coeffA F a₁ ξ e u
  set B := coeffB F b ξ e u
  set C := coeffC F a₂ ξ u
  set g := divScatCurved F a₁ a₂ b ξ e 0 u
  set R : ℝ := Real.sqrt (‖z‖ ^ 2 + e ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hz_le_R : ‖z‖ ≤ R := by
    rw [Real.le_sqrt hzp.le (by positivity)]; nlinarith only [sq_nonneg e]
  have hquad_low : wA / R * (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2) ≤
      scatNormalQuad F a₁ a₂ b ξ e 0 u := by
    unfold scatNormalQuad
    have hExp : ∀ θ : ℝ, Real.exp (-(F * Λ₀ ^ 2) / (2 * κ_min)) ≤
        Real.exp (-(F * (e * Real.cos θ + 0 * Real.sin θ) ^ 2) /
          (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖z‖ ^ 2)) := by
      intro θ
      apply Real.exp_le_exp.2
      have hκθ := (hbend θ).1
      rw [neg_div, neg_div, neg_le_neg_iff]
      have hnum : (e * Real.cos θ + 0 * Real.sin θ) ^ 2 ≤ Λ₀ ^ 2 * ‖z‖ ^ 2 := by
        rw [zero_mul, add_zero]
        have h1 : |e * Real.cos θ| ≤ Λ₀ * ‖z‖ := by
          rw [abs_mul, abs_of_nonneg he0]
          exact (mul_le_of_le_one_right he0 (Real.abs_cos_le_one θ)).trans heΛ
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs] at h2
        exact h2.trans_eq (mul_pow _ _ _)
      calc F * (e * Real.cos θ + 0 * Real.sin θ) ^ 2 /
            (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖z‖ ^ 2)
          ≤ F * (Λ₀ ^ 2 * ‖z‖ ^ 2) / (2 * κ_min * ‖z‖ ^ 2) := by gcongr
        _ = F * Λ₀ ^ 2 / (2 * κ_min) := by field_simp [hzp.ne']
    have hrc : Continuous (fun θ : ℝ => rayEval F a₁ a₂ b ξ e 0 θ u) := by
      simp_rw [rayEval_rotated_eq_trig]; fun_prop
    have hint_rhs : IntervalIntegrable (fun θ : ℝ =>
        (1 / ‖z‖) * Real.exp (-(F * (e * Real.cos θ + 0 * Real.sin θ) ^ 2) /
          (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖z‖ ^ 2)) *
          ‖rayEval F a₁ a₂ b ξ e 0 θ u‖ ^ 2) volume 0 (2 * Real.pi) := by
      refine Continuous.intervalIntegrable ?_ _ _
      have hbc : Continuous (fun θ : ℝ => bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) := by
        unfold bendForm; fun_prop
      have hbne : ∀ θ, 2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖z‖ ^ 2 ≠ 0 := fun θ =>
        (mul_pos (mul_pos two_pos (lt_of_lt_of_le hκmin (hbend θ).1)) (sq_pos_of_pos hzp)).ne'
      exact Continuous.mul (Continuous.mul continuous_const
        (Real.continuous_exp.comp ((continuous_const.mul ((continuous_const.mul Real.continuous_cos
          |>.add (continuous_const.mul Real.continuous_sin)).pow 2)).neg.div
          ((continuous_const.mul hbc).mul continuous_const) hbne)))
        (hrc.norm.pow 2)
    have hmono : (1 / ‖z‖) * Real.exp (-(F * Λ₀ ^ 2) / (2 * κ_min)) *
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖rayEval F a₁ a₂ b ξ e 0 θ u‖ ^ 2) ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (1 / ‖z‖) * Real.exp (-(F * (e * Real.cos θ + 0 * Real.sin θ) ^ 2) /
            (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖z‖ ^ 2)) *
            ‖rayEval F a₁ a₂ b ξ e 0 θ u‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by positivity)
        ((continuous_const.mul (hrc.norm.pow 2)).intervalIntegrable _ _) hint_rhs fun θ _ => ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hExp θ) (by positivity)) (sq_nonneg _)
    have htrig : Real.pi / 2 * (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2) ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖rayEval F a₁ a₂ b ξ e 0 θ u‖ ^ 2 := by
      simp_rw [rayEval_rotated_eq_trig]; exact integral_quad_trig_ge A B C
    have h1R : 1 / R ≤ 1 / ‖z‖ := one_div_le_one_div_of_le hzp hz_le_R
    calc wA / R * (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2)
        = (1 / R) * Real.exp (-(F * Λ₀ ^ 2) / (2 * κ_min)) *
            (Real.pi / 2 * (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2)) := by dsimp only [wA]; ring
      _ ≤ (1 / ‖z‖) * Real.exp (-(F * Λ₀ ^ 2) / (2 * κ_min)) *
            (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖rayEval F a₁ a₂ b ξ e 0 θ u‖ ^ 2) := by gcongr
      _ ≤ _ := hmono
  have hgauge_low : wG / R * (normSq3 g / ‖z‖ ^ 2) ≤ gaugePenalty F a₁ a₂ b ξ e 0 u := by
    unfold gaugePenalty
    have hR2_le : R ^ 2 ≤ (1 + Λ₀ ^ 2) * ‖z‖ ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      have hsq : e ^ 2 ≤ (Λ₀ * ‖z‖) ^ 2 := pow_le_pow_left₀ he0 heΛ 2
      nlinarith only [hsq]
    have h1 : wG / R * (normSq3 g / ‖z‖ ^ 2) =
        normSq3 g / (R * ((1 + Λ₀ ^ 2) * ‖z‖ ^ 2)) := by
      dsimp only [wG]; field_simp [hR_pos.ne', hzp.ne']
    have h2 : (1 / Real.sqrt (‖z‖ ^ 2 + e ^ 2 + 0 ^ 2) ^ 3) * normSq3 g =
        normSq3 g / (R * R ^ 2) := by
      have : Real.sqrt (‖z‖ ^ 2 + e ^ 2 + 0 ^ 2) = R := by simp [R]
      rw [this]; field_simp [hR_pos.ne']
    rw [h1, h2]
    exact div_le_div_of_nonneg_left (normSq3_nonneg g) (by positivity)
      (mul_le_mul_of_nonneg_left hR2_le hR_pos.le)
  have hg_nn : 0 ≤ normSq3 g / ‖z‖ ^ 2 := div_nonneg (normSq3_nonneg g) (sq_nonneg _)
  calc min wA wG / C_tot / R * normSq6 u
      ≤ min wA wG / R * (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2 + normSq3 g / ‖z‖ ^ 2) := by
        have h := mul_le_mul_of_nonneg_left hnorm_le (by positivity : 0 ≤ min wA wG / C_tot / R)
        refine h.trans_eq ?_; dsimp only [C_tot] at hCtot ⊢; field_simp [hCtot.ne', hR_pos.ne']
    _ = min wA wG / R * (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2) +
          min wA wG / R * (normSq3 g / ‖z‖ ^ 2) := by ring
    _ ≤ wA / R * (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2) + wG / R * (normSq3 g / ‖z‖ ^ 2) := by
        gcongr
        · exact min_le_left _ _
        · exact min_le_right _ _
    _ ≤ scatNormalQuad F a₁ a₂ b ξ e 0 u + gaugePenalty F a₁ a₂ b ξ e 0 u :=
        add_le_add hquad_low hgauge_low

/-- Helper: pointwise polynomial remainder bound in Regime B (`2 ‖z‖ ≤ e`). -/
private lemma regimeB_poly_rem {F κ_max a₁ a₂ b ξ e s : ℝ}
    (hF : 0 < F) (hκmax : 0 < κ_max) (ha1 : |a₁| ≤ κ_max) (ha2 : |a₂| ≤ κ_max)
    (hb : |b| ≤ κ_max) (heΛ : 2 * ‖zParam F ξ‖ ≤ e) (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (u : Fin 6 → ℂ) :
    let z := zParam F ξ
    let ε := ‖z‖ / e
    let uhat : ℂ := ((‖z‖ : ℝ) : ℂ) / z
    let c₀ : ℂ := u 2 + 2 * (a₂ : ℂ) / z * u 0
    let c₁ : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) * Complex.I * uhat * u 4
    let c₂ : ℂ := -(uhat ^ 2) * u 0
    let θ := Real.pi / 2 - Real.arcsin (ε * s)
    ‖rayEval F a₁ a₂ b ξ e 0 θ u - (c₀ + c₁ * (s : ℂ) + c₂ * ((s ^ 2 : ℝ) : ℂ))‖ ^ 2 ≤
      6 * ((6 * (κ_max / F)) ^ 2 + 8) * ε ^ 2 * normSq6 u := by
  intro z ε uhat c₀ c₁ c₂ θ
  have hzb : F ≤ ‖z‖ := le_norm_zParam hF ξ
  have hzp : 0 < ‖z‖ := norm_zParam_pos hF ξ
  have hep : 0 < e := by linarith
  have hεp : 0 < ε := div_pos hzp hep
  have hεhalf : ε ≤ 1 / 2 := (div_le_iff₀ hep).2 (by linarith)
  have huhat_n : ‖uhat‖ = 1 := by
    dsimp only [uhat]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hzp.le,
      div_self hzp.ne']
  have hsabs : |s| ≤ 1 := abs_le.2 hs
  have hεs_le_ε : |ε * s| ≤ ε := by
    rw [abs_mul, abs_of_pos hεp]; exact mul_le_of_le_one_right hεp.le hsabs
  have hεs1 : -1 ≤ ε * s ∧ ε * s ≤ 1 := abs_le.1 (hεs_le_ε.trans (by linarith))
  have hcos : Real.cos θ = ε * s := by
    dsimp only [θ]; rw [Real.cos_pi_div_two_sub, Real.sin_arcsin hεs1.1 hεs1.2]
  have hsin : Real.sin θ = Real.sqrt (1 - (ε * s) ^ 2) := by
    dsimp only [θ]; rw [Real.sin_pi_div_two_sub, Real.cos_arcsin]
  set w₂ : ℝ := Real.sqrt (1 - (ε * s) ^ 2)
  have hw2_nn : 0 ≤ w₂ := Real.sqrt_nonneg _
  have hw2_le1 : w₂ ≤ 1 := by rw [Real.sqrt_le_one]; nlinarith only [sq_nonneg (ε * s)]
  have hw2_sq : w₂ ^ 2 = 1 - (ε * s) ^ 2 :=
    Real.sq_sqrt (by nlinarith only [hεs1.1, hεs1.2])
  have hw2_sub : |w₂ - 1| ≤ ε := by
    have h1 : 0 ≤ 1 - w₂ := by linarith
    rw [abs_sub_comm, abs_of_nonneg h1]
    have h2 : (1 - w₂) * (1 + w₂) = (ε * s) ^ 2 := by nlinarith only [hw2_sq]
    have h3 : (ε * s) ^ 2 ≤ ε ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hεs_le_ε 2; rwa [sq_abs] at this
    nlinarith only [h1, hw2_nn, h2, h3, hεhalf, hεp]
  have hdiff : rayEval F a₁ a₂ b ξ e 0 θ u - (c₀ + c₁ * (s : ℂ) + c₂ * ((s ^ 2 : ℝ) : ℂ)) =
      (2 * ((((a₁ - a₂) * (ε * s) ^ 2 + 2 * b * (ε * s) * w₂ : ℝ) : ℂ)) / z) * u 0 +
      (((ε * s) ^ 2 : ℝ) : ℂ) * u 1 +
      ((-((ε * s) ^ 2) : ℝ) : ℂ) * u 2 +
      (((Real.sqrt 2 : ℝ) : ℂ) * ((ε * s : ℝ) : ℂ) * (Complex.I * uhat * (s : ℂ))) * u 3 +
      (((Real.sqrt 2 : ℝ) : ℂ) * (((w₂ - 1 : ℝ) : ℂ)) * (Complex.I * uhat * (s : ℂ))) * u 4 +
      (((Real.sqrt 2 : ℝ) : ℂ) * ((ε * s * w₂ : ℝ) : ℂ)) * u 5 := by
    unfold rayEval rayVec bendForm
    dsimp only [c₀, c₁, c₂, uhat]
    simp only [zero_mul, add_zero]
    rw [hcos, hsin]
    have hεC : (ε : ℂ) = ((‖zParam F ξ‖ : ℝ) : ℂ) / (e : ℂ) := by
      dsimp only [ε, z]; push_cast; rfl
    have hw2C : (w₂ : ℂ) ^ 2 = 1 - (ε : ℂ) ^ 2 * (s : ℂ) ^ 2 := by
      have h : w₂ ^ 2 = 1 - ε ^ 2 * s ^ 2 := by rw [hw2_sq]; ring
      exact_mod_cast h
    have hzne : zParam F ξ ≠ 0 := zParam_ne_zero hF ξ
    have hene : (e : ℂ) ≠ 0 := by exact_mod_cast hep.ne'
    dsimp only [z]
    push_cast
    rw [hw2C, hεC]
    field_simp [hzne, hene]
    ring
  rw [hdiff]
  refine (norm_sq_sum6_le _ _ _ _ _ _).trans ?_
  have hεsq_le_ε : (ε * s) ^ 2 ≤ ε := by
    have := pow_le_pow_left₀ (abs_nonneg _) hεs_le_ε 2
    rw [sq_abs] at this; nlinarith only [this, hεhalf, hεp]
  have h0 : ‖2 * ((((a₁ - a₂) * (ε * s) ^ 2 + 2 * b * (ε * s) * w₂ : ℝ) : ℂ)) / z * u 0‖ ^ 2 ≤
      (6 * (κ_max / F)) ^ 2 * ε ^ 2 * ‖u 0‖ ^ 2 := by
    rw [norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      mul_pow]
    have hnum : |(a₁ - a₂) * (ε * s) ^ 2 + 2 * b * (ε * s) * w₂| ≤ 3 * κ_max * ε := by
      have h1 : |a₁ - a₂| ≤ 2 * κ_max := (abs_sub a₁ a₂).trans (by linarith only [ha1, ha2])
      have h2 : |(ε * s) ^ 2| ≤ ε / 2 := by
        rw [abs_of_nonneg (sq_nonneg _)]
        have := pow_le_pow_left₀ (abs_nonneg _) hεs_le_ε 2
        rw [sq_abs] at this; nlinarith only [this, hεhalf, hεp]
      have h3 : |2 * b * (ε * s) * w₂| ≤ 2 * κ_max * ε := by
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg hw2_nn, abs_of_pos hεp]
        have hsw : |s| * w₂ ≤ 1 := by nlinarith only [hsabs, hw2_le1, abs_nonneg s, hw2_nn]
        calc 2 * |b| * (ε * |s|) * w₂ = 2 * |b| * ε * (|s| * w₂) := by ring
          _ ≤ 2 * κ_max * ε * 1 := by gcongr
          _ = 2 * κ_max * ε := mul_one _
      calc |(a₁ - a₂) * (ε * s) ^ 2 + 2 * b * (ε * s) * w₂|
          ≤ |(a₁ - a₂) * (ε * s) ^ 2| + |2 * b * (ε * s) * w₂| := abs_add_le _ _
        _ = |a₁ - a₂| * |(ε * s) ^ 2| + |2 * b * (ε * s) * w₂| := by rw [abs_mul]
        _ ≤ (2 * κ_max) * (ε / 2) + 2 * κ_max * ε := by gcongr
        _ = 3 * κ_max * ε := by ring
    have hfrac : 2 * |(a₁ - a₂) * (ε * s) ^ 2 + 2 * b * (ε * s) * w₂| / ‖z‖ ≤
        6 * (κ_max / F) * ε := by
      calc 2 * |(a₁ - a₂) * (ε * s) ^ 2 + 2 * b * (ε * s) * w₂| / ‖z‖
          ≤ 2 * (3 * κ_max * ε) / F := by gcongr
        _ = 6 * (κ_max / F) * ε := by ring
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hfrac 2)
      (sq_nonneg _)).trans_eq (by ring)
  have h1 : ‖(((ε * s) ^ 2 : ℝ) : ℂ) * u 1‖ ^ 2 ≤ ε ^ 2 * ‖u 1‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hεsq_le_ε 2) (sq_nonneg _)
  have h2 : ‖((-((ε * s) ^ 2) : ℝ) : ℂ) * u 2‖ ^ 2 ≤ ε ^ 2 * ‖u 2‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, norm_neg, Real.norm_of_nonneg (sq_nonneg _), mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hεsq_le_ε 2) (sq_nonneg _)
  have h3 : ‖(((Real.sqrt 2 : ℝ) : ℂ) * ((ε * s : ℝ) : ℂ) *
      (Complex.I * uhat * (s : ℂ))) * u 3‖ ^ 2 ≤ 2 * ε ^ 2 * ‖u 3‖ ^ 2 := by
    simp only [norm_mul, Complex.norm_I, huhat_n, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_eq_abs, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h1' : |ε| ^ 2 * |s| ^ 2 ≤ ε ^ 2 := by
      rw [← mul_pow, ← abs_mul]; exact pow_le_pow_left₀ (abs_nonneg _) hεs_le_ε 2
    have h2' : |s| ^ 2 ≤ 1 := by nlinarith only [hsabs, abs_nonneg s]
    calc 2 * (|ε| ^ 2 * |s| ^ 2) * |s| ^ 2 * ‖u 3‖ ^ 2
        ≤ 2 * ε ^ 2 * 1 * ‖u 3‖ ^ 2 := by gcongr
      _ = 2 * ε ^ 2 * ‖u 3‖ ^ 2 := by ring
  have h4 : ‖(((Real.sqrt 2 : ℝ) : ℂ) * (((w₂ - 1 : ℝ) : ℂ)) *
      (Complex.I * uhat * (s : ℂ))) * u 4‖ ^ 2 ≤ 2 * ε ^ 2 * ‖u 4‖ ^ 2 := by
    simp only [norm_mul, Complex.norm_I, huhat_n, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_eq_abs, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have ha : |w₂ - 1| ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hw2_sub 2
    have hb' : |s| ^ 2 ≤ 1 := by nlinarith only [hsabs, abs_nonneg s]
    calc 2 * |w₂ - 1| ^ 2 * |s| ^ 2 * ‖u 4‖ ^ 2
        ≤ 2 * ε ^ 2 * 1 * ‖u 4‖ ^ 2 := by gcongr
      _ = 2 * ε ^ 2 * ‖u 4‖ ^ 2 := by ring
  have h5 : ‖(((Real.sqrt 2 : ℝ) : ℂ) * ((ε * s * w₂ : ℝ) : ℂ)) * u 5‖ ^ 2 ≤
      2 * ε ^ 2 * ‖u 5‖ ^ 2 := by
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      Real.norm_eq_abs, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hsw : |ε * s * w₂| ≤ ε := by
      rw [abs_mul, abs_of_nonneg hw2_nn]
      exact (mul_le_of_le_one_right (abs_nonneg _) hw2_le1).trans hεs_le_ε
    have h1' : |ε| ^ 2 * |s| ^ 2 * |w₂| ^ 2 ≤ ε ^ 2 := by
      rw [← mul_pow, ← mul_pow, ← abs_mul, ← abs_mul]
      exact pow_le_pow_left₀ (abs_nonneg _) hsw 2
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1' (by norm_num)) (sq_nonneg _)
  set C0 : ℝ := (6 * (κ_max / F)) ^ 2 + 8
  have hC1 : (6 * (κ_max / F)) ^ 2 ≤ C0 := by dsimp only [C0]; linarith
  have hC2 : (2 : ℝ) ≤ C0 := by dsimp only [C0]; nlinarith only [sq_nonneg (6 * (κ_max / F))]
  have hC3 : (1 : ℝ) ≤ C0 := by dsimp only [C0]; nlinarith only [sq_nonneg (6 * (κ_max / F))]
  have h0' : (6 * (κ_max / F)) ^ 2 * ε ^ 2 * ‖u 0‖ ^ 2 ≤ C0 * ε ^ 2 * ‖u 0‖ ^ 2 := by gcongr
  have h1' : ε ^ 2 * ‖u 1‖ ^ 2 ≤ C0 * ε ^ 2 * ‖u 1‖ ^ 2 := by
    calc ε ^ 2 * ‖u 1‖ ^ 2 = 1 * ε ^ 2 * ‖u 1‖ ^ 2 := by ring
      _ ≤ C0 * ε ^ 2 * ‖u 1‖ ^ 2 := by gcongr
  have h2' : ε ^ 2 * ‖u 2‖ ^ 2 ≤ C0 * ε ^ 2 * ‖u 2‖ ^ 2 := by
    calc ε ^ 2 * ‖u 2‖ ^ 2 = 1 * ε ^ 2 * ‖u 2‖ ^ 2 := by ring
      _ ≤ C0 * ε ^ 2 * ‖u 2‖ ^ 2 := by gcongr
  have h3' : 2 * ε ^ 2 * ‖u 3‖ ^ 2 ≤ C0 * ε ^ 2 * ‖u 3‖ ^ 2 := by gcongr
  have h4' : 2 * ε ^ 2 * ‖u 4‖ ^ 2 ≤ C0 * ε ^ 2 * ‖u 4‖ ^ 2 := by gcongr
  have h5' : 2 * ε ^ 2 * ‖u 5‖ ^ 2 ≤ C0 * ε ^ 2 * ‖u 5‖ ^ 2 := by gcongr
  unfold normSq6
  linarith only [h0, h1, h2, h3, h4, h5, h0', h1', h2', h3', h4', h5']

/-- Helper: diagonal control of `(u 1, u 3, u 5)` from `divScatCurved` in Regime B. -/
private lemma regimeB_div_bound {F κ_max a₁ a₂ b ξ e : ℝ}
    (hF : 0 < F) (hκmax : 0 < κ_max) (ha1 : |a₁| ≤ κ_max) (ha2 : |a₂| ≤ κ_max)
    (hb : |b| ≤ κ_max) (heΛ : 2 * ‖zParam F ξ‖ ≤ e) (u : Fin 6 → ℂ) :
    let K := κ_max / F
    let ε := ‖zParam F ξ‖ / e
    ‖u 1‖ ^ 2 + ‖u 3‖ ^ 2 + ‖u 5‖ ^ 2 ≤
      4 * (normSq3 (divScatCurved F a₁ a₂ b ξ e 0 u) / e ^ 2) +
      4 * (16 * (1 + 16 * K ^ 2) + 2) * ε ^ 2 * normSq6 u := by
  intro K ε
  set z := zParam F ξ
  have hzb : F ≤ ‖z‖ := le_norm_zParam hF ξ
  have hzp : 0 < ‖z‖ := norm_zParam_pos hF ξ
  have hep : 0 < e := by linarith
  have heC : (e : ℂ) ≠ 0 := by exact_mod_cast hep.ne'
  have hεp : 0 < ε := div_pos hzp hep
  have hinv_e : 1 / e ≤ ε / F := by
    dsimp only [ε]; rw [div_div, div_le_div_iff₀ hep (mul_pos hep hF)]; nlinarith only [hzb, hep]
  set g := divScatCurved F a₁ a₂ b ξ e 0 u
  have hu1_b : ‖u 1‖ ^ 2 ≤ 2 * (‖g 1‖ ^ 2 / e ^ 2) + ε ^ 2 * ‖u 3‖ ^ 2 := by
    have hg1_eq : -(Complex.I * u 1) = g 1 / (e : ℂ) + starRingEnd ℂ z /
        (((Real.sqrt 2 : ℝ) : ℂ) * (e : ℂ)) * u 3 := by
      dsimp only [g, z, divScatCurved]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_div, sub_zero]
      field_simp [heC, sqrt2_ne_zero_complex]; ring
    have h1 : ‖u 1‖ ^ 2 = ‖-(Complex.I * u 1)‖ ^ 2 := by simp
    rw [h1, hg1_eq]
    have htri := norm_sq_add_le_two (g 1 / (e : ℂ))
      (starRingEnd ℂ z / (((Real.sqrt 2 : ℝ) : ℂ) * (e : ℂ)) * u 3)
    have ht1 : ‖g 1 / (e : ℂ)‖ ^ 2 = ‖g 1‖ ^ 2 / e ^ 2 := by
      rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg hep.le]
    have ht2 : ‖starRingEnd ℂ z / (((Real.sqrt 2 : ℝ) : ℂ) * (e : ℂ)) * u 3‖ ^ 2 =
        ε ^ 2 / 2 * ‖u 3‖ ^ 2 := by
      simp only [norm_mul, norm_div, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_of_nonneg hep.le,
        mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      dsimp only [ε]; ring
    linarith only [htri, ht1, ht2]
  have hu5_b : ‖u 5‖ ^ 2 ≤ 4 * (‖g 2‖ ^ 2 / e ^ 2) + 2 * ε ^ 2 * ‖u 4‖ ^ 2 := by
    have hg2_eq : -(Complex.I / ((Real.sqrt 2 : ℝ) : ℂ) * u 5) =
        g 2 / (e : ℂ) + starRingEnd ℂ z / (((Real.sqrt 2 : ℝ) : ℂ) * (e : ℂ)) * u 4 := by
      dsimp only [g, z, divScatCurved]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
      field_simp [heC, sqrt2_ne_zero_complex]; ring
    have h1 : ‖u 5‖ ^ 2 / 2 = ‖-(Complex.I / ((Real.sqrt 2 : ℝ) : ℂ) * u 5)‖ ^ 2 := by
      rw [norm_neg, norm_mul, norm_div, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow, div_pow, one_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    have htri := norm_sq_add_le_two (g 2 / (e : ℂ))
      (starRingEnd ℂ z / (((Real.sqrt 2 : ℝ) : ℂ) * (e : ℂ)) * u 4)
    have ht1 : ‖g 2 / (e : ℂ)‖ ^ 2 = ‖g 2‖ ^ 2 / e ^ 2 := by
      rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg hep.le]
    have ht2 : ‖starRingEnd ℂ z / (((Real.sqrt 2 : ℝ) : ℂ) * (e : ℂ)) * u 4‖ ^ 2 =
        ε ^ 2 / 2 * ‖u 4‖ ^ 2 := by
      simp only [norm_mul, norm_div, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_of_nonneg hep.le,
        mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      dsimp only [ε]; ring
    rw [← hg2_eq, ← h1] at htri
    linarith only [htri, ht1, ht2]
  have hu3_b : ‖u 3‖ ^ 2 ≤ 4 * (‖g 0‖ ^ 2 / e ^ 2) +
      16 * (1 + 16 * K ^ 2) * ε ^ 2 * normSq6 u := by
    have hg0_eq : -(Complex.I / ((Real.sqrt 2 : ℝ) : ℂ) * u 3) =
        g 0 / (e : ℂ) - (-starRingEnd ℂ z / (e : ℂ) * u 0 + 2 * (a₁ : ℂ) / (e : ℂ) * u 1 +
          2 * (a₂ : ℂ) / (e : ℂ) * u 2 +
          2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) / (e : ℂ) * u 5) := by
      dsimp only [g, z, divScatCurved]
      simp only [Complex.ofReal_zero, mul_zero, zero_div, zero_mul, sub_zero]
      field_simp [heC, sqrt2_ne_zero_complex]; ring
    have h1 : ‖u 3‖ ^ 2 / 2 = ‖-(Complex.I / ((Real.sqrt 2 : ℝ) : ℂ) * u 3)‖ ^ 2 := by
      rw [norm_neg, norm_mul, norm_div, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow, div_pow, one_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    have htri := norm_sq_sub_le_two (g 0 / (e : ℂ))
      (-starRingEnd ℂ z / (e : ℂ) * u 0 + 2 * (a₁ : ℂ) / (e : ℂ) * u 1 +
        2 * (a₂ : ℂ) / (e : ℂ) * u 2 +
        2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) / (e : ℂ) * u 5)
    rw [← hg0_eq, ← h1] at htri
    have hrem := norm_sq_sum4_le (-starRingEnd ℂ z / (e : ℂ) * u 0)
      (2 * (a₁ : ℂ) / (e : ℂ) * u 1) (2 * (a₂ : ℂ) / (e : ℂ) * u 2)
      (2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) / (e : ℂ) * u 5)
    have ha1e : 2 * |a₁| / e ≤ 2 * K * ε := by
      calc 2 * |a₁| / e = 2 * |a₁| * (1 / e) := by ring
        _ ≤ 2 * κ_max * (ε / F) := by gcongr
        _ = 2 * K * ε := by dsimp only [K]; ring
    have ha2e : 2 * |a₂| / e ≤ 2 * K * ε := by
      calc 2 * |a₂| / e = 2 * |a₂| * (1 / e) := by ring
        _ ≤ 2 * κ_max * (ε / F) := by gcongr
        _ = 2 * K * ε := by dsimp only [K]; ring
    have hbe : 2 * Real.sqrt 2 * |b| / e ≤ 4 * K * ε := by
      have hs2l : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      calc 2 * Real.sqrt 2 * |b| / e = 2 * Real.sqrt 2 * |b| * (1 / e) := by ring
        _ ≤ 2 * 2 * κ_max * (ε / F) := by gcongr
        _ = 4 * K * ε := by dsimp only [K]; ring
    have hr0 : ‖-starRingEnd ℂ z / (e : ℂ) * u 0‖ ^ 2 = ε ^ 2 * ‖u 0‖ ^ 2 := by
      rw [norm_mul, norm_div, norm_neg, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg hep.le, mul_pow]
    have hr1 : ‖2 * (a₁ : ℂ) / (e : ℂ) * u 1‖ ^ 2 ≤ 4 * K ^ 2 * ε ^ 2 * ‖u 1‖ ^ 2 := by
      simp only [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg hep.le, mul_pow]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha1e 2)
        (sq_nonneg _)).trans_eq (by ring)
    have hr2 : ‖2 * (a₂ : ℂ) / (e : ℂ) * u 2‖ ^ 2 ≤ 4 * K ^ 2 * ε ^ 2 * ‖u 2‖ ^ 2 := by
      simp only [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg hep.le, mul_pow]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha2e 2)
        (sq_nonneg _)).trans_eq (by ring)
    have hr5 : ‖2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) / (e : ℂ) * u 5‖ ^ 2 ≤
        16 * K ^ 2 * ε ^ 2 * ‖u 5‖ ^ 2 := by
      simp only [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_of_nonneg hep.le, mul_pow]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbe 2)
        (sq_nonneg _)).trans_eq (by ring)
    have hg0n : ‖g 0 / (e : ℂ)‖ ^ 2 = ‖g 0‖ ^ 2 / e ^ 2 := by
      rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg hep.le]
    set M : ℝ := 1 + 16 * K ^ 2
    have hM1 : (1 : ℝ) ≤ M := by dsimp only [M]; nlinarith only [sq_nonneg K]
    have hM4 : 4 * K ^ 2 ≤ M := by dsimp only [M]; nlinarith only [sq_nonneg K]
    have hM16 : 16 * K ^ 2 ≤ M := by dsimp only [M]; linarith
    have hb0 : ε ^ 2 * ‖u 0‖ ^ 2 ≤ M * ε ^ 2 * ‖u 0‖ ^ 2 := by
      calc ε ^ 2 * ‖u 0‖ ^ 2 = 1 * ε ^ 2 * ‖u 0‖ ^ 2 := by ring
        _ ≤ M * ε ^ 2 * ‖u 0‖ ^ 2 := by gcongr
    have hb1 : 4 * K ^ 2 * ε ^ 2 * ‖u 1‖ ^ 2 ≤ M * ε ^ 2 * ‖u 1‖ ^ 2 := by gcongr
    have hb2 : 4 * K ^ 2 * ε ^ 2 * ‖u 2‖ ^ 2 ≤ M * ε ^ 2 * ‖u 2‖ ^ 2 := by gcongr
    have hb5 : 16 * K ^ 2 * ε ^ 2 * ‖u 5‖ ^ 2 ≤ M * ε ^ 2 * ‖u 5‖ ^ 2 := by gcongr
    have hb34 : 0 ≤ M * ε ^ 2 * (‖u 3‖ ^ 2 + ‖u 4‖ ^ 2) := by dsimp only [M]; positivity
    unfold normSq6
    linarith only [htri, hrem, hr0, hr1, hr2, hr5, hg0n, hb0, hb1, hb2, hb5, hb34]
  have hgnn : ‖g 0‖ ^ 2 / e ^ 2 + ‖g 1‖ ^ 2 / e ^ 2 + ‖g 2‖ ^ 2 / e ^ 2 = normSq3 g / e ^ 2 := by
    unfold normSq3; ring
  have hg1_nn : 0 ≤ ‖g 1‖ ^ 2 / e ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hu34_le : ε ^ 2 * ‖u 3‖ ^ 2 + 2 * ε ^ 2 * ‖u 4‖ ^ 2 ≤ 2 * ε ^ 2 * normSq6 u := by
    have h1 : ‖u 3‖ ^ 2 + 2 * ‖u 4‖ ^ 2 ≤ 2 * normSq6 u := by
      unfold normSq6
      linarith only [sq_nonneg ‖u 0‖, sq_nonneg ‖u 1‖, sq_nonneg ‖u 2‖, sq_nonneg ‖u 3‖,
        sq_nonneg ‖u 5‖]
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ε)
    linarith only [h2]
  have hmul4 : 16 * (1 + 16 * K ^ 2) * ε ^ 2 * normSq6 u + 2 * ε ^ 2 * normSq6 u ≤
      4 * (16 * (1 + 16 * K ^ 2) + 2) * ε ^ 2 * normSq6 u := by
    have hnn : 0 ≤ (16 * (1 + 16 * K ^ 2) + 2) * ε ^ 2 * normSq6 u := by
      have := normSq6_nonneg u; positivity
    linarith only [hnn]
  linarith only [hu1_b, hu3_b, hu5_b, hgnn, hg1_nn, hu34_le, hmul4]

/-- **Regime B (`e ≥ Λ₀ ‖z‖`)**: exact `sin`-substitution reduction to `[-1, 1]` and diagonal
Legendre-integral control of all 6 components with zero matrix inversion! -/
theorem regimeB_coercive {F κ_min κ_max : ℝ}
    (hF : 0 < F) (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) :
    ∃ Λ₀ ≥ 2, ∃ cB > 0, ∀ (a₁ a₂ b ξ e : ℝ),
      (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      Λ₀ * ‖zParam F ξ‖ ≤ e →
      ∀ u : Fin 6 → ℂ,
        cB / Real.sqrt (‖zParam F ξ‖ ^ 2 + e ^ 2) * normSq6 u ≤
          scatNormalQuad F a₁ a₂ b ξ e 0 u + gaugePenalty F a₁ a₂ b ξ e 0 u := by
  set K : ℝ := κ_max / F
  have hK : 0 < K := div_pos (lt_of_lt_of_le hκmin hκle) hF
  set C_lead : ℝ := 14 * (2 + 8 * K ^ 2)
  set C_Rv : ℝ := 6 * ((6 * K) ^ 2 + 8)
  set C_Dg : ℝ := 16 * (1 + 16 * K ^ 2) + 2
  set C_err : ℝ := 4 * C_lead * C_Rv + 4 * C_Dg
  have hClead : 0 < C_lead := by positivity
  have hCerr : 0 < C_err := by positivity
  set Λ₀ : ℝ := max 2 (Real.sqrt (2 * C_err))
  have hΛ2 : 2 ≤ Λ₀ := le_max_left _ _
  have hΛsq : 2 * C_err ≤ Λ₀ ^ 2 := by
    have h1 := le_max_right 2 (Real.sqrt (2 * C_err))
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (by positivity)] at h2
  set wB : ℝ := Real.exp (-(F / (2 * κ_min)))
  have hwB : 0 < wB := Real.exp_pos _
  set C_comb : ℝ := 2 * C_lead + 4
  have hCcomb : 0 < C_comb := by positivity
  refine ⟨Λ₀, hΛ2, min wB (1 / 2) / (2 * C_comb), by positivity,
    fun a₁ a₂ b ξ e hbend heΛ u => ?_⟩
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκmin hκle
  have hzb : F ≤ ‖zParam F ξ‖ := le_norm_zParam hF ξ
  have hzp : 0 < ‖zParam F ξ‖ := norm_zParam_pos hF ξ
  have he2z : 2 * ‖zParam F ξ‖ ≤ e :=
    (mul_le_mul_of_nonneg_right hΛ2 hzp.le).trans heΛ
  have hep : 0 < e := by linarith
  set z := zParam F ξ
  set ε : ℝ := ‖z‖ / e
  have hεp : 0 < ε := div_pos hzp hep
  have hεΛ : ε ≤ 1 / Λ₀ := by
    rw [div_le_div_iff₀ hep (by linarith)]; linarith
  obtain ⟨ha1, ha2, hb⟩ :=
    bend_coeff_bounds (fun θ => ⟨lt_of_lt_of_le hκmin (hbend θ).1, (hbend θ).2⟩)
  set uhat : ℂ := ((‖z‖ : ℝ) : ℂ) / z
  have huhat_n : ‖uhat‖ = 1 := by
    dsimp only [uhat]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hzp.le,
      div_self hzp.ne']
  set c₂ : ℂ := -(uhat ^ 2) * u 0
  set c₁ : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) * Complex.I * uhat * u 4
  set c₀ : ℂ := u 2 + 2 * (a₂ : ℂ) / z * u 0
  set p : ℝ → ℂ := fun s => c₀ + c₁ * (s : ℂ) + c₂ * ((s ^ 2 : ℝ) : ℂ)
  have hc_lead : ‖u 0‖ ^ 2 + ‖u 2‖ ^ 2 + ‖u 4‖ ^ 2 ≤
      (2 + 8 * K ^ 2) * (‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2) := by
    have h0 : ‖u 0‖ ^ 2 = ‖c₂‖ ^ 2 := by
      dsimp only [c₂]; simp [norm_pow, huhat_n]
    have h4 : ‖u 4‖ ^ 2 = ‖c₁‖ ^ 2 / 2 := by
      dsimp only [c₁]
      simp [Complex.norm_I, huhat_n, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : ‖u 2‖ ^ 2 ≤ 2 * ‖c₀‖ ^ 2 + 8 * K ^ 2 * ‖c₂‖ ^ 2 := by
      have heq : u 2 = c₀ - 2 * (a₂ : ℂ) / z * u 0 := by dsimp only [c₀]; ring
      rw [heq]
      have htri := norm_sq_sub_le_two c₀ (2 * (a₂ : ℂ) / z * u 0)
      have ha2z : ‖2 * (a₂ : ℂ) / z‖ ^ 2 ≤ (2 * K) ^ 2 := by
        simp only [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
        have hle : 2 * |a₂| / ‖z‖ ≤ 2 * K := by
          have : |a₂| / ‖z‖ ≤ K :=
            (div_le_div_of_nonneg_right ha2 hzp.le).trans
              (div_le_div_of_nonneg_left hκmax.le hF hzb)
          rw [mul_div_assoc]; linarith only [this]
        exact pow_le_pow_left₀ (by positivity) hle 2
      have hmul : ‖2 * (a₂ : ℂ) / z * u 0‖ ^ 2 ≤ 4 * K ^ 2 * ‖c₂‖ ^ 2 := by
        rw [norm_mul, mul_pow, h0]
        exact (mul_le_mul_of_nonneg_right ha2z (sq_nonneg _)).trans_eq (by ring)
      linarith only [htri, hmul]
    nlinarith only [h0, h4, h2, sq_nonneg ‖c₀‖, sq_nonneg ‖c₁‖, sq_nonneg ‖c₂‖, sq_nonneg K]
  have hpart1 : ‖u 0‖ ^ 2 + ‖u 2‖ ^ 2 + ‖u 4‖ ^ 2 ≤
      2 * C_lead * (∫ s in (-1 : ℝ)..1,
        ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin (ε * s)) u‖ ^ 2) +
      4 * C_lead * C_Rv * ε ^ 2 * normSq6 u := by
    have hpoly := integral_poly2_Icc_ge c₀ c₁ c₂
    have hsplit : ∫ s in (-1 : ℝ)..1, ‖p s‖ ^ 2 ≤
        2 * (∫ s in (-1 : ℝ)..1,
          ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin (ε * s)) u‖ ^ 2) +
        4 * C_Rv * ε ^ 2 * normSq6 u := by
      have hpt : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
          ‖p s‖ ^ 2 ≤
            2 * ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin (ε * s)) u‖ ^ 2 +
            2 * (C_Rv * ε ^ 2 * normSq6 u) := by
        intro s hs
        have h1 : p s = rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin (ε * s)) u -
            (rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin (ε * s)) u - p s) := by ring
        rw [h1]
        have h2 := norm_sq_sub_le_two
          (rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin (ε * s)) u)
          (rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin (ε * s)) u - p s)
        have hrem := regimeB_poly_rem hF hκmax ha1 ha2 hb he2z hs u
        linarith only [h2, hrem]
      have hrc : Continuous (fun θ : ℝ => rayEval F a₁ a₂ b ξ e 0 θ u) := by
        simp_rw [rayEval_rotated_eq_trig]; fun_prop
      have hint_ray : IntervalIntegrable (fun s : ℝ =>
          2 * ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin (ε * s)) u‖ ^ 2)
          volume (-1) 1 :=
        (continuous_const.mul ((hrc.comp (continuous_const.sub
          (Real.continuous_arcsin.comp (continuous_const.mul continuous_id)))).norm.pow
            2)).intervalIntegrable _ _
      have hm := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
        ((by dsimp only [p]; fun_prop : Continuous _).intervalIntegrable _ _)
        (hint_ray.add intervalIntegrable_const) hpt
      rw [intervalIntegral.integral_add hint_ray intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hm
      norm_num at hm
      linarith only [hm]
    dsimp only [C_lead]
    nlinarith only [hc_lead, hpoly, hsplit, sq_nonneg K]
  have hpart2 := regimeB_div_bound hF hκmax ha1 ha2 hb he2z u
  have habsorb : C_err * ε ^ 2 ≤ 1 / 2 := by
    have h1 : ε ^ 2 ≤ 1 / Λ₀ ^ 2 := by
      have h := pow_le_pow_left₀ hεp.le hεΛ 2; rwa [one_div_pow] at h
    calc C_err * ε ^ 2 ≤ C_err * (1 / Λ₀ ^ 2) := mul_le_mul_of_nonneg_left h1 hCerr.le
      _ ≤ C_err * (1 / (2 * C_err)) := by gcongr
      _ = 1 / 2 := by field_simp [hCerr.ne']
  set g := divScatCurved F a₁ a₂ b ξ e 0 u
  have hsum : normSq6 u / 2 ≤
      2 * C_lead * (∫ s in (-1 : ℝ)..1,
        ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin (ε * s)) u‖ ^ 2) +
      4 * (normSq3 g / e ^ 2) := by
    have hadd : normSq6 u ≤
        2 * C_lead * (∫ s in (-1 : ℝ)..1,
          ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin (ε * s)) u‖ ^ 2) +
        4 * (normSq3 g / e ^ 2) + C_err * ε ^ 2 * normSq6 u := by
      dsimp only at hpart2
      have hce : 4 * C_lead * C_Rv * ε ^ 2 * normSq6 u +
          4 * (16 * (1 + 16 * K ^ 2) + 2) * ε ^ 2 * normSq6 u = C_err * ε ^ 2 * normSq6 u := by
        dsimp only [C_err, C_Dg]; ring
      have h6 : normSq6 u =
          (‖u 0‖ ^ 2 + ‖u 2‖ ^ 2 + ‖u 4‖ ^ 2) + (‖u 1‖ ^ 2 + ‖u 3‖ ^ 2 + ‖u 5‖ ^ 2) := by
        unfold normSq6; ring
      linarith only [h6, hpart1, hpart2, hce]
    nlinarith only [hadd, habsorb, normSq6_nonneg u]
  set R : ℝ := Real.sqrt (‖z‖ ^ 2 + e ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.2 (by positivity)
  have he_le_R : e ≤ R := by
    rw [Real.le_sqrt hep.le (by positivity)]; nlinarith only [sq_nonneg ‖z‖]
  have hsub_int := scatNormalQuad_ge_sin_sub hF hκmin (fun θ => (hbend θ).1) he2z u
  have hgauge_B : (1 / 2) / R * (normSq3 g / e ^ 2) ≤ gaugePenalty F a₁ a₂ b ξ e 0 u := by
    unfold gaugePenalty
    have hR0 : Real.sqrt (‖z‖ ^ 2 + e ^ 2 + 0 ^ 2) = R := by simp [R]
    rw [hR0]
    have h1 : (1 / 2) / R * (normSq3 g / e ^ 2) = normSq3 g / (2 * R * e ^ 2) := by
      field_simp [hR_pos.ne', hep.ne']
    have h2 : 1 / R ^ 3 * normSq3 g = normSq3 g / R ^ 3 := by ring
    rw [h1, h2]
    refine div_le_div_of_nonneg_left (normSq3_nonneg g) (pow_pos hR_pos 3) ?_
    have hR2 : R ^ 2 ≤ 2 * e ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; nlinarith only [he2z, hzp]
    have h3 := mul_le_mul_of_nonneg_left hR2 hR_pos.le
    linarith only [h3]
  have h1R_e : 1 / R ≤ 1 / e := one_div_le_one_div_of_le hep he_le_R
  have hInt_nn : 0 ≤ ∫ s in (-1 : ℝ)..1,
      ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin (ε * s)) u‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
  have hquad_B : wB / R * (∫ s in (-1 : ℝ)..1,
      ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin (ε * s)) u‖ ^ 2) ≤
      scatNormalQuad F a₁ a₂ b ξ e 0 u := by
    have h1 : wB / R ≤ wB / e := by gcongr
    exact (mul_le_mul_of_nonneg_right h1 hInt_nn).trans hsub_int
  have hsum2 : normSq6 u / (2 * C_comb) ≤
      (∫ s in (-1 : ℝ)..1,
        ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin (ε * s)) u‖ ^ 2) +
      normSq3 g / e ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hGnn : 0 ≤ normSq3 g / e ^ 2 := div_nonneg (normSq3_nonneg g) (sq_nonneg e)
    dsimp only [C_comb]
    nlinarith only [hsum, hInt_nn, hGnn, hClead]
  calc min wB (1 / 2) / (2 * C_comb) / R * normSq6 u
      = min wB (1 / 2) / R * (normSq6 u / (2 * C_comb)) := by ring
    _ ≤ min wB (1 / 2) / R * ((∫ s in (-1 : ℝ)..1,
          ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin (ε * s)) u‖ ^ 2) +
          normSq3 g / e ^ 2) := mul_le_mul_of_nonneg_left hsum2 (by positivity)
    _ = min wB (1 / 2) / R * (∫ s in (-1 : ℝ)..1,
          ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin (ε * s)) u‖ ^ 2) +
        min wB (1 / 2) / R * (normSq3 g / e ^ 2) := by ring
    _ ≤ wB / R * _ + (1 / 2) / R * (normSq3 g / e ^ 2) := by
        have hGnn : 0 ≤ normSq3 g / e ^ 2 := div_nonneg (normSq3_nonneg g) (sq_nonneg e)
        gcongr
        · exact min_le_left _ _
        · exact min_le_right _ _
    _ ≤ scatNormalQuad F a₁ a₂ b ξ e 0 u + gaugePenalty F a₁ a₂ b ξ e 0 u :=
        add_le_add hquad_B hgauge_B

/-! ## Section 6: Master Theorem — Uniform Order `-1` Ellipticity on All of `ℝ³` -/

/-- **Main Theorem (`BR-T3-SCAT-1`)**: For any exponential scattering weight `F > 0` and any
uniform convexity bounds `0 < κ_min ≤ κ_max`, there exists `c > 0` (depending **only** on
`F, κ_min, κ_max`) such that for **every** positive-definite anisotropic parabolic bend
`(a₁, a₂, b)`, **every** scattering covector `(ξ, e₁, e₂) ∈ ℝ³`, and **every** complex
symmetric 2-tensor `u ∈ ℂ⁶`,
`scatNormalQuad + gaugePenalty ≥ c / √(F² + ξ² + e₁² + e₂²) * ‖u‖²`. -/
theorem scattering_tensor_symbol_order_minus_one_coercive
    {F κ_min κ_max : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) :
    ∃ c > 0, ∀ (a₁ a₂ b ξ e₁ e₂ : ℝ),
      (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      ∀ u : Fin 6 → ℂ,
        c / Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2) * normSq6 u ≤
          scatNormalQuad F a₁ a₂ b ξ e₁ e₂ u + gaugePenalty F a₁ a₂ b ξ e₁ e₂ u := by
  obtain ⟨Λ₀, hΛ2, cB, hcB, hB⟩ := regimeB_coercive hF hκmin hκle
  obtain ⟨cA, hcA, hA⟩ := regimeA_coercive hF hκmin hκle (by linarith only [hΛ2])
  refine ⟨min cA cB, lt_min hcA hcB, fun a₁ a₂ b ξ e₁ e₂ hbend u => ?_⟩
  set e : ℝ := Real.sqrt (e₁ ^ 2 + e₂ ^ 2)
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  have he_sq : e ^ 2 = e₁ ^ 2 + e₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hrot_exists : ∃ φ : ℝ, e₁ = e * Real.cos φ ∧ e₂ = e * Real.sin φ := by
    by_cases he : e = 0
    · refine ⟨0, ?_, ?_⟩
      · have h0 : e₁ ^ 2 + e₂ ^ 2 = 0 := by rw [← he_sq, he]; ring
        have h1 : e₁ = 0 := by nlinarith only [h0, sq_nonneg e₁, sq_nonneg e₂]
        simp [h1, he]
      · have h0 : e₁ ^ 2 + e₂ ^ 2 = 0 := by rw [← he_sq, he]; ring
        have h2 : e₂ = 0 := by nlinarith only [h0, sq_nonneg e₁, sq_nonneg e₂]
        simp [h2, he]
    · set w : ℂ := ⟨e₁ / e, e₂ / e⟩
      have hwn : ‖w‖ = 1 := by
        rw [Complex.norm_eq_sqrt_sq_add_sq]
        have : (e₁ / e) ^ 2 + (e₂ / e) ^ 2 = 1 := by
          rw [div_pow, div_pow, ← add_div, ← he_sq, div_self (pow_ne_zero 2 he)]
        simp [w, this]
      refine ⟨Complex.arg w, ?_, ?_⟩
      · have hc := Complex.cos_arg (show w ≠ 0 by intro h; simp [h] at hwn)
        rw [hwn, div_one] at hc
        change e₁ = e * Real.cos (Complex.arg w)
        rw [hc]; simp [w, mul_div_cancel₀ _ he]
      · have hs := Complex.sin_arg w
        rw [hwn, div_one] at hs
        change e₂ = e * Real.sin (Complex.arg w)
        rw [hs]; simp [w, mul_div_cancel₀ _ he]
  obtain ⟨φ, he1, he2⟩ := hrot_exists
  set a₁' := rotA1 φ a₁ a₂ b
  set a₂' := rotA2 φ a₁ a₂ b
  set b' := rotB φ a₁ a₂ b
  set u' := rotU φ u
  have hbend' : ∀ θ : ℝ, κ_min ≤ bendForm a₁' a₂' b' (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁' a₂' b' (Real.cos θ) (Real.sin θ) ≤ κ_max := fun θ => by
    rw [bendForm_rot]; exact hbend (θ + φ)
  have hR_eq : Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2) =
      Real.sqrt (‖zParam F ξ‖ ^ 2 + e ^ 2) := by
    rw [norm_sq_zParam, he_sq]; ring_nf
  have hQ_eq : scatNormalQuad F a₁' a₂' b' ξ e 0 u' =
      scatNormalQuad F a₁ a₂ b ξ e₁ e₂ u := by
    rw [he1, he2]; exact scatNormalQuad_rot F a₁ a₂ b ξ e φ u
  have hG_eq : gaugePenalty F a₁' a₂' b' ξ e 0 u' =
      gaugePenalty F a₁ a₂ b ξ e₁ e₂ u := by
    unfold gaugePenalty
    have hnorm3 : normSq3 (divScatCurved F a₁' a₂' b' ξ e 0 u') =
        normSq3 (divScatCurved F a₁ a₂ b ξ e₁ e₂ u) := by
      rw [he1, he2]; exact normSq3_divScatCurved_rot F a₁ a₂ b ξ e φ u
    rw [hnorm3, he_sq]; ring_nf
  rw [hR_eq, ← normSq6_rotU φ u, ← hQ_eq, ← hG_eq]
  by_cases hreg : e ≤ Λ₀ * ‖zParam F ξ‖
  · exact (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (min_le_left cA cB) (Real.sqrt_nonneg _))
      (normSq6_nonneg u')).trans (hA a₁' a₂' b' ξ e hbend' he0 hreg u')
  · exact (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (min_le_right cA cB) (Real.sqrt_nonneg _))
      (normSq6_nonneg u')).trans (hB a₁' a₂' b' ξ e hbend' (le_of_not_ge hreg) u')

/-! ## Section 7: Companion `3 × 3` Normal-Gauge Anisotropic Coercivity (SUV 2021 Bridge) -/

/-- Purely tangential symmetric 2-tensor in boundary-normal gauge (`u₀₀ = u₀₁ = u₀₂ = 0`). -/
def normalGaugeVec (u₁₁ u₂₂ u₅ : ℂ) : Fin 6 → ℂ :=
  fun i => match i with
    | 1 => u₁₁
    | 2 => u₂₂
    | 5 => u₅
    | _ => 0

private lemma rayEval_normalGauge (F a₁ a₂ b ξ e θ : ℝ) (u₁₁ u₂₂ u₅ : ℂ) :
    rayEval F a₁ a₂ b ξ e 0 θ (normalGaugeVec u₁₁ u₂₂ u₅) =
      u₁₁ * ((Real.cos θ ^ 2 : ℝ) : ℂ) +
      ((Real.sqrt 2 : ℝ) : ℂ) * u₅ * ((Real.cos θ * Real.sin θ : ℝ) : ℂ) +
      u₂₂ * ((Real.sin θ ^ 2 : ℝ) : ℂ) := by
  unfold rayEval rayVec normalGaugeVec
  dsimp only; push_cast; ring

/-- Helper: even/odd parity decomposition on `[-1, 1]` for the `3 × 3` normal-gauge symbol. -/
private lemma normalGauge_even_odd_bound {F a₁ a₂ b ξ e : ℝ}
    (hF : 0 < F) (heΛ : 2 * ‖zParam F ξ‖ ≤ e) (u₁₁ u₂₂ u₅ : ℂ) :
    let ε := ‖zParam F ξ‖ / e
    (1 / 14 : ℝ) * (ε ^ 4 * ‖u₁₁‖ ^ 2 + ‖u₂₂‖ ^ 2 + ε ^ 2 * ‖u₅‖ ^ 2) ≤
      ∫ s in (-1 : ℝ)..1,
        ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin (ε * s))
          (normalGaugeVec u₁₁ u₂₂ u₅)‖ ^ 2 := by
  intro ε
  have hzp : 0 < ‖zParam F ξ‖ := norm_zParam_pos hF ξ
  have hep : 0 < e := by linarith
  have hεp : 0 < ε := div_pos hzp hep
  have hεhalf : ε ≤ 1 / 2 := (div_le_iff₀ hep).2 (by linarith)
  set u := normalGaugeVec u₁₁ u₂₂ u₅
  set ev : ℝ → ℂ := fun s => u₂₂ + (((ε ^ 2 : ℝ) : ℂ) * (u₁₁ - u₂₂)) * ((s ^ 2 : ℝ) : ℂ)
  set od : ℝ → ℂ := fun s =>
    ((Real.sqrt 2 : ℝ) : ℂ) * (ε : ℂ) * u₅ * ((s * Real.sqrt (1 - (ε * s) ^ 2) : ℝ) : ℂ)
  have hsplit : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin (ε * s)) u = ev s + od s := by
    intro s hs
    have hs1 : -1 ≤ ε * s ∧ ε * s ≤ 1 := by
      have : |ε * s| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos hεp]
        exact (mul_le_mul_of_nonneg_left (abs_le.2 hs) hεp.le).trans (by linarith)
      exact abs_le.1 (this.trans (by norm_num))
    dsimp only [u]
    rw [rayEval_normalGauge, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
      Real.sin_arcsin hs1.1 hs1.2, Real.cos_arcsin,
      Real.sq_sqrt (by nlinarith only [hs1.1, hs1.2])]
    dsimp only [ev, od]; push_cast; ring
  have hsymm : ∀ s : ℝ,
      (‖ev s + od s‖ ^ 2 + ‖ev (-s) + od (-s)‖ ^ 2) / 2 = ‖ev s‖ ^ 2 + ‖od s‖ ^ 2 := by
    intro s
    have hev : ev (-s) = ev s := by dsimp only [ev]; simp
    have hod : od (-s) = -od s := by dsimp only [od]; simp
    rw [hev, hod, ← sub_eq_add_neg]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im]
    ring
  have hcont_ev : Continuous (fun s : ℝ => ‖ev s‖ ^ 2) := by dsimp only [ev]; fun_prop
  have hcont_od : Continuous (fun s : ℝ => ‖od s‖ ^ 2) := by dsimp only [od]; fun_prop
  let hfn : ℝ → ℝ := fun s =>
    ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin (ε * s)) u‖ ^ 2
  have hcont_ray : Continuous hfn := by
    have hrc : Continuous (fun θ : ℝ => rayEval F a₁ a₂ b ξ e 0 θ u) := by
      dsimp only [u]; simp_rw [rayEval_normalGauge]; fun_prop
    exact (hrc.comp (continuous_const.sub
      (Real.continuous_arcsin.comp (continuous_const.mul continuous_id)))).norm.pow 2
  have hI_eq : ∫ s in (-1 : ℝ)..1, hfn s =
      (∫ s in (-1 : ℝ)..1, ‖ev s‖ ^ 2) + ∫ s in (-1 : ℝ)..1, ‖od s‖ ^ 2 := by
    have hneg : ∫ s in (-1 : ℝ)..1, hfn (-s) = ∫ s in (-1 : ℝ)..1, hfn s := by
      simp [intervalIntegral.integral_comp_neg]
    have havg : ∫ s in (-1 : ℝ)..1, hfn s =
        ∫ s in (-1 : ℝ)..1, (hfn s + hfn (-s)) / 2 := by
      have hi1 : IntervalIntegrable hfn volume (-1) 1 := hcont_ray.intervalIntegrable (-1) 1
      have hi2 : IntervalIntegrable (fun s => hfn (-s)) volume (-1) 1 :=
        (hcont_ray.comp continuous_neg).intervalIntegrable (-1) 1
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add hi1 hi2, hneg]
      ring
    rw [havg, ← intervalIntegral.integral_add (hcont_ev.intervalIntegrable (-1) 1)
      (hcont_od.intervalIntegrable (-1) 1)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
    have hms : -s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    dsimp only [hfn]
    rw [hsplit s hs, hsplit (-s) hms, hsymm s]
  change (1 / 14 : ℝ) * (ε ^ 4 * ‖u₁₁‖ ^ 2 + ‖u₂₂‖ ^ 2 + ε ^ 2 * ‖u₅‖ ^ 2) ≤
    ∫ s in (-1 : ℝ)..1, hfn s
  rw [hI_eq]
  have hev_low : (1 / 14 : ℝ) * (ε ^ 4 * ‖u₁₁‖ ^ 2 + ‖u₂₂‖ ^ 2) ≤
      ∫ s in (-1 : ℝ)..1, ‖ev s‖ ^ 2 := by
    have hp := integral_poly2_Icc_ge u₂₂ 0 (((ε ^ 2 : ℝ) : ℂ) * (u₁₁ - u₂₂))
    have hev_eq : ∀ s : ℝ, u₂₂ + 0 * (s : ℂ) +
        (((ε ^ 2 : ℝ) : ℂ) * (u₁₁ - u₂₂)) * ((s ^ 2 : ℝ) : ℂ) = ev s := fun s => by
      dsimp only [ev]; ring
    simp_rw [hev_eq] at hp
    have hu11 : ε ^ 4 * ‖u₁₁‖ ^ 2 ≤
        2 * ‖((ε ^ 2 : ℝ) : ℂ) * (u₁₁ - u₂₂)‖ ^ 2 + (1 / 8) * ‖u₂₂‖ ^ 2 := by
      have h1 : ((ε ^ 2 : ℝ) : ℂ) * u₁₁ =
          ((ε ^ 2 : ℝ) : ℂ) * (u₁₁ - u₂₂) + ((ε ^ 2 : ℝ) : ℂ) * u₂₂ := by ring
      have h2 := norm_sq_add_le_two (((ε ^ 2 : ℝ) : ℂ) * (u₁₁ - u₂₂))
        (((ε ^ 2 : ℝ) : ℂ) * u₂₂)
      rw [← h1] at h2
      have hn1 : ‖((ε ^ 2 : ℝ) : ℂ) * u₁₁‖ ^ 2 = ε ^ 4 * ‖u₁₁‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ε), mul_pow]; ring
      have hn2 : ‖((ε ^ 2 : ℝ) : ℂ) * u₂₂‖ ^ 2 = ε ^ 4 * ‖u₂₂‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ε), mul_pow]; ring
      rw [hn1, hn2] at h2
      have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith only [hεhalf, hεp]
      have hε4 : ε ^ 4 ≤ 1 / 16 := by nlinarith only [hε2, sq_nonneg ε]
      nlinarith only [h2, hε4, sq_nonneg ‖u₂₂‖]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero] at hp
    nlinarith only [hp, hu11, sq_nonneg ‖u₂₂‖, sq_nonneg ‖((ε ^ 2 : ℝ) : ℂ) * (u₁₁ - u₂₂)‖]
  have hod_low : ε ^ 2 * ‖u₅‖ ^ 2 ≤ ∫ s in (-1 : ℝ)..1, ‖od s‖ ^ 2 := by
    have hpt : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
        (3 / 2 : ℝ) * ε ^ 2 * ‖u₅‖ ^ 2 * s ^ 2 ≤ ‖od s‖ ^ 2 := by
      intro s hs
      have h1 : (3 / 4 : ℝ) ≤ 1 - (ε * s) ^ 2 := by
        have hs2 : s ^ 2 ≤ 1 := by nlinarith only [hs.1, hs.2]
        have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith only [hεhalf, hεp]
        rw [mul_pow]; nlinarith only [hs2, hε2, sq_nonneg s, sq_nonneg ε]
      have hsq : Real.sqrt (1 - ε ^ 2 * s ^ 2) ^ 2 = 1 - ε ^ 2 * s ^ 2 := by
        have h1' : 0 ≤ 1 - ε ^ 2 * s ^ 2 := by rw [← mul_pow]; linarith only [h1]
        exact Real.sq_sqrt h1'
      have hod_sq : ‖od s‖ ^ 2 = 2 * ε ^ 2 * ‖u₅‖ ^ 2 * s ^ 2 * (1 - (ε * s) ^ 2) := by
        dsimp only [od]
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
          Real.norm_of_nonneg hεp.le, Real.norm_eq_abs, mul_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs]
        rw [hsq]; ring
      rw [hod_sq]
      calc (3 / 2 : ℝ) * ε ^ 2 * ‖u₅‖ ^ 2 * s ^ 2
          = (2 * ε ^ 2 * ‖u₅‖ ^ 2 * s ^ 2) * (3 / 4) := by ring
        _ ≤ (2 * ε ^ 2 * ‖u₅‖ ^ 2 * s ^ 2) * (1 - (ε * s) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    have hm := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) (-1) 1)
      (hcont_od.intervalIntegrable (μ := volume) (-1) 1) hpt
    rw [intervalIntegral.integral_const_mul, integral_pow] at hm
    norm_num at hm; linarith only [hm]
  have h5_nn : 0 ≤ ε ^ 2 * ‖u₅‖ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith only [hev_low, hod_low, h5_nn]

/-- **Companion Theorem (`3 × 3` Normal-Gauge Anisotropic Symbol Coercivity)**:
For purely tangential tensors `u = (0, u₁₁, u₂₂, 0, 0, u₅)` (normal gauge `u₀α = 0`, no
solenoidal penalty), the scattering normal symbol is pointwise positive definite with explicit
anisotropic weights `(|z|⁴ / (|z|² + e²)², 1, |z|² / (|z|² + e²))` times `1 / √(|z|² + e²)`
(Orders `(-5, -1, -3)`). Because the `u₁₁` (`η ⊗ η`) component degenerates by 4 orders to `-5`
when `e ≫ |z|` (matching the non-ellipticity of the normal gauge noted in Stefanov–Uhlmann–Vasy
2021), downstream variable-coefficient operator rungs (`SCAT-2..4`) use the isotropic Order `-1`
solenoidal theorem `scattering_tensor_symbol_order_minus_one_coercive`. -/
theorem normalGauge_tangential_symbol_anisotropic_coercive
    {F κ_min κ_max : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (_hκle : κ_min ≤ κ_max) :
    ∃ c > 0, ∀ (a₁ a₂ b ξ e : ℝ),
      (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      0 ≤ e →
      ∀ (u₁₁ u₂₂ u₅ : ℂ),
        let z2 := ‖zParam F ξ‖ ^ 2
        let R2 := z2 + e ^ 2
        c / Real.sqrt R2 *
          ((z2 / R2) ^ 2 * ‖u₁₁‖ ^ 2 + ‖u₂₂‖ ^ 2 + (z2 / R2) * ‖u₅‖ ^ 2) ≤
          scatNormalQuad F a₁ a₂ b ξ e 0 (normalGaugeVec u₁₁ u₂₂ u₅) := by
  set wA : ℝ := Real.exp (-(F * 4) / (2 * κ_min)) * (Real.pi / 2)
  set wB : ℝ := Real.exp (-(F / (2 * κ_min))) / 14
  refine ⟨min wA wB, lt_min (mul_pos (Real.exp_pos _) (half_pos Real.pi_pos)) (by positivity),
    fun a₁ a₂ b ξ e hbend he0 u₁₁ u₂₂ u₅ => ?_⟩
  set z := zParam F ξ
  set z2 := ‖z‖ ^ 2
  set R2 := z2 + e ^ 2
  set R := Real.sqrt R2
  have hzp : 0 < ‖z‖ := norm_zParam_pos hF ξ
  have hz2p : 0 < z2 := sq_pos_of_pos hzp
  have hR2p : 0 < R2 := by positivity
  have hRp : 0 < R := Real.sqrt_pos.2 hR2p
  set u := normalGaugeVec u₁₁ u₂₂ u₅
  by_cases hreg : e ≤ 2 * ‖z‖
  · have hExp : ∀ θ : ℝ, Real.exp (-(F * 4) / (2 * κ_min)) ≤
        Real.exp (-(F * (e * Real.cos θ + 0 * Real.sin θ) ^ 2) /
          (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * z2)) := by
      intro θ
      apply Real.exp_le_exp.2
      rw [neg_div, neg_div, neg_le_neg_iff]
      have hκθ := (hbend θ).1
      have hnum : (e * Real.cos θ + 0 * Real.sin θ) ^ 2 ≤ 4 * z2 := by
        rw [zero_mul, add_zero]
        have h1 : |e * Real.cos θ| ≤ 2 * ‖z‖ := by
          rw [abs_mul, abs_of_nonneg he0]
          exact (mul_le_of_le_one_right he0 (Real.abs_cos_le_one θ)).trans hreg
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs] at h2
        have h3 : (2 * ‖z‖) ^ 2 = 4 * z2 := by dsimp only [z2]; ring
        linarith only [h2, h3]
      calc F * (e * Real.cos θ + 0 * Real.sin θ) ^ 2 /
            (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * z2)
          ≤ F * (4 * z2) / (2 * κ_min * z2) := by gcongr
        _ = F * 4 / (2 * κ_min) := by field_simp [hz2p.ne']
    have hrc : Continuous (fun θ : ℝ => rayEval F a₁ a₂ b ξ e 0 θ u) := by
      dsimp only [u]; simp_rw [rayEval_normalGauge]; fun_prop
    have hint_rhs : IntervalIntegrable (fun θ : ℝ =>
        (1 / ‖z‖) * Real.exp (-(F * (e * Real.cos θ + 0 * Real.sin θ) ^ 2) /
          (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * z2)) *
          ‖rayEval F a₁ a₂ b ξ e 0 θ u‖ ^ 2) volume 0 (2 * Real.pi) := by
      refine Continuous.intervalIntegrable ?_ _ _
      have hbc : Continuous (fun θ : ℝ => bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) := by
        unfold bendForm; fun_prop
      have hbne : ∀ θ, 2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * z2 ≠ 0 := fun θ =>
        (mul_pos (mul_pos two_pos (lt_of_lt_of_le hκmin (hbend θ).1)) hz2p).ne'
      exact Continuous.mul (Continuous.mul continuous_const
        (Real.continuous_exp.comp ((continuous_const.mul ((continuous_const.mul Real.continuous_cos
          |>.add (continuous_const.mul Real.continuous_sin)).pow 2)).neg.div
          ((continuous_const.mul hbc).mul continuous_const) hbne)))
        (hrc.norm.pow 2)
    have hmono : (1 / ‖z‖) * Real.exp (-(F * 4) / (2 * κ_min)) *
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖rayEval F a₁ a₂ b ξ e 0 θ u‖ ^ 2) ≤
        scatNormalQuad F a₁ a₂ b ξ e 0 u := by
      unfold scatNormalQuad
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by positivity)
        ((continuous_const.mul (hrc.norm.pow 2)).intervalIntegrable _ _) hint_rhs fun θ _ => ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hExp θ) (by positivity)) (sq_nonneg _)
    have htrig : Real.pi / 2 * (‖u₁₁‖ ^ 2 + ‖u₅‖ ^ 2 + ‖u₂₂‖ ^ 2) ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖rayEval F a₁ a₂ b ξ e 0 θ u‖ ^ 2 := by
      dsimp only [u]; simp_rw [rayEval_normalGauge]; exact integral_quad_trig_ge u₁₁ u₅ u₂₂
    have hzR : ‖z‖ ≤ R := by rw [Real.le_sqrt hzp.le hR2p.le]; dsimp only [R2, z2]; nlinarith
    have h1R : 1 / R ≤ 1 / ‖z‖ := one_div_le_one_div_of_le hzp hzR
    have hrat : z2 / R2 ≤ 1 :=
      (div_le_one hR2p).2 (by dsimp only [R2]; nlinarith only [sq_nonneg e])
    have hrat2 : (z2 / R2) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ z2 / R2 := div_nonneg hz2p.le hR2p.le
      nlinarith only [hrat, h0]
    have hwt : (z2 / R2) ^ 2 * ‖u₁₁‖ ^ 2 + ‖u₂₂‖ ^ 2 + (z2 / R2) * ‖u₅‖ ^ 2 ≤
        ‖u₁₁‖ ^ 2 + ‖u₅‖ ^ 2 + ‖u₂₂‖ ^ 2 := by
      nlinarith only [hrat, hrat2, sq_nonneg ‖u₁₁‖, sq_nonneg ‖u₅‖]
    calc min wA wB / R * ((z2 / R2) ^ 2 * ‖u₁₁‖ ^ 2 + ‖u₂₂‖ ^ 2 + (z2 / R2) * ‖u₅‖ ^ 2)
        ≤ wA / R * (‖u₁₁‖ ^ 2 + ‖u₅‖ ^ 2 + ‖u₂₂‖ ^ 2) := by
          gcongr; exact min_le_left _ _
      _ = (1 / R) * Real.exp (-(F * 4) / (2 * κ_min)) *
            (Real.pi / 2 * (‖u₁₁‖ ^ 2 + ‖u₅‖ ^ 2 + ‖u₂₂‖ ^ 2)) := by dsimp only [wA]; ring
      _ ≤ (1 / ‖z‖) * Real.exp (-(F * 4) / (2 * κ_min)) *
            (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖rayEval F a₁ a₂ b ξ e 0 θ u‖ ^ 2) := by gcongr
      _ ≤ scatNormalQuad F a₁ a₂ b ξ e 0 u := hmono
  · have heΛ : 2 * ‖z‖ ≤ e := le_of_not_ge hreg
    have hep : 0 < e := by linarith
    set ε : ℝ := ‖z‖ / e
    have hsub_int := scatNormalQuad_ge_sin_sub hF hκmin (fun θ => (hbend θ).1) heΛ u
    have heven_odd := normalGauge_even_odd_bound (a₁ := a₁) (a₂ := a₂) (b := b) hF heΛ u₁₁ u₂₂ u₅
    have he_le_R : e ≤ R := by
      rw [Real.le_sqrt hep.le hR2p.le]; dsimp only [R2]; nlinarith only [hz2p]
    have hrat_le : z2 / R2 ≤ ε ^ 2 := by
      dsimp only [ε, z2, R2]; rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hep) (by nlinarith only [hz2p])
    have hrat2_le : (z2 / R2) ^ 2 ≤ ε ^ 4 := by
      have h := pow_le_pow_left₀ (div_nonneg hz2p.le hR2p.le) hrat_le 2
      rwa [← pow_mul] at h
    have hwt : (z2 / R2) ^ 2 * ‖u₁₁‖ ^ 2 + ‖u₂₂‖ ^ 2 + (z2 / R2) * ‖u₅‖ ^ 2 ≤
        ε ^ 4 * ‖u₁₁‖ ^ 2 + ‖u₂₂‖ ^ 2 + ε ^ 2 * ‖u₅‖ ^ 2 := by gcongr
    calc min wA wB / R * ((z2 / R2) ^ 2 * ‖u₁₁‖ ^ 2 + ‖u₂₂‖ ^ 2 + (z2 / R2) * ‖u₅‖ ^ 2)
        ≤ wB / R * (ε ^ 4 * ‖u₁₁‖ ^ 2 + ‖u₂₂‖ ^ 2 + ε ^ 2 * ‖u₅‖ ^ 2) := by
          gcongr; exact min_le_right _ _
      _ = (Real.exp (-(F / (2 * κ_min))) / R) *
            ((1 / 14 : ℝ) * (ε ^ 4 * ‖u₁₁‖ ^ 2 + ‖u₂₂‖ ^ 2 + ε ^ 2 * ‖u₅‖ ^ 2)) := by
          dsimp only [wB]; ring
      _ ≤ (Real.exp (-(F / (2 * κ_min))) / e) *
            (∫ s in (-1 : ℝ)..1,
              ‖rayEval F a₁ a₂ b ξ e 0 (Real.pi / 2 - Real.arcsin (ε * s)) u‖ ^ 2) := by
          have h1 : Real.exp (-(F / (2 * κ_min))) / R ≤ Real.exp (-(F / (2 * κ_min))) / e := by
            gcongr
          exact mul_le_mul h1 heven_odd (by positivity) (by positivity)
      _ ≤ scatNormalQuad F a₁ a₂ b ξ e 0 u := hsub_int

/-! ## Section 10: Exact Frozen-Model `c_χ(κ) · π / κ` Weight Comparison -/

/-- Exact frozen `x = 0` `λ̂`-cutoff weight
`w_χ(κ) = (π / κ) ∫_{-S}^{S} χ(λ)² exp(F λ² / (2 κ)) dλ`
arising from the frozen curved parabolic normal operator `N = I_F^* χ² I_F`. -/
noncomputable def scatChiWeight (F S : ℝ) (χ : ℝ → ℝ) (κ : ℝ) : ℝ :=
  (Real.pi / κ) * ∫ lam in (-S)..S, χ lam ^ 2 * Real.exp (F * lam ^ 2 / (2 * κ))

/-- Weighted principal symbol quadratic form retaining an arbitrary `θ`-dependent bend weight
`w(κ(θ))` (in particular `w = scatChiWeight F S χ`). -/
noncomputable def scatNormalQuadWeighted (F a₁ a₂ b ξ e₁ e₂ : ℝ) (w : ℝ → ℝ)
    (u : Fin 6 → ℂ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    w (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) *
      ((1 / ‖zParam F ξ‖) *
        Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
          (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2)) *
        ‖rayEval F a₁ a₂ b ξ e₁ e₂ θ u‖ ^ 2)

/-- Uniform two-sided bounds on the frozen `λ̂`-cutoff weight `scatChiWeight F S χ κ` for
`0 < κ_min ≤ κ ≤ κ_max`:
`(π / κ_max) ∫_{-S}^S χ² ≤ w_χ(κ) ≤ (π / κ_min) exp(F S² / (2 κ_min)) ∫_{-S}^S χ²`. -/
theorem scatChiWeight_bounds {F κ_min κ_max S κ : ℝ}
    (hF : 0 < F) (hκmin : 0 < κ_min) (hS : 0 < S) (hκlo : κ_min ≤ κ) (hκhi : κ ≤ κ_max)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) :
    (Real.pi / κ_max) * (∫ lam in (-S)..S, χ lam ^ 2) ≤ scatChiWeight F S χ κ ∧
      scatChiWeight F S χ κ ≤
        (Real.pi / κ_min) * Real.exp (F * S ^ 2 / (2 * κ_min)) *
          (∫ lam in (-S)..S, χ lam ^ 2) := by
  have hκp : 0 < κ := lt_of_lt_of_le hκmin hκlo
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκp hκhi
  have hSle : -S ≤ S := by linarith
  have hi_base : IntervalIntegrable (fun lam : ℝ => χ lam ^ 2) volume (-S) S :=
    (hχ_cont.pow 2).intervalIntegrable _ _
  have hi_wt : IntervalIntegrable
      (fun lam : ℝ => χ lam ^ 2 * Real.exp (F * lam ^ 2 / (2 * κ))) volume (-S) S :=
    ((hχ_cont.pow 2).mul (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_id.pow 2)).div_const _))).intervalIntegrable _ _
  have hchi_nn : 0 ≤ ∫ lam in (-S)..S, χ lam ^ 2 :=
    intervalIntegral.integral_nonneg hSle fun _ _ => sq_nonneg _
  have hint_lo : ∫ lam in (-S)..S, χ lam ^ 2 ≤
      ∫ lam in (-S)..S, χ lam ^ 2 * Real.exp (F * lam ^ 2 / (2 * κ)) := by
    refine intervalIntegral.integral_mono_on hSle hi_base hi_wt fun lam _ => ?_
    have hexp : (1 : ℝ) ≤ Real.exp (F * lam ^ 2 / (2 * κ)) :=
      Real.one_le_exp (by positivity)
    nlinarith [sq_nonneg (χ lam)]
  have hint_hi : ∫ lam in (-S)..S, χ lam ^ 2 * Real.exp (F * lam ^ 2 / (2 * κ)) ≤
      Real.exp (F * S ^ 2 / (2 * κ_min)) * ∫ lam in (-S)..S, χ lam ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hSle hi_wt (hi_base.const_mul _) fun lam hlam => ?_
    have hlam2 : lam ^ 2 ≤ S ^ 2 := by nlinarith [hlam.1, hlam.2]
    have hfrac : F * lam ^ 2 / (2 * κ) ≤ F * S ^ 2 / (2 * κ_min) :=
      div_le_div₀ (by positivity) (by nlinarith) (by positivity) (by linarith)
    have hexp : Real.exp (F * lam ^ 2 / (2 * κ)) ≤ Real.exp (F * S ^ 2 / (2 * κ_min)) :=
      Real.exp_le_exp.2 hfrac
    nlinarith [sq_nonneg (χ lam)]
  have hpi_lo : Real.pi / κ_max ≤ Real.pi / κ :=
    div_le_div_of_nonneg_left Real.pi_pos.le hκp hκhi
  have hpi_hi : Real.pi / κ ≤ Real.pi / κ_min :=
    div_le_div_of_nonneg_left Real.pi_pos.le hκmin hκlo
  unfold scatChiWeight
  constructor
  · exact mul_le_mul hpi_lo hint_lo hchi_nn (by positivity)
  · calc (Real.pi / κ) * ∫ lam in (-S)..S, χ lam ^ 2 * Real.exp (F * lam ^ 2 / (2 * κ))
        ≤ (Real.pi / κ_min) *
            (Real.exp (F * S ^ 2 / (2 * κ_min)) * ∫ lam in (-S)..S, χ lam ^ 2) :=
          mul_le_mul hpi_hi hint_hi
            (intervalIntegral.integral_nonneg hSle fun _ _ => by positivity) (by positivity)
      _ = _ := by ring

private lemma continuous_scatNormalIntegrand_theta {F κ_min a₁ a₂ b ξ e₁ e₂ : ℝ}
    (hF : 0 < F) (hκmin : 0 < κ_min)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))
    (u : Fin 6 → ℂ) :
    Continuous (fun θ : ℝ =>
      (1 / ‖zParam F ξ‖) *
        Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
          (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2)) *
        ‖rayEval F a₁ a₂ b ξ e₁ e₂ θ u‖ ^ 2) := by
  have hzp : 0 < ‖zParam F ξ‖ := norm_zParam_pos hF ξ
  have hbc : Continuous (fun θ : ℝ => bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) := by
    unfold bendForm; fun_prop
  have hbne : ∀ θ : ℝ, 2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2 ≠ 0 :=
    fun θ => (mul_pos (mul_pos two_pos (lt_of_lt_of_le hκmin (hbend θ))) (sq_pos_of_pos hzp)).ne'
  have hray : Continuous (fun θ : ℝ => rayEval F a₁ a₂ b ξ e₁ e₂ θ u) := by
    unfold rayEval rayVec bendForm
    dsimp only
    fun_prop
  exact (continuous_const.mul (Real.continuous_exp.comp
    ((continuous_const.mul ((continuous_const.mul Real.continuous_cos
      |>.add (continuous_const.mul Real.continuous_sin)).pow 2)).neg.div
      ((continuous_const.mul hbc).mul continuous_const) hbne))).mul (hray.norm.pow 2)

/-- Two-sided comparison between `scatNormalQuadWeighted` and `scatNormalQuad` for any weight
`w` such that `θ ↦ w (κ(θ))` is continuous and `w_min ≤ w κ ≤ w_max` on `[κ_min, κ_max]`. -/
theorem scatNormalQuadWeighted_bounds {F κ_min κ_max a₁ a₂ b ξ e₁ e₂ w_min w_max : ℝ}
    (hF : 0 < F) (hκmin : 0 < κ_min)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {w : ℝ → ℝ} (hw_cont : Continuous (fun θ : ℝ => w (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))))
    (hw_bd : ∀ κ : ℝ, κ_min ≤ κ → κ ≤ κ_max → w_min ≤ w κ ∧ w κ ≤ w_max)
    (u : Fin 6 → ℂ) :
    w_min * scatNormalQuad F a₁ a₂ b ξ e₁ e₂ u ≤
      scatNormalQuadWeighted F a₁ a₂ b ξ e₁ e₂ w u ∧
    scatNormalQuadWeighted F a₁ a₂ b ξ e₁ e₂ w u ≤
      w_max * scatNormalQuad F a₁ a₂ b ξ e₁ e₂ u := by
  have hbase_c := continuous_scatNormalIntegrand_theta (ξ := ξ) (e₁ := e₁) (e₂ := e₂)
    hF hκmin (fun θ => (hbend θ).1) u
  have hi_base := hbase_c.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  have hi_wt := (hw_cont.mul hbase_c).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  unfold scatNormalQuadWeighted scatNormalQuad
  constructor
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on h2pi (hi_base.const_mul w_min) hi_wt fun θ _ => ?_
    exact mul_le_mul_of_nonneg_right (hw_bd _ (hbend θ).1 (hbend θ).2).1 (by positivity)
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on h2pi hi_wt (hi_base.const_mul w_max) fun θ _ => ?_
    exact mul_le_mul_of_nonneg_right (hw_bd _ (hbend θ).1 (hbend θ).2).2 (by positivity)

/-- **Weighted Order `-1` Ellipticity (`N = I_F^* χ² I_F` True Frozen Weight)**:
retaining the exact `θ`-dependent frozen weight `w_χ(κ(θ)) = (π / κ(θ)) ∫_{-S}^S χ² e^{F λ²/(2κ)}`
preserves uniform optimal Order `-1` ellipticity across all `(ξ, e₁, e₂) ∈ ℝ³` and all
anisotropic bends `κ_min ≤ κ(ω) ≤ κ_max`. -/
theorem scattering_tensor_symbol_chiWeighted_order_minus_one_coercive
    {F κ_min κ_max S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hS : 0 < S)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) (hχ_pos : 0 < ∫ lam in (-S)..S, χ lam ^ 2) :
    ∃ c > 0, ∀ (a₁ a₂ b ξ e₁ e₂ : ℝ),
      (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      ∀ u : Fin 6 → ℂ,
        c / Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2) * normSq6 u ≤
          scatNormalQuadWeighted F a₁ a₂ b ξ e₁ e₂ (scatChiWeight F S χ) u +
            gaugePenalty F a₁ a₂ b ξ e₁ e₂ u := by
  obtain ⟨c₀, hc₀, hsym⟩ := scattering_tensor_symbol_order_minus_one_coercive hF hκmin hκle
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκmin hκle
  set w_min : ℝ := (Real.pi / κ_max) * ∫ lam in (-S)..S, χ lam ^ 2
  have hwmin_pos : 0 < w_min := mul_pos (div_pos Real.pi_pos hκmax) hχ_pos
  set m : ℝ := min w_min 1
  have hm_pos : 0 < m := lt_min hwmin_pos one_pos
  refine ⟨m * c₀, mul_pos hm_pos hc₀, fun a₁ a₂ b ξ e₁ e₂ hbend u => ?_⟩
  have hw_cont : Continuous (fun θ : ℝ =>
      scatChiWeight F S χ (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))) := by
    have hbc : Continuous (fun θ : ℝ => bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) := by
      unfold bendForm; fun_prop
    have hbne : ∀ θ : ℝ, bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≠ 0 :=
      fun θ => (lt_of_lt_of_le hκmin (hbend θ).1).ne'
    have h2bne : ∀ p : ℝ × ℝ, 2 * bendForm a₁ a₂ b (Real.cos p.1) (Real.sin p.1) ≠ 0 :=
      fun p => mul_ne_zero two_ne_zero (hbne p.1)
    have hjoint : Continuous (fun p : ℝ × ℝ =>
        χ p.2 ^ 2 * Real.exp
          (F * p.2 ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos p.1) (Real.sin p.1)))) :=
      ((hχ_cont.comp continuous_snd).pow 2).mul (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_snd.pow 2)).div
          (continuous_const.mul (hbc.comp continuous_fst)) h2bne))
    unfold scatChiWeight
    exact (continuous_const.div hbc hbne).mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint (-S) S)
  have hlow := (scatNormalQuadWeighted_bounds (ξ := ξ) (e₁ := e₁) (e₂ := e₂)
    hF hκmin hbend hw_cont
    (fun κ hlo hhi => scatChiWeight_bounds hF hκmin hS hlo hhi hχ_cont) u).1
  have hQ_nn : 0 ≤ scatNormalQuad F a₁ a₂ b ξ e₁ e₂ u :=
    intervalIntegral.integral_nonneg (by positivity) fun _ _ => by positivity
  have hG_nn : 0 ≤ gaugePenalty F a₁ a₂ b ξ e₁ e₂ u := by
    unfold gaugePenalty; exact mul_nonneg (by positivity) (normSq3_nonneg _)
  have hpt := hsym a₁ a₂ b ξ e₁ e₂ hbend u
  calc m * c₀ / Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2) * normSq6 u
      = m * (c₀ / Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2) * normSq6 u) := by ring
    _ ≤ m * (scatNormalQuad F a₁ a₂ b ξ e₁ e₂ u + gaugePenalty F a₁ a₂ b ξ e₁ e₂ u) :=
        mul_le_mul_of_nonneg_left hpt hm_pos.le
    _ = m * scatNormalQuad F a₁ a₂ b ξ e₁ e₂ u + m * gaugePenalty F a₁ a₂ b ξ e₁ e₂ u := by ring
    _ ≤ w_min * scatNormalQuad F a₁ a₂ b ξ e₁ e₂ u + 1 * gaugePenalty F a₁ a₂ b ξ e₁ e₂ u :=
        add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hQ_nn)
          (mul_le_mul_of_nonneg_right (min_le_right _ _) hG_nn)
    _ ≤ scatNormalQuadWeighted F a₁ a₂ b ξ e₁ e₂ (scatChiWeight F S χ) u +
          gaugePenalty F a₁ a₂ b ξ e₁ e₂ u := by
        rw [one_mul]
        exact add_le_add hlow le_rfl

end MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D
