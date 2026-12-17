/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# AKNS / Zakharov–Shabat scattering and Riemann–Hilbert inversion on the line

The AKNS system `v' = U(ζ; q, r) v`, `U = [[-iζ, q], [r, iζ]]`, with focusing symmetry `r = -q̄`
(the Zakharov–Shabat problem of the focusing NLS equation).

## General structure (any `q`, `r`)

* `trace_aknsMatrix`, `wronskian_hasDerivAt`, `wronskian_const`: `tr U = 0`, so the Wronskian
  `det [u v]` of two solutions is constant in `x` (the Jost matrix has constant determinant).
* `isAKNSSolution_focusing_conj`: for `r = -q̄`, `(v̄₂, -v̄₁)` solves the system at `ζ̄`;
  `normSq_add_normSq_const`: `|v₁|² + |v₂|²` is constant for real `ζ`.
* `wronskian_decomp`, `scatteringCoeffs_eq`: with `W(ψ̄, ψ) = 1`, `φ = a ψ̄ + b ψ` forces
  `a = W(φ, ψ)`, `b = W(ψ̄, φ)`; `normSq_a_add_normSq_b`: `|a|² + |b|² = 1` from the Jost
  normalisations; `one_add_normSq_reflection`: `1 + |r|² = |a|⁻²` for `r = b / a`.
* `jumpMatrix`, `det_jumpMatrix`, `jumpMatrix_isHermitian`, `jumpMatrix_quadForm(_pos)`: the RH
  jump `J = [[1 + |ρ|², ρ̄ e^{-2ikx}], [ρ e^{2ikx}, 1]]` has `det J = 1` and
  `v* J v = |v₀|² + |ρ e^{2ikx} v₀ + v₁|² > 0` (the positivity behind Zhou's vanishing lemma).
* `smallNorm_existsUnique`, `smallNorm_neumann_solves`, `smallNorm_norm_le`, `smallNorm_sub_le`,
  `smallNorm_lipschitz`: an abstract small-norm equation `μ = f + K μ`, `‖K‖ < 1`, on a Banach
  space has a unique solution, the Neumann series `∑ Kⁿ f`, with `‖μ - f‖ ≤ ‖K‖‖f‖/(1 - ‖K‖)`.

## The reflectionless one-soliton `q = 2η sech(2ηx)`, `r = -q`

* Explicit Jost solutions for every `ζ ∈ ℂ` (`jostM_isAKNSSolution`, `jostN_isAKNSSolution`),
  `W(m, n) = ζ² + η²`, `a(ζ) = (ζ - iη)/(ζ + iη)` (`wronskian_jost_eq_scatA`),
  normalisations at `±∞` (`jost_asymptotics`).
* Reflectionless: `φ = a ψ̄`, `b ≡ 0`, `|a| = 1` on `ℝ` (`jost_decomp_reflectionless`,
  `jost_b_eq_zero`, `normSq_scatA`), so the jump is trivial (`jumpMatrix_zero`).
* Bound state at `ζ = iη`: `a(iη) = 0`, `m = -n`, `|m|² = 2η² sech(2ηx)` integrable.
* Trace identity `∫ |q|² = 2i · lim k (a(k) - 1) = 4η` (`trace_identity`) and reconstruction
  `r(x) = lim_{k → ∞} -2ik e^{ikx} φ₂(x, k)` (`reconstruction`).

## Not attacked

Existence of Jost solutions for general `q ∈ L¹` (Volterra), solvability of the RH problem for
general reflection data (Fredholm theory / vanishing lemma for the Cauchy operator on `L²(ℝ)`),
the identification of the abstract small-norm operator with the Cauchy operator `C_w`, the
`N`-soliton (dressing) formulas, higher trace identities, and the NLS time evolution of the data.
-/

@[expose] public section

namespace MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D

open Complex Filter Topology MeasureTheory ComplexConjugate Matrix

/-- The AKNS (Zakharov–Shabat) coefficient matrix `U(ζ; q, r) = [[-iζ, q], [r, iζ]]`. -/
def aknsMatrix (ζ q r : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![-(I * ζ), q; r, I * ζ]

/-- `(v₁, v₂)` solves the AKNS system `v' = U(ζ; q(x), r(x)) v` at every `x ∈ ℝ`. -/
def IsAKNSSolution (q r : ℝ → ℂ) (ζ : ℂ) (v₁ v₂ : ℝ → ℂ) : Prop :=
  ∀ x : ℝ, HasDerivAt v₁ (-(I * ζ) * v₁ x + q x * v₂ x) x ∧
    HasDerivAt v₂ (r x * v₁ x + I * ζ * v₂ x) x

/-- The Wronskian `det [u v] = u₁ v₂ - u₂ v₁` of two vectors of `ℂ²`. -/
def wronskian (u₁ u₂ v₁ v₂ : ℂ) : ℂ := u₁ * v₂ - u₂ * v₁

theorem trace_aknsMatrix (ζ q r : ℂ) : (aknsMatrix ζ q r).trace = 0 := by
  simp [aknsMatrix, Matrix.trace, Fin.sum_univ_two]

theorem aknsMatrix_mulVec (ζ q r a b : ℂ) :
    aknsMatrix ζ q r *ᵥ ![a, b] = ![-(I * ζ) * a + q * b, r * a + I * ζ * b] := by
  ext i; fin_cases i <;> simp [aknsMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem wronskian_hasDerivAt {q r : ℝ → ℂ} {ζ : ℂ} {u₁ u₂ v₁ v₂ : ℝ → ℂ}
    (hu : IsAKNSSolution q r ζ u₁ u₂) (hv : IsAKNSSolution q r ζ v₁ v₂) (x : ℝ) :
    HasDerivAt (fun y => wronskian (u₁ y) (u₂ y) (v₁ y) (v₂ y)) 0 x := by
  have h := ((hu x).1.mul (hv x).2).sub ((hu x).2.mul (hv x).1)
  exact h.congr_deriv (by ring)

theorem wronskian_const {q r : ℝ → ℂ} {ζ : ℂ} {u₁ u₂ v₁ v₂ : ℝ → ℂ}
    (hu : IsAKNSSolution q r ζ u₁ u₂) (hv : IsAKNSSolution q r ζ v₁ v₂) (x y : ℝ) :
    wronskian (u₁ x) (u₂ x) (v₁ x) (v₂ x) = wronskian (u₁ y) (u₂ y) (v₁ y) (v₂ y) := by
  have hd : Differentiable ℝ (fun y => wronskian (u₁ y) (u₂ y) (v₁ y) (v₂ y)) :=
    fun z => (wronskian_hasDerivAt hu hv z).differentiableAt
  exact is_const_of_deriv_eq_zero hd (fun z => (wronskian_hasDerivAt hu hv z).deriv) x y

theorem isAKNSSolution_focusing_conj {q r : ℝ → ℂ} {ζ : ℂ} {v₁ v₂ : ℝ → ℂ}
    (hr : ∀ x, r x = -conj (q x)) (hv : IsAKNSSolution q r ζ v₁ v₂) :
    IsAKNSSolution q r (conj ζ) (fun x => conj (v₂ x)) (fun x => -conj (v₁ x)) := by
  intro x
  have h1 := (hv x).1.star
  have h2 := (hv x).2.star
  refine ⟨h2.congr_deriv ?_, h1.neg.congr_deriv ?_⟩
  · simp only [Complex.star_def, map_add, map_mul, hr x, map_neg, conj_I, conj_conj]
    ring
  · simp only [Complex.star_def, map_add, map_mul, hr x, map_neg, conj_I]
    ring

theorem normSq_add_normSq_const {q r : ℝ → ℂ} {k : ℝ} {v₁ v₂ : ℝ → ℂ}
    (hr : ∀ x, r x = -conj (q x)) (hv : IsAKNSSolution q r k v₁ v₂) (x y : ℝ) :
    normSq (v₁ x) + normSq (v₂ x) = normSq (v₁ y) + normSq (v₂ y) := by
  have hs := isAKNSSolution_focusing_conj hr hv
  rw [conj_ofReal] at hs
  have h := wronskian_const hv hs x y
  simp only [wronskian] at h
  apply ofReal_injective
  push_cast
  rw [← mul_conj, ← mul_conj, ← mul_conj, ← mul_conj]
  linear_combination -h

theorem wronskian_decomp {p₁ p₂ s₁ s₂ : ℂ} (h : wronskian p₁ p₂ s₁ s₂ = 1) (f₁ f₂ : ℂ) :
    f₁ = wronskian f₁ f₂ s₁ s₂ * p₁ + wronskian p₁ p₂ f₁ f₂ * s₁ ∧
      f₂ = wronskian f₁ f₂ s₁ s₂ * p₂ + wronskian p₁ p₂ f₁ f₂ * s₂ := by
  simp only [wronskian] at h ⊢
  constructor
  · linear_combination (-f₁) * h
  · linear_combination (-f₂) * h

theorem scatteringCoeffs_eq {p₁ p₂ s₁ s₂ f₁ f₂ a b : ℂ} (h : wronskian p₁ p₂ s₁ s₂ = 1)
    (h₁ : f₁ = a * p₁ + b * s₁) (h₂ : f₂ = a * p₂ + b * s₂) :
    a = wronskian f₁ f₂ s₁ s₂ ∧ b = wronskian p₁ p₂ f₁ f₂ := by
  simp only [wronskian] at h ⊢
  subst h₁ h₂
  constructor
  · linear_combination (-a) * h
  · linear_combination (-b) * h

theorem normSq_decomp {s₁ s₂ a b : ℂ} (hs : normSq s₁ + normSq s₂ = 1) :
    normSq (a * conj s₂ + b * s₁) + normSq (a * -conj s₁ + b * s₂) = normSq a + normSq b := by
  apply ofReal_injective
  have hs' : s₁ * conj s₁ + s₂ * conj s₂ = 1 := by
    rw [mul_conj, mul_conj]; exact_mod_cast hs
  push_cast
  simp only [← mul_conj, map_add, map_mul, map_neg, conj_conj]
  linear_combination (a * conj a + b * conj b) * hs'

theorem normSq_a_add_normSq_b {q r : ℝ → ℂ} {k : ℝ} {φ₁ φ₂ ψ₁ ψ₂ : ℝ → ℂ} {a b : ℂ}
    (hr : ∀ x, r x = -conj (q x))
    (hψ : IsAKNSSolution q r k ψ₁ ψ₂)
    (hφbot : Tendsto (fun x => normSq (φ₁ x) + normSq (φ₂ x)) atBot (𝓝 1))
    {x₀ : ℝ} (hψ₀ : normSq (ψ₁ x₀) + normSq (ψ₂ x₀) = 1)
    (hdec : ∀ x, φ₁ x = a * conj (ψ₂ x) + b * ψ₁ x ∧ φ₂ x = a * -conj (ψ₁ x) + b * ψ₂ x) :
    normSq a + normSq b = 1 := by
  have hconst : ∀ x, normSq (φ₁ x) + normSq (φ₂ x) = normSq a + normSq b := by
    intro x
    rw [(hdec x).1, (hdec x).2]
    exact normSq_decomp ((normSq_add_normSq_const hr hψ x x₀).trans hψ₀)
  have ht : Tendsto (fun x => normSq (φ₁ x) + normSq (φ₂ x)) atBot (𝓝 (normSq a + normSq b)) := by
    simp only [hconst]; exact tendsto_const_nhds
  exact tendsto_nhds_unique ht hφbot

theorem one_add_normSq_reflection {a b : ℂ} (hab : normSq a + normSq b = 1) (ha : a ≠ 0) :
    1 + normSq (b / a) = (normSq a)⁻¹ := by
  have : normSq a ≠ 0 := normSq_eq_zero.not.mpr ha
  rw [normSq_div]
  field_simp
  linarith

/-- The Riemann–Hilbert jump matrix `J(k; x)` on the real line for reflection coefficient `ρ`. -/
noncomputable def jumpMatrix (ρ : ℂ) (k x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 + normSq ρ, conj ρ * exp (-(2 * I * k * x)); ρ * exp (2 * I * k * x), 1]

theorem conj_exp_phase (k x : ℝ) : conj (exp (2 * I * k * x)) = exp (-(2 * I * k * x)) := by
  rw [← exp_conj]; congr 1; simp [conj_ofReal, map_ofNat]

theorem exp_phase_mul (k x : ℝ) : exp (2 * I * k * x) * exp (-(2 * I * k * x)) = 1 := by
  rw [← exp_add]; simp

theorem det_jumpMatrix (ρ : ℂ) (k x : ℝ) : (jumpMatrix ρ k x).det = 1 := by
  have h := exp_phase_mul k x
  simp only [jumpMatrix, Matrix.det_fin_two_of, ← mul_conj]
  linear_combination (-(ρ * conj ρ)) * h

theorem jumpMatrix_isHermitian (ρ : ℂ) (k x : ℝ) : (jumpMatrix ρ k x).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [jumpMatrix, Fin.zero_eta, Fin.isValue, Fin.mk_one, conjTranspose_apply, of_apply,
      cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, star_add, star_one, star_mul',
      RCLike.star_def, conj_ofReal, conj_exp_phase, conj_conj]
  rw [← exp_conj]; simp [conj_ofReal, map_ofNat]

theorem jumpMatrix_quadForm (ρ : ℂ) (k x : ℝ) (v : Fin 2 → ℂ) :
    star v ⬝ᵥ (jumpMatrix ρ k x *ᵥ v) =
      ((normSq (v 0) + normSq (ρ * exp (2 * I * k * x) * v 0 + v 1) : ℝ) : ℂ) := by
  have h := exp_phase_mul k x
  have hc := conj_exp_phase k x
  push_cast
  simp only [← mul_conj, map_add, map_mul, hc]
  simp [jumpMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← mul_conj]
  linear_combination (-(ρ * conj ρ * v 0 * conj (v 0))) * h

theorem jumpMatrix_quadForm_pos (ρ : ℂ) (k x : ℝ) {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ (jumpMatrix ρ k x *ᵥ v)).re := by
  rw [jumpMatrix_quadForm, ofReal_re]
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro h1; apply hv; ext i; fin_cases i <;> simp [h0, h1]
    simp [h0, normSq_pos.mpr h1]
  · have := normSq_pos.mpr h0
    have := normSq_nonneg (ρ * exp (2 * I * k * x) * v 0 + v 1)
    linarith

section SmallNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem smallNorm_norm_le {K : E →L[ℂ] E} (hK : ‖K‖ < 1) {f μ : E} (hμ : μ = f + K μ) :
    ‖μ‖ ≤ ‖f‖ / (1 - ‖K‖) := by
  rw [le_div_iff₀ (by linarith)]
  have h1 : ‖μ‖ ≤ ‖f‖ + ‖K‖ * ‖μ‖ :=
    (le_of_eq (congrArg norm hμ)).trans ((norm_add_le _ _).trans (by gcongr; exact K.le_opNorm μ))
  linarith

omit [CompleteSpace E] in
theorem smallNorm_sub_le {K : E →L[ℂ] E} (hK : ‖K‖ < 1) {f μ : E} (hμ : μ = f + K μ) :
    ‖μ - f‖ ≤ ‖K‖ * ‖f‖ / (1 - ‖K‖) := by
  have h : μ - f = K μ := by rw [sub_eq_iff_eq_add']; exact hμ
  rw [h, mul_div_assoc]
  exact (K.le_opNorm μ).trans (by gcongr; exact smallNorm_norm_le hK hμ)

omit [CompleteSpace E] in
theorem smallNorm_lipschitz {K : E →L[ℂ] E} (hK : ‖K‖ < 1) {f g μ ν : E}
    (hμ : μ = f + K μ) (hν : ν = g + K ν) : ‖μ - ν‖ ≤ ‖f - g‖ / (1 - ‖K‖) := by
  refine smallNorm_norm_le hK ?_
  rw [map_sub]
  nth_rewrite 1 [hμ, hν]
  abel

theorem smallNorm_neumann_solves {K : E →L[ℂ] E} (hK : ‖K‖ < 1) (f : E) :
    (∑' n : ℕ, K ^ n) f = f + K ((∑' n : ℕ, K ^ n) f) := by
  have h := congrArg (fun T : E →L[ℂ] E => T f) (mul_neg_geom_series K hK)
  simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self] at h
  nth_rewrite 2 [← h]
  abel

theorem smallNorm_existsUnique {K : E →L[ℂ] E} (hK : ‖K‖ < 1) (f : E) :
    ∃! μ : E, μ = f + K μ := by
  refine ⟨(∑' n : ℕ, K ^ n) f, smallNorm_neumann_solves hK f, fun ν hν => ?_⟩
  have h := smallNorm_lipschitz hK hν (smallNorm_neumann_solves hK f)
  rw [sub_self, norm_zero, zero_div] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

end SmallNorm

section Soliton

/-! ### The reflectionless one-soliton (`q = 2η sech(2ηx)`, `r = -q̄`) -/

/-- `tanh(2ηx)` as a complex number. -/
noncomputable def tanhC (η x : ℝ) : ℂ := (Real.tanh (2 * η * x) : ℂ)

/-- `sech(2ηx) = 1 / cosh(2ηx)` as a complex number. -/
noncomputable def sechC (η x : ℝ) : ℂ := ((Real.cosh (2 * η * x))⁻¹ : ℝ)

/-- The one-soliton potential `q(x) = 2η sech(2ηx)`. -/
noncomputable def solitonQ (η x : ℝ) : ℂ := 2 * η * sechC η x

/-- The focusing partner `r = -q̄` (`q` is real here). -/
noncomputable def solitonR (η x : ℝ) : ℂ := -solitonQ η x

/-- First component of the unnormalised left Jost solution `m(x, ζ)`. -/
noncomputable def jostM₁ (η : ℝ) (ζ : ℂ) (x : ℝ) : ℂ :=
  exp (-(I * ζ) * x) * (ζ - I * η * tanhC η x)

/-- Second component of the unnormalised left Jost solution `m(x, ζ)`. -/
noncomputable def jostM₂ (η : ℝ) (ζ : ℂ) (x : ℝ) : ℂ :=
  exp (-(I * ζ) * x) * (-(I * η) * sechC η x)

/-- First component of the unnormalised right Jost solution `n(x, ζ)`. -/
noncomputable def jostN₁ (η : ℝ) (ζ : ℂ) (x : ℝ) : ℂ :=
  exp (I * ζ * x) * (-(I * η) * sechC η x)

/-- Second component of the unnormalised right Jost solution `n(x, ζ)`. -/
noncomputable def jostN₂ (η : ℝ) (ζ : ℂ) (x : ℝ) : ℂ :=
  exp (I * ζ * x) * (ζ + I * η * tanhC η x)

/-- The transmission-type scattering coefficient `a(ζ) = (ζ - iη) / (ζ + iη)`. -/
noncomputable def scatA (η : ℝ) (ζ : ℂ) : ℂ := (ζ - I * η) / (ζ + I * η)

theorem tanh_sq_add_inv_cosh_sq (y : ℝ) : Real.tanh y ^ 2 + (Real.cosh y)⁻¹ ^ 2 = 1 := by
  have hc := Real.cosh_pos y
  have h := Real.cosh_sq y
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp
  linarith

theorem tanhC_sq_add_sechC_sq (η x : ℝ) : tanhC η x ^ 2 + sechC η x ^ 2 = 1 := by
  simp only [tanhC, sechC]
  rw [← ofReal_pow, ← ofReal_pow, ← ofReal_add, tanh_sq_add_inv_cosh_sq, ofReal_one]

theorem hasDerivAt_lin (η x : ℝ) : HasDerivAt (fun y : ℝ => 2 * η * y) (2 * η) x := by
  simpa using (hasDerivAt_id x).const_mul (2 * η)

theorem hasDerivAt_tanh_lin (η x : ℝ) :
    HasDerivAt (fun y => Real.tanh (2 * η * y)) (2 * η * (Real.cosh (2 * η * x))⁻¹ ^ 2) x := by
  have hc := Real.cosh_pos (2 * η * x)
  have h := ((Real.hasDerivAt_sinh _).comp x (hasDerivAt_lin η x)).div
      ((Real.hasDerivAt_cosh _).comp x (hasDerivAt_lin η x)) hc.ne'
  have hf : (fun y => Real.tanh (2 * η * y)) =
      fun y => (Real.sinh ∘ fun y => 2 * η * y) y / (Real.cosh ∘ fun y => 2 * η * y) y := by
    funext y; simp [Real.tanh_eq_sinh_div_cosh]
  rw [hf]
  refine h.congr_deriv ?_
  have hs := Real.cosh_sq (2 * η * x)
  simp only [Function.comp_apply]
  field_simp
  linear_combination η * hs

theorem hasDerivAt_inv_cosh_lin (η x : ℝ) :
    HasDerivAt (fun y => (Real.cosh (2 * η * y))⁻¹)
      (-(2 * η) * (Real.cosh (2 * η * x))⁻¹ * Real.tanh (2 * η * x)) x := by
  have hc := Real.cosh_pos (2 * η * x)
  have h := ((Real.hasDerivAt_cosh _).comp x (hasDerivAt_lin η x)).inv hc.ne'
  refine h.congr_deriv ?_
  simp only [Function.comp_apply, Real.tanh_eq_sinh_div_cosh]
  field_simp

theorem hasDerivAt_tanhC (η x : ℝ) :
    HasDerivAt (tanhC η) (2 * η * sechC η x ^ 2) x := by
  refine (hasDerivAt_tanh_lin η x).ofReal_comp.congr_deriv ?_
  simp only [sechC]; push_cast; ring

theorem hasDerivAt_sechC (η x : ℝ) :
    HasDerivAt (sechC η) (-(2 * η) * sechC η x * tanhC η x) x := by
  refine (hasDerivAt_inv_cosh_lin η x).ofReal_comp.congr_deriv ?_
  simp only [sechC, tanhC]; push_cast; ring

theorem hasDerivAt_cexp_lin (c : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => exp (c * y)) (c * exp (c * x)) x := by
  have h := ((hasDerivAt_id x).ofReal_comp.const_mul c).cexp
  refine h.congr_deriv ?_
  simp; ring

theorem exp_neg_mul_exp (c : ℂ) (x : ℝ) : exp (-c * x) * exp (c * x) = 1 := by
  rw [← exp_add, neg_mul, neg_add_cancel, exp_zero]

theorem solitonR_eq_neg_conj (η x : ℝ) : solitonR η x = -conj (solitonQ η x) := by
  simp only [solitonR, solitonQ, sechC, map_mul, conj_ofReal, map_ofNat]

theorem jostM_isAKNSSolution (η : ℝ) (ζ : ℂ) :
    IsAKNSSolution (solitonQ η) (solitonR η) ζ (jostM₁ η ζ) (jostM₂ η ζ) := by
  intro x
  have he := hasDerivAt_cexp_lin (-(I * ζ)) x
  have hT := hasDerivAt_tanhC η x
  have hS := hasDerivAt_sechC η x
  constructor
  · have h := he.mul ((hasDerivAt_const x ζ).sub (hT.const_mul (I * η)))
    refine h.congr_deriv ?_
    simp only [jostM₁, jostM₂, solitonQ, Pi.sub_apply]
    ring
  · have h := he.mul (hS.const_mul (-(I * η)))
    refine h.congr_deriv ?_
    simp only [jostM₁, jostM₂, solitonR, solitonQ]
    ring_nf; simp only [I_sq]; ring

theorem jostN_isAKNSSolution (η : ℝ) (ζ : ℂ) :
    IsAKNSSolution (solitonQ η) (solitonR η) ζ (jostN₁ η ζ) (jostN₂ η ζ) := by
  intro x
  have he := hasDerivAt_cexp_lin (I * ζ) x
  have hT := hasDerivAt_tanhC η x
  have hS := hasDerivAt_sechC η x
  constructor
  · have h := he.mul (hS.const_mul (-(I * η)))
    refine h.congr_deriv ?_
    simp only [jostN₁, jostN₂, solitonQ]
    ring_nf; simp only [I_sq]; ring
  · have h := he.mul ((hasDerivAt_const x ζ).add (hT.const_mul (I * η)))
    refine h.congr_deriv ?_
    simp only [jostN₁, jostN₂, solitonR, solitonQ, Pi.add_apply]
    ring

theorem wronskian_jostM_jostN (η : ℝ) (ζ : ℂ) (x : ℝ) :
    wronskian (jostM₁ η ζ x) (jostM₂ η ζ x) (jostN₁ η ζ x) (jostN₂ η ζ x) = ζ ^ 2 + η ^ 2 := by
  have he := exp_neg_mul_exp (I * ζ) x
  have ht := tanhC_sq_add_sechC_sq η x
  simp only [wronskian, jostM₁, jostM₂, jostN₁, jostN₂]
  have h : ∀ e₁ e₂ : ℂ, e₁ * (ζ - I * η * tanhC η x) * (e₂ * (ζ + I * η * tanhC η x)) -
      e₁ * (-(I * η) * sechC η x) * (e₂ * (-(I * η) * sechC η x)) =
        e₁ * e₂ * (ζ ^ 2 - I ^ 2 * η ^ 2 * (tanhC η x ^ 2 + sechC η x ^ 2)) := by
    intro e₁ e₂; ring
  rw [h, he, ht, I_sq]; ring

theorem add_I_mul_ne_zero {η : ℝ} (hη : η ≠ 0) (k : ℝ) : (k : ℂ) + I * η ≠ 0 := by
  intro h
  have := congrArg im h
  simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, I_im, ofReal_re, one_mul, zero_add,
    zero_im] at this
  exact hη this

theorem sub_I_mul_ne_zero {η : ℝ} (hη : η ≠ 0) (k : ℝ) : (k : ℂ) - I * η ≠ 0 := by
  intro h
  have := congrArg im h
  simp only [sub_im, ofReal_im, mul_im, I_re, mul_zero, I_im, ofReal_re, one_mul, zero_add,
    zero_sub, zero_im, neg_eq_zero] at this
  exact hη this

theorem wronskian_jost_eq_scatA (η : ℝ) {ζ : ℂ} (hz : ζ + I * η ≠ 0) (x : ℝ) :
    wronskian (jostM₁ η ζ x / (ζ + I * η)) (jostM₂ η ζ x / (ζ + I * η))
      (jostN₁ η ζ x / (ζ + I * η)) (jostN₂ η ζ x / (ζ + I * η)) = scatA η ζ := by
  have h := wronskian_jostM_jostN η ζ x
  have h' : ζ ^ 2 + (η : ℂ) ^ 2 = (ζ - I * η) * (ζ + I * η) := by
    ring_nf; simp only [I_sq]; ring
  simp only [wronskian, scatA] at h ⊢
  rw [h'] at h
  field_simp
  linear_combination h

theorem conj_exp_I_mul (k x : ℝ) : conj (exp (I * k * x)) = exp (-(I * k) * x) := by
  rw [← exp_conj]; congr 1; simp [conj_ofReal]

theorem wronskian_conj_swap (s₁ s₂ : ℂ) :
    wronskian (conj s₂) (-conj s₁) s₁ s₂ = ((normSq s₁ + normSq s₂ : ℝ) : ℂ) := by
  simp only [wronskian]; push_cast; rw [← mul_conj, ← mul_conj]; ring

theorem jost_decomp_reflectionless {η : ℝ} (hη : η ≠ 0) (k x : ℝ) :
    jostM₁ η k x / (k + I * η) =
        scatA η k * conj (jostN₂ η k x / (k + I * η)) + 0 * (jostN₁ η k x / (k + I * η)) ∧
      jostM₂ η k x / (k + I * η) =
        scatA η k * -conj (jostN₁ η k x / (k + I * η)) + 0 * (jostN₂ η k x / (k + I * η)) := by
  have h1 := add_I_mul_ne_zero hη k
  have h2 := sub_I_mul_ne_zero hη k
  have hc : conj ((k : ℂ) + I * η) = k - I * η := by simp [conj_ofReal]; ring
  constructor
  · simp only [jostM₁, jostN₂, scatA, map_div₀, hc, map_mul, map_add, conj_exp_I_mul,
      conj_ofReal, conj_I, tanhC]
    field_simp
    ring
  · simp only [jostM₂, jostN₁, scatA, map_div₀, hc, map_mul, map_neg, conj_exp_I_mul,
      conj_ofReal, conj_I, sechC]
    field_simp
    ring

theorem normSq_jostN_normalized {η : ℝ} (hη : η ≠ 0) (k x : ℝ) :
    normSq (jostN₁ η k x / (k + I * η)) + normSq (jostN₂ η k x / (k + I * η)) = 1 := by
  have h1 := add_I_mul_ne_zero hη k
  have h2 := sub_I_mul_ne_zero hη k
  have hc : conj ((k : ℂ) + I * η) = k - I * η := by simp [conj_ofReal]; ring
  have ht := tanhC_sq_add_sechC_sq η x
  have hct : conj (tanhC η x) = tanhC η x := by simp only [tanhC, conj_ofReal]
  have hcs : conj (sechC η x) = sechC η x := by simp only [sechC, conj_ofReal]
  apply ofReal_injective
  push_cast
  rw [← mul_conj, ← mul_conj]
  simp only [jostN₁, jostN₂, map_div₀, hc, map_mul, map_add, map_neg, conj_exp_I_mul,
    conj_ofReal, conj_I, hct, hcs]
  field_simp
  have he' : exp (I * k * x) * exp (-(I * k * x)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  linear_combination (-(I ^ 2 * (η : ℂ) ^ 2 * sechC η x ^ 2) +
      (k + I * η * tanhC η x) * (k + -(I * η * tanhC η x))) * he' + (-(I ^ 2 * (η : ℂ) ^ 2)) * ht

theorem normSq_scatA {η : ℝ} (hη : η ≠ 0) (k : ℝ) : normSq (scatA η k) = 1 := by
  have h : normSq ((k : ℂ) + I * η) ≠ 0 := normSq_eq_zero.not.mpr (add_I_mul_ne_zero hη k)
  rw [scatA, normSq_div, div_eq_one_iff_eq h]
  simp [normSq_apply]

theorem jost_b_eq_zero {η : ℝ} (hη : η ≠ 0) (k x : ℝ) :
    wronskian (conj (jostN₂ η k x / (k + I * η))) (-conj (jostN₁ η k x / (k + I * η)))
      (jostM₁ η k x / (k + I * η)) (jostM₂ η k x / (k + I * η)) = 0 := by
  have hW : wronskian (conj (jostN₂ η k x / (k + I * η))) (-conj (jostN₁ η k x / (k + I * η)))
      (jostN₁ η k x / (k + I * η)) (jostN₂ η k x / (k + I * η)) = 1 := by
    rw [wronskian_conj_swap, normSq_jostN_normalized hη, ofReal_one]
  have hd := jost_decomp_reflectionless hη k x
  exact ((scatteringCoeffs_eq hW hd.1 hd.2).2).symm

theorem tendsto_cosh_atTop : Tendsto Real.cosh atTop atTop := by
  refine tendsto_atTop_mono (fun y => ?_) (Real.tendsto_exp_atTop.atTop_div_const two_pos)
  rw [Real.cosh_eq]; have := Real.exp_pos (-y); linarith

theorem tendsto_cosh_atBot : Tendsto Real.cosh atBot atTop :=
  (tendsto_cosh_atTop.comp tendsto_neg_atBot_atTop).congr fun y => by simp [Real.cosh_neg]

theorem tanh_eq_one_sub (y : ℝ) : Real.tanh y = 1 - Real.exp (-y) * (Real.cosh y)⁻¹ := by
  have hc := Real.cosh_pos y
  have h := Real.cosh_sub_sinh y
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp
  linarith

theorem tanh_eq_sub_one (y : ℝ) : Real.tanh y = Real.exp y * (Real.cosh y)⁻¹ - 1 := by
  have hc := Real.cosh_pos y
  have h := Real.cosh_add_sinh y
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp
  linarith

theorem tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have h := tendsto_const_nhds (x := (1 : ℝ)).sub
    (Real.tendsto_exp_neg_atTop_nhds_zero.mul tendsto_cosh_atTop.inv_tendsto_atTop)
  simp only [mul_zero, sub_zero] at h
  exact h.congr fun y => (tanh_eq_one_sub y).symm

theorem tendsto_tanh_atBot : Tendsto Real.tanh atBot (𝓝 (-1)) := by
  have h := (Real.tendsto_exp_atBot.mul tendsto_cosh_atBot.inv_tendsto_atTop).sub
    (tendsto_const_nhds (x := (1 : ℝ)))
  simp only [mul_zero, zero_sub] at h
  exact h.congr fun y => (tanh_eq_sub_one y).symm

theorem tendsto_lin_atTop {η : ℝ} (hη : 0 < η) : Tendsto (fun x : ℝ => 2 * η * x) atTop atTop :=
  tendsto_id.const_mul_atTop (by positivity)

theorem tendsto_lin_atBot {η : ℝ} (hη : 0 < η) : Tendsto (fun x : ℝ => 2 * η * x) atBot atBot :=
  tendsto_id.const_mul_atBot (by positivity)

theorem tendsto_tanhC_atTop {η : ℝ} (hη : 0 < η) : Tendsto (tanhC η) atTop (𝓝 1) := by
  have h := (continuous_ofReal.tendsto 1).comp (tendsto_tanh_atTop.comp (tendsto_lin_atTop hη))
  rw [ofReal_one] at h; exact h

theorem tendsto_tanhC_atBot {η : ℝ} (hη : 0 < η) : Tendsto (tanhC η) atBot (𝓝 (-1)) := by
  have h := (continuous_ofReal.tendsto (-1)).comp (tendsto_tanh_atBot.comp (tendsto_lin_atBot hη))
  rw [ofReal_neg, ofReal_one] at h; exact h

theorem tendsto_sechC_atTop {η : ℝ} (hη : 0 < η) : Tendsto (sechC η) atTop (𝓝 0) := by
  have h := (continuous_ofReal.tendsto 0).comp
    (tendsto_cosh_atTop.inv_tendsto_atTop.comp (tendsto_lin_atTop hη))
  rw [ofReal_zero] at h; exact h

theorem tendsto_sechC_atBot {η : ℝ} (hη : 0 < η) : Tendsto (sechC η) atBot (𝓝 0) := by
  have h := (continuous_ofReal.tendsto 0).comp
    (tendsto_cosh_atBot.inv_tendsto_atTop.comp (tendsto_lin_atBot hη))
  rw [ofReal_zero] at h; exact h

theorem exp_mul_div_cancel (c : ℂ) (x : ℝ) (y d : ℂ) :
    exp (c * x) * (exp (-c * x) * y / d) = y / d := by
  have h := exp_neg_mul_exp c x
  rw [div_eq_mul_inv, div_eq_mul_inv]
  linear_combination (y * d⁻¹) * h

theorem exp_neg_mul_div_cancel (c : ℂ) (x : ℝ) (y d : ℂ) :
    exp (-c * x) * (exp (c * x) * y / d) = y / d := by
  have h := exp_neg_mul_exp c x
  rw [div_eq_mul_inv, div_eq_mul_inv]
  linear_combination (y * d⁻¹) * h

theorem jost_asymptotics {η : ℝ} (hη : 0 < η) {ζ : ℂ} (hz : ζ + I * η ≠ 0) :
    Tendsto (fun x : ℝ => exp (I * ζ * x) * (jostM₁ η ζ x / (ζ + I * η))) atBot (𝓝 1) ∧
      Tendsto (fun x : ℝ => exp (I * ζ * x) * (jostM₂ η ζ x / (ζ + I * η))) atBot (𝓝 0) ∧
      Tendsto (fun x : ℝ => exp (I * ζ * x) * (jostM₁ η ζ x / (ζ + I * η))) atTop
        (𝓝 (scatA η ζ)) ∧
      Tendsto (fun x : ℝ => exp (-(I * ζ) * x) * (jostN₂ η ζ x / (ζ + I * η))) atTop (𝓝 1) ∧
      Tendsto (fun x : ℝ => exp (-(I * ζ) * x) * (jostN₁ η ζ x / (ζ + I * η))) atTop (𝓝 0) := by
  have hM₁ : ∀ x : ℝ, exp (I * ζ * x) * (jostM₁ η ζ x / (ζ + I * η)) =
      (ζ - I * η * tanhC η x) / (ζ + I * η) := fun x => exp_mul_div_cancel _ x _ _
  have hM₂ : ∀ x : ℝ, exp (I * ζ * x) * (jostM₂ η ζ x / (ζ + I * η)) =
      (-(I * η) * sechC η x) / (ζ + I * η) := fun x => exp_mul_div_cancel _ x _ _
  have hN₂ : ∀ x : ℝ, exp (-(I * ζ) * x) * (jostN₂ η ζ x / (ζ + I * η)) =
      (ζ + I * η * tanhC η x) / (ζ + I * η) := fun x => exp_neg_mul_div_cancel _ x _ _
  have hN₁ : ∀ x : ℝ, exp (-(I * ζ) * x) * (jostN₁ η ζ x / (ζ + I * η)) =
      (-(I * η) * sechC η x) / (ζ + I * η) := fun x => exp_neg_mul_div_cancel _ x _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := (tendsto_const_nhds (x := ζ)).sub ((tendsto_tanhC_atBot hη).const_mul (I * η))
      |>.div_const (ζ + I * η)
    rw [mul_neg_one, sub_neg_eq_add, div_self hz] at h
    exact h.congr fun x => (hM₁ x).symm
  · have h := ((tendsto_sechC_atBot hη).const_mul (-(I * η))).div_const (ζ + I * η)
    rw [mul_zero, zero_div] at h
    exact h.congr fun x => (hM₂ x).symm
  · have h := (tendsto_const_nhds (x := ζ)).sub ((tendsto_tanhC_atTop hη).const_mul (I * η))
      |>.div_const (ζ + I * η)
    rw [mul_one] at h
    exact h.congr fun x => (hM₁ x).symm
  · have h := (tendsto_const_nhds (x := ζ)).add ((tendsto_tanhC_atTop hη).const_mul (I * η))
      |>.div_const (ζ + I * η)
    rw [mul_one, div_self hz] at h
    exact h.congr fun x => (hN₂ x).symm
  · have h := ((tendsto_sechC_atTop hη).const_mul (-(I * η))).div_const (ζ + I * η)
    rw [mul_zero, zero_div] at h
    exact h.congr fun x => (hN₁ x).symm

theorem scatA_boundState (η : ℝ) : scatA η (I * η) = 0 := by
  simp [scatA]

theorem exp_mul_one_sub_tanh (η x : ℝ) :
    Real.exp (η * x) * (1 - Real.tanh (2 * η * x)) =
      Real.exp (-(η * x)) * (Real.cosh (2 * η * x))⁻¹ := by
  have hc := Real.cosh_pos (2 * η * x)
  have h := Real.cosh_sub_sinh (2 * η * x)
  have he : Real.exp (η * x) * Real.exp (-(2 * η * x)) = Real.exp (-(η * x)) := by
    rw [← Real.exp_add]; ring_nf
  rw [Real.tanh_eq_sinh_div_cosh, one_sub_div hc.ne', h, mul_div_assoc', he, div_eq_mul_inv]

theorem exp_neg_mul_one_add_tanh (η x : ℝ) :
    Real.exp (-(η * x)) * (1 + Real.tanh (2 * η * x)) =
      Real.exp (η * x) * (Real.cosh (2 * η * x))⁻¹ := by
  have hc := Real.cosh_pos (2 * η * x)
  have h := Real.cosh_add_sinh (2 * η * x)
  have he : Real.exp (-(η * x)) * Real.exp (2 * η * x) = Real.exp (η * x) := by
    rw [← Real.exp_add]; ring_nf
  rw [Real.tanh_eq_sinh_div_cosh, one_add_div hc.ne', h, mul_div_assoc', he, div_eq_mul_inv]

theorem exp_boundState_left (η x : ℝ) : exp (-(I * (I * η)) * x) = (Real.exp (η * x) : ℂ) := by
  rw [ofReal_exp]; congr 1; push_cast; linear_combination (-(η : ℂ) * x) * I_sq

theorem exp_boundState_right (η x : ℝ) : exp (I * (I * η) * x) = (Real.exp (-(η * x)) : ℂ) := by
  rw [ofReal_exp]; congr 1; push_cast; linear_combination ((η : ℂ) * x) * I_sq

theorem jostM_boundState (η x : ℝ) :
    jostM₁ η (I * η) x = I * η * (Real.exp (-(η * x)) * (Real.cosh (2 * η * x))⁻¹ : ℝ) ∧
      jostM₂ η (I * η) x = -(I * η) * (Real.exp (η * x) * (Real.cosh (2 * η * x))⁻¹ : ℝ) := by
  constructor
  · rw [jostM₁, exp_boundState_left, ← exp_mul_one_sub_tanh, tanhC]
    push_cast; ring
  · rw [jostM₂, exp_boundState_left, sechC]
    push_cast; ring

theorem jostN_boundState (η x : ℝ) :
    jostN₁ η (I * η) x = -(I * η) * (Real.exp (-(η * x)) * (Real.cosh (2 * η * x))⁻¹ : ℝ) ∧
      jostN₂ η (I * η) x = I * η * (Real.exp (η * x) * (Real.cosh (2 * η * x))⁻¹ : ℝ) := by
  constructor
  · rw [jostN₁, exp_boundState_right, sechC]
    push_cast; ring
  · rw [jostN₂, exp_boundState_right, ← exp_neg_mul_one_add_tanh, tanhC]
    push_cast; ring

theorem jostM_eq_neg_jostN_boundState (η x : ℝ) :
    jostM₁ η (I * η) x = -jostN₁ η (I * η) x ∧ jostM₂ η (I * η) x = -jostN₂ η (I * η) x := by
  rw [(jostM_boundState η x).1, (jostM_boundState η x).2, (jostN_boundState η x).1,
    (jostN_boundState η x).2]
  constructor <;> ring

theorem normSq_jostM_boundState (η x : ℝ) :
    normSq (jostM₁ η (I * η) x) + normSq (jostM₂ η (I * η) x) =
      2 * η ^ 2 * (Real.cosh (2 * η * x))⁻¹ := by
  rw [(jostM_boundState η x).1, (jostM_boundState η x).2]
  simp only [normSq_mul, normSq_neg, normSq_I, normSq_ofReal]
  have hc := Real.cosh_pos (2 * η * x)
  have hcosh := Real.cosh_eq (2 * η * x)
  have h1 : Real.exp (-(η * x)) * Real.exp (-(η * x)) = Real.exp (-(2 * η * x)) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (η * x) * Real.exp (η * x) = Real.exp (2 * η * x) := by
    rw [← Real.exp_add]; ring_nf
  have hsum : Real.exp (-(η * x)) * Real.exp (-(η * x)) + Real.exp (η * x) * Real.exp (η * x) =
      2 * Real.cosh (2 * η * x) := by rw [h1, h2, hcosh]; ring
  rw [show 2 * η ^ 2 * (Real.cosh (2 * η * x))⁻¹ =
      η ^ 2 * ((Real.cosh (2 * η * x))⁻¹) ^ 2 * (2 * Real.cosh (2 * η * x)) by field_simp, ← hsum]
  ring

theorem inv_cosh_le (y : ℝ) : (Real.cosh y)⁻¹ ≤ 4 * (1 + y ^ 2)⁻¹ := by
  have hq := Real.quadratic_le_exp_of_nonneg (abs_nonneg y)
  have hn := Real.exp_pos (-|y|)
  have ha := abs_nonneg y
  have hs : |y| ^ 2 = y ^ 2 := sq_abs y
  have hc : (1 + y ^ 2) / 4 ≤ Real.cosh y := by
    rw [← Real.cosh_abs, Real.cosh_eq]; nlinarith
  calc (Real.cosh y)⁻¹ ≤ ((1 + y ^ 2) / 4)⁻¹ := inv_anti₀ (by positivity) hc
    _ = 4 * (1 + y ^ 2)⁻¹ := by field_simp

theorem continuous_inv_cosh_lin (η : ℝ) : Continuous fun x : ℝ => (Real.cosh (2 * η * x))⁻¹ :=
  (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).inv₀
    fun _ => (Real.cosh_pos _).ne'

theorem integrable_inv_cosh_lin {η : ℝ} (hη : η ≠ 0) :
    Integrable fun x : ℝ => (Real.cosh (2 * η * x))⁻¹ := by
  have hg := (integrable_inv_one_add_sq.comp_mul_left' (R := 2 * η) (by positivity)).const_mul 4
  refine hg.mono' (continuous_inv_cosh_lin η).aestronglyMeasurable (Eventually.of_forall
    fun _ => ?_)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.cosh_pos _).le)]
  exact inv_cosh_le _

theorem integrable_normSq_jostM_boundState {η : ℝ} (hη : η ≠ 0) :
    Integrable fun x : ℝ => normSq (jostM₁ η (I * η) x) + normSq (jostM₂ η (I * η) x) := by
  simp only [normSq_jostM_boundState]
  exact (integrable_inv_cosh_lin hη).const_mul _

theorem normSq_solitonQ (η x : ℝ) :
    normSq (solitonQ η x) = 4 * η ^ 2 * ((Real.cosh (2 * η * x))⁻¹) ^ 2 := by
  have h : solitonQ η x = ((2 * η * (Real.cosh (2 * η * x))⁻¹ : ℝ) : ℂ) := by
    simp only [solitonQ, sechC]; push_cast; ring
  rw [h, normSq_ofReal]; ring

theorem integral_normSq_solitonQ {η : ℝ} (hη : 0 < η) :
    ∫ x, normSq (solitonQ η x) = 4 * η := by
  simp only [normSq_solitonQ]
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y => 2 * η * Real.tanh (2 * η * y))
      (4 * η ^ 2 * ((Real.cosh (2 * η * x))⁻¹) ^ 2) x := fun x =>
    ((hasDerivAt_tanh_lin η x).const_mul (2 * η)).congr_deriv (by ring)
  have hint : Integrable fun x : ℝ => 4 * η ^ 2 * ((Real.cosh (2 * η * x))⁻¹) ^ 2 := by
    refine ((integrable_inv_cosh_lin hη.ne').const_mul (4 * η ^ 2)).mono'
      (((continuous_inv_cosh_lin η).pow 2).const_mul _).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    have hc := Real.one_le_cosh (2 * η * x)
    have h0 : 0 ≤ (Real.cosh (2 * η * x))⁻¹ := inv_nonneg.mpr (by linarith)
    have h1 : (Real.cosh (2 * η * x))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc
    rw [Real.norm_of_nonneg (by positivity)]
    have : ((Real.cosh (2 * η * x))⁻¹) ^ 2 ≤ (Real.cosh (2 * η * x))⁻¹ := by nlinarith
    have hη2 : 0 ≤ 4 * η ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_left this hη2
  have hbot := (tendsto_tanh_atBot.comp (tendsto_lin_atBot hη)).const_mul (2 * η)
  have htop := (tendsto_tanh_atTop.comp (tendsto_lin_atTop hη)).const_mul (2 * η)
  rw [integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop]
  ring

theorem tendsto_ratio {η : ℝ} (hη : η ≠ 0) :
    Tendsto (fun k : ℝ => (k : ℂ) / (k + I * η)) atTop (𝓝 1) := by
  have hcob : Tendsto (fun k : ℝ => (k : ℂ) + I * η) atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (fun k => ?_) tendsto_id
    have := abs_re_le_norm ((k : ℂ) + I * η)
    simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, zero_mul, one_mul,
      sub_zero, add_zero] at this
    exact (le_abs_self k).trans this
  have h := (tendsto_const_nhds (x := (1 : ℂ))).sub
    ((tendsto_inv₀_cobounded.comp hcob).const_mul (I * η))
  rw [mul_zero, sub_zero] at h
  refine h.congr fun k => ?_
  have hk := add_I_mul_ne_zero hη k
  simp only [Function.comp_apply]
  field_simp
  ring

theorem tendsto_mul_scatA_sub_one {η : ℝ} (hη : η ≠ 0) :
    Tendsto (fun k : ℝ => (k : ℂ) * (scatA η k - 1)) atTop (𝓝 (-2 * I * η)) := by
  have h := (tendsto_ratio hη).const_mul (-2 * I * η)
  rw [mul_one] at h
  refine h.congr fun k => ?_
  have hk := add_I_mul_ne_zero hη k
  simp only [scatA]
  field_simp
  ring

theorem trace_identity {η : ℝ} (hη : 0 < η) {c₁ : ℂ}
    (hc : Tendsto (fun k : ℝ => (k : ℂ) * (scatA η k - 1)) atTop (𝓝 c₁)) :
    ((∫ x, normSq (solitonQ η x) : ℝ) : ℂ) = 2 * I * c₁ := by
  rw [tendsto_nhds_unique hc (tendsto_mul_scatA_sub_one hη.ne'), integral_normSq_solitonQ hη]
  push_cast
  linear_combination (4 * (η : ℂ)) * I_sq

theorem reconstruction {η : ℝ} (hη : η ≠ 0) (x : ℝ) :
    Tendsto (fun k : ℝ => -2 * I * k * (exp (I * k * x) * (jostM₂ η k x / (k + I * η))))
      atTop (𝓝 (solitonR η x)) := by
  have h := (tendsto_ratio hη).const_mul (2 * I ^ 2 * η * sechC η x)
  rw [mul_one, I_sq] at h
  have hr : solitonR η x = 2 * (-1) * η * sechC η x := by simp only [solitonR, solitonQ]; ring
  rw [hr]
  refine h.congr fun k => ?_
  simp only [jostM₂]
  rw [exp_mul_div_cancel (I * k) x]
  have hk := add_I_mul_ne_zero hη k
  field_simp
  ring_nf
  simp only [I_sq]
  ring

theorem solitonQ_eq (η x : ℝ) : solitonQ η x = ((2 * η / Real.cosh (2 * η * x) : ℝ) : ℂ) := by
  simp only [solitonQ, sechC]; push_cast; ring

theorem jumpMatrix_zero (k x : ℝ) : jumpMatrix 0 k x = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [jumpMatrix]

theorem reflection_soliton {η : ℝ} (hη : η ≠ 0) (k x : ℝ) :
    wronskian (conj (jostN₂ η k x / (k + I * η))) (-conj (jostN₁ η k x / (k + I * η)))
        (jostM₁ η k x / (k + I * η)) (jostM₂ η k x / (k + I * η)) / scatA η k = 0 ∧
      jumpMatrix 0 k x = 1 := by
  rw [jost_b_eq_zero hη, zero_div]
  exact ⟨rfl, jumpMatrix_zero k x⟩

end Soliton

/-- **Capstone (honest scope).** For the AKNS / Zakharov–Shabat system with focusing symmetry
`r = -q̄`: the Wronskian of any two solutions is constant and `|a|² + |b|² = 1` follows from the
Jost normalisations; the RH jump matrix has determinant `1` and a positive-definite quadratic
form; small-norm singular integral equations `μ = f + Kμ` with `‖K‖ < 1` are uniquely solvable by
the Neumann series. For the one-soliton `q = 2η sech(2ηx)`, `η > 0`: explicit Jost solutions for
every `ζ ∈ ℂ`, `a(ζ) = (ζ - iη)/(ζ + iη)`, `b ≡ 0` on `ℝ` (reflectionless, trivial jump), the
bound state at `ζ = iη` (`a(iη) = 0`, `m = -n`, square integrable), the first trace identity
`∫ |q|² = 2i · lim_{k → ∞} k (a(k) - 1) = 4η`, and the reconstruction
`r(x) = lim_{k → ∞} -2ik e^{ikx} φ₂(x, k)`. -/
theorem riemannHilbertAKNSInverseScattering1D {η : ℝ} (hη : 0 < η) :
    (∀ (q r : ℝ → ℂ) (ζ : ℂ) (u₁ u₂ v₁ v₂ : ℝ → ℂ), IsAKNSSolution q r ζ u₁ u₂ →
      IsAKNSSolution q r ζ v₁ v₂ → ∀ x y : ℝ,
        wronskian (u₁ x) (u₂ x) (v₁ x) (v₂ x) = wronskian (u₁ y) (u₂ y) (v₁ y) (v₂ y)) ∧
    (∀ (ρ : ℂ) (k x : ℝ), (jumpMatrix ρ k x).det = 1 ∧
      ∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ (jumpMatrix ρ k x *ᵥ v)).re) ∧
    (∀ ζ : ℂ, IsAKNSSolution (solitonQ η) (solitonR η) ζ (jostM₁ η ζ) (jostM₂ η ζ) ∧
      IsAKNSSolution (solitonQ η) (solitonR η) ζ (jostN₁ η ζ) (jostN₂ η ζ)) ∧
    (∀ (ζ : ℂ) (x : ℝ), ζ + I * η ≠ 0 →
      wronskian (jostM₁ η ζ x / (ζ + I * η)) (jostM₂ η ζ x / (ζ + I * η))
        (jostN₁ η ζ x / (ζ + I * η)) (jostN₂ η ζ x / (ζ + I * η)) = scatA η ζ) ∧
    (∀ k x : ℝ, normSq (scatA η k) = 1 ∧
      wronskian (conj (jostN₂ η k x / (k + I * η))) (-conj (jostN₁ η k x / (k + I * η)))
        (jostM₁ η k x / (k + I * η)) (jostM₂ η k x / (k + I * η)) = 0) ∧
    (scatA η (I * η) = 0 ∧
      (∀ x, jostM₁ η (I * η) x = -jostN₁ η (I * η) x ∧ jostM₂ η (I * η) x = -jostN₂ η (I * η) x) ∧
      Integrable fun x : ℝ => normSq (jostM₁ η (I * η) x) + normSq (jostM₂ η (I * η) x)) ∧
    (∫ x, normSq (solitonQ η x) = 4 * η ∧
      Tendsto (fun k : ℝ => (k : ℂ) * (scatA η k - 1)) atTop (𝓝 (-2 * I * η))) ∧
    (∀ x : ℝ, Tendsto (fun k : ℝ => -2 * I * k * (exp (I * k * x) * (jostM₂ η k x / (k + I * η))))
      atTop (𝓝 (solitonR η x))) :=
  ⟨fun _ _ _ _ _ _ _ hu hv x y => wronskian_const hu hv x y,
    fun ρ k x => ⟨det_jumpMatrix ρ k x, fun _ hv => jumpMatrix_quadForm_pos ρ k x hv⟩,
    fun ζ => ⟨jostM_isAKNSSolution η ζ, jostN_isAKNSSolution η ζ⟩,
    fun _ x hz => wronskian_jost_eq_scatA η hz x,
    fun k x => ⟨normSq_scatA hη.ne' k, jost_b_eq_zero hη.ne' k x⟩,
    ⟨scatA_boundState η, jostM_eq_neg_jostN_boundState η,
      integrable_normSq_jostM_boundState hη.ne'⟩,
    ⟨integral_normSq_solitonQ hη, tendsto_mul_scatA_sub_one hη.ne'⟩,
    fun x => reconstruction hη.ne' x⟩

end MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D
