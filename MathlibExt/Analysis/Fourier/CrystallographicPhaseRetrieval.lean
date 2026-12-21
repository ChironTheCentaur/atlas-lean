/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Crystallographic phase retrieval over `ℤ/Nℤ` (AH29)

Bendory–Edidin crystallographic phase retrieval on the cyclic group `ZMod N`: a periodic
signal is to be recovered, up to its unavoidable cyclic-shift symmetry, from translation-invariant
Fourier data. The power spectrum `|f̂|²` (the Patterson data) does not suffice; the bispectrum
`B_f(k₁, k₂) = f̂(k₁) f̂(k₂) f̂(-(k₁ + k₂))` does, provided `f̂` does not vanish.

## Conventions

* `dft f k = ∑ n, f n · e(-n k)` with `e = ZMod.stdAddChar`, `e(j) = exp(2πi j / N)`; this is
  Mathlib's `ZMod.dft` (`dft_eq_zmod_dft`). `idft F n = N⁻¹ ∑ k, F k · e(k n)`.
* `cyclicShift s f n = f (n - s)` and `reflect f n = f (-n)` (dihedral reflection).
* Real signals `f : ZMod N → ℝ` enter through `toComplex f`. For them `f̂(-k) = conj (f̂ k)`
  (`dft_toComplex_neg`), so `B_f(k₁, k₂) = f̂(k₁) f̂(k₂) conj (f̂(k₁ + k₂))`: on real signals the
  plain bispectrum coincides with the conjugate bispectrum used for complex signals. For general
  complex signals the plain bispectrum `f̂(k₁) f̂(k₂) f̂(-(k₁ + k₂))` is a different invariant, and
  the conjugate bispectrum determines `f` only up to a global phase and a cyclic shift; this file
  works in the real-valued, global-phase-free setting.

## Main results

* `idft_dft`, `dft_idft`, `dft_cyclicShift` (phase modulation `e(-s k)`), `dft_reflect`, and
  discrete Plancherel `plancherel : ∑ n, ‖f n‖² = N⁻¹ ∑ k, ‖f̂ k‖²`.
* Shift invariance `powerSpec_cyclicShift`, `bispectrum_cyclicShift`; dihedral behaviour for real
  signals `powerSpec_reflect` and `bispectrum_reflect` (`B_{reflect f} = conj ∘ B_f`).
* `exists_cyclicShift_of_bispectrum_eq` (**exact uniqueness**): real `f, g` with `f̂ k ≠ 0` for
  all `k` and `B_f = B_g` satisfy `g = cyclicShift s f` for some `s : ZMod N`.
* Quantitative stability. Let `c ≤ ‖f̂ k‖ ≤ M`, `‖B_f - B_g‖ ≤ ε` pointwise, `ε ≤ c³ / 8`.
  - `norm_dft_zero_sub_le`: `|f̂ 0 - ĝ 0| ≤ 4 ε / (3 c²)` (from `B(0, 0) = f̂(0)³`).
  - `abs_norm_dft_sub_le`: `| ‖ĝ k‖ - ‖f̂ k‖ | ≤ 3 M ε / c³` (from `B(k, -k) = |f̂ k|² f̂ 0`).
  - `exists_cyclicShift_sum_sq_le`: some `s : ZMod N` has
    `∑ n, ‖cyclicShift s f n - g n‖² ≤ 81 N⁴ M² / c⁶ · ε²`.
* `atoms7_counterexample`: the atom configuration `{0, 1, 3} ⊂ ℤ/7ℤ` and its mirror image have
  the same power spectrum, are not cyclic shifts of each other, and are separated by the
  bispectrum.

## Proof of stability

Put `u k = ĝ k / f̂ k`. Then `u (-k) = conj (u k)` and `‖u k₁ u k₂ u (-(k₁ + k₂)) - 1‖ ≤ δ` with
`δ = ε / c³` (`ratio_core`). From `(0, 0)` the real number `u 0` is within `δ` of `1`; from
`(k, -k)` each `‖u k‖` is within `3 δ` of `1`. The unit parts `p k = u k / ‖u k‖` satisfy
`p 0 = 1` and `‖p (k + 1) - p k · p 1‖ ≤ 2 δ`, so `‖p n - p 1 ^ n‖ ≤ 2 n δ`; going once around
the cycle gives `‖p 1 ^ N - 1‖ ≤ 2 N δ`. The nearest `N`-th root of unity `e(m)` to `p 1`
satisfies `‖p 1 - e(m)‖ ≤ 2 ‖p 1 ^ N - 1‖` (`exists_stdAddChar_near`, via `|sin y| ≥ 2|y|/π`), so
`p` is uniformly close to the character `k ↦ e(m k)`, which is the phase of the shift `s = -m`.
Plancherel converts the coefficientwise bound into the `ℓ²` bound.

## References

* T. Bendory, D. Edidin, *Toward a mathematical theory of the crystallographic phase retrieval
  problem*, SIAM J. Math. Data Sci. 2 (2020).
* T. Bendory, N. Boumal, C. Ma, Z. Zhao, A. Singer, *Bispectrum inversion with application to
  multireference alignment*, IEEE Trans. Signal Process. 66 (2018).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval

open ComplexConjugate
open scoped Real

/-! ### Signals, symmetries and the discrete Fourier transform -/

section Defs

variable {N : ℕ}

/-- Cyclic shift by `s`: `(cyclicShift s f) n = f (n - s)`. -/
def cyclicShift {α : Type*} (s : ZMod N) (f : ZMod N → α) : ZMod N → α := fun n => f (n - s)

/-- Dihedral reflection: `(reflect f) n = f (-n)`. -/
def reflect {α : Type*} (f : ZMod N → α) : ZMod N → α := fun n => f (-n)

/-- A real signal viewed as a complex signal. -/
noncomputable def toComplex (f : ZMod N → ℝ) : ZMod N → ℂ := fun n => (f n : ℂ)

/-- Unit part `z / ‖z‖` of a complex number (`0` for `z = 0`). -/
noncomputable def unitPart (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

end Defs

variable {N : ℕ} [NeZero N]

/-- Discrete Fourier transform `f̂ k = ∑ n, f n · e(-n k)`, `e = ZMod.stdAddChar`. -/
noncomputable def dft (f : ZMod N → ℂ) (k : ZMod N) : ℂ :=
  ∑ n : ZMod N, f n * ZMod.stdAddChar (-(n * k))

/-- Inverse discrete Fourier transform `F̌ n = N⁻¹ ∑ k, F k · e(k n)`. -/
noncomputable def idft (F : ZMod N → ℂ) (n : ZMod N) : ℂ :=
  (N : ℂ)⁻¹ * ∑ k : ZMod N, F k * ZMod.stdAddChar (k * n)

/-- Power spectrum `‖f̂ k‖²` (Fourier transform of the periodic autocorrelation). -/
noncomputable def powerSpec (f : ZMod N → ℂ) (k : ZMod N) : ℝ := ‖dft f k‖ ^ 2

/-- Bispectrum `B_f(k₁, k₂) = f̂(k₁) f̂(k₂) f̂(-(k₁ + k₂))`. -/
noncomputable def bispectrum (f : ZMod N → ℂ) (k₁ k₂ : ZMod N) : ℂ :=
  dft f k₁ * dft f k₂ * dft f (-(k₁ + k₂))

/-- The transform `dft` is Mathlib's `ZMod.dft`. -/
theorem dft_eq_zmod_dft (f : ZMod N → ℂ) : dft f = ZMod.dft f := by
  funext k
  rw [ZMod.dft_apply]
  exact Finset.sum_congr rfl fun n _ => by rw [smul_eq_mul, mul_comm]

/-- The transform `idft` is Mathlib's inverse `ZMod.dft.symm`. -/
theorem idft_eq_zmod_invDFT (F : ZMod N → ℂ) : idft F = ZMod.dft.symm F := by
  funext n
  rw [ZMod.invDFT_apply, smul_eq_mul, idft]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [smul_eq_mul, mul_comm]

/-- Fourier inversion. -/
theorem idft_dft (f : ZMod N → ℂ) : idft (dft f) = f := by
  rw [idft_eq_zmod_invDFT, dft_eq_zmod_dft]
  exact LinearEquiv.symm_apply_apply _ f

/-- Fourier inversion, other direction. -/
theorem dft_idft (F : ZMod N → ℂ) : dft (idft F) = F := by
  rw [idft_eq_zmod_invDFT, dft_eq_zmod_dft]
  exact LinearEquiv.apply_symm_apply _ F

/-- The discrete Fourier transform is injective. -/
theorem dft_injective : Function.Injective (dft : (ZMod N → ℂ) → ZMod N → ℂ) :=
  fun f g h => by rw [← idft_dft f, ← idft_dft g, h]

/-- Linearity: `dft (f - g) = dft f - dft g`. -/
theorem dft_sub (f g : ZMod N → ℂ) (k : ZMod N) : dft (f - g) k = dft f k - dft g k := by
  simp only [dft, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Shift theorem: a cyclic shift multiplies `f̂ k` by the phase `e(-s k)`. -/
theorem dft_cyclicShift (s : ZMod N) (f : ZMod N → ℂ) (k : ZMod N) :
    dft (cyclicShift s f) k = ZMod.stdAddChar (-(s * k)) * dft f k := by
  simp only [dft, cyclicShift, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight s) _ _ fun n => ?_
  simp only [Equiv.subRight_apply]
  rw [mul_left_comm, ← AddChar.map_add_eq_mul, show -(s * k) + -((n - s) * k) = -(n * k) by ring]

/-- Reflection theorem: `dft (reflect f) k = dft f (-k)`. -/
theorem dft_reflect (f : ZMod N → ℂ) (k : ZMod N) : dft (reflect f) k = dft f (-k) := by
  simp only [dft, reflect]
  refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun n => ?_
  simp only [Equiv.neg_apply]
  rw [neg_mul_neg]

/-- Complex conjugate of a Fourier coefficient. -/
theorem conj_dft (f : ZMod N → ℂ) (k : ZMod N) :
    conj (dft f k) = ∑ n : ZMod N, conj (f n) * ZMod.stdAddChar (n * k) := by
  simp only [dft, map_sum, map_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← AddChar.map_neg_eq_conj, neg_neg]

/-- Plancherel identity, complex form: `∑ k, f̂ k · conj (f̂ k) = N ∑ n, f n · conj (f n)`. -/
theorem sum_dft_mul_conj (f : ZMod N → ℂ) :
    ∑ k : ZMod N, dft f k * conj (dft f k) = N * ∑ n : ZMod N, f n * conj (f n) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hinv : ∀ n, ∑ k : ZMod N, dft f k * ZMod.stdAddChar (k * n) = N * f n := by
    intro n
    have h := congrFun (idft_dft f) n
    rw [idft] at h
    rw [← h, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  calc ∑ k : ZMod N, dft f k * conj (dft f k)
      = ∑ k : ZMod N, ∑ n : ZMod N, dft f k * ZMod.stdAddChar (n * k) * conj (f n) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [conj_dft, Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by ring
    _ = ∑ n : ZMod N, (∑ k : ZMod N, dft f k * ZMod.stdAddChar (k * n)) * conj (f n) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by rw [mul_comm n k]
    _ = N * ∑ n : ZMod N, f n * conj (f n) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by rw [hinv]; ring

/-- **Discrete Plancherel**: `∑ n, ‖f n‖² = N⁻¹ ∑ k, ‖f̂ k‖²`. -/
theorem plancherel (f : ZMod N → ℂ) :
    ∑ n : ZMod N, ‖f n‖ ^ 2 = (N : ℝ)⁻¹ * ∑ k : ZMod N, ‖dft f k‖ ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h := sum_dft_mul_conj f
  simp only [Complex.mul_conj'] at h
  have h' : ∑ k : ZMod N, ‖dft f k‖ ^ 2 = (N : ℝ) * ∑ n : ZMod N, ‖f n‖ ^ 2 := by
    exact_mod_cast h
  rw [h', ← mul_assoc, inv_mul_cancel₀ hN, one_mul]

/-! ### Shift invariants and the dihedral reflection -/

/-- The power spectrum is invariant under cyclic shifts. -/
theorem powerSpec_cyclicShift (s : ZMod N) (f : ZMod N → ℂ) (k : ZMod N) :
    powerSpec (cyclicShift s f) k = powerSpec f k := by
  simp only [powerSpec, dft_cyclicShift, norm_mul, AddChar.norm_apply, one_mul]

/-- The bispectrum is invariant under cyclic shifts: the three phases cancel. -/
theorem bispectrum_cyclicShift (s : ZMod N) (f : ZMod N → ℂ) (k₁ k₂ : ZMod N) :
    bispectrum (cyclicShift s f) k₁ k₂ = bispectrum f k₁ k₂ := by
  simp only [bispectrum, dft_cyclicShift]
  have h : ZMod.stdAddChar (-(s * k₁)) * ZMod.stdAddChar (-(s * k₂)) *
      ZMod.stdAddChar (-(s * -(k₁ + k₂))) = (1 : ℂ) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
      show -(s * k₁) + -(s * k₂) + -(s * -(k₁ + k₂)) = 0 by ring, AddChar.map_zero_eq_one]
  linear_combination (dft f k₁ * dft f k₂ * dft f (-(k₁ + k₂))) * h

/-- Hermitian symmetry of real signals: `f̂ (-k) = conj (f̂ k)`. -/
theorem dft_toComplex_neg (f : ZMod N → ℝ) (k : ZMod N) :
    dft (toComplex f) (-k) = conj (dft (toComplex f) k) := by
  rw [conj_dft, dft]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [toComplex, Complex.conj_ofReal, mul_neg, neg_neg]

/-- The zero coefficient of a real signal is the real number `∑ n, f n`. -/
theorem dft_toComplex_zero (f : ZMod N → ℝ) :
    dft (toComplex f) 0 = ((∑ n : ZMod N, f n : ℝ) : ℂ) := by
  simp [dft, toComplex]

/-- For real signals reflection preserves the power spectrum. -/
theorem powerSpec_reflect (f : ZMod N → ℝ) (k : ZMod N) :
    powerSpec (toComplex (reflect f)) k = powerSpec (toComplex f) k := by
  have h : toComplex (reflect f) = reflect (toComplex f) := rfl
  simp only [powerSpec, h, dft_reflect, dft_toComplex_neg, Complex.norm_conj]

/-- For real signals reflection conjugates the bispectrum: `B_{reflect f} = star ∘ B_f`. -/
theorem bispectrum_reflect (f : ZMod N → ℝ) (k₁ k₂ : ZMod N) :
    bispectrum (toComplex (reflect f)) k₁ k₂ = conj (bispectrum (toComplex f) k₁ k₂) := by
  have h : toComplex (reflect f) = reflect (toComplex f) := rfl
  simp only [bispectrum, h, dft_reflect, neg_neg, dft_toComplex_neg, map_mul, Complex.conj_conj]

/-- `B_f(0, 0) = f̂(0)³`. -/
theorem bispectrum_zero_zero (f : ZMod N → ℂ) : bispectrum f 0 0 = dft f 0 ^ 3 := by
  simp only [bispectrum, add_zero, neg_zero]
  ring

/-- For real signals `B_f(k, -k) = ‖f̂ k‖² f̂ 0`. -/
theorem bispectrum_neg_toComplex (f : ZMod N → ℝ) (k : ZMod N) :
    bispectrum (toComplex f) k (-k) =
      (‖dft (toComplex f) k‖ : ℂ) ^ 2 * dft (toComplex f) 0 := by
  rw [bispectrum, add_neg_cancel, neg_zero, dft_toComplex_neg, Complex.mul_conj']

/-! ### Roots of unity and approximate characters -/

/-- `‖aⁿ - bⁿ‖ ≤ n ‖a - b‖` on the closed unit disc. -/
theorem norm_pow_sub_pow_le {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ n * ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by ring
    rw [h]
    calc ‖a * (a ^ n - b ^ n) + (a - b) * b ^ n‖
        ≤ ‖a‖ * ‖a ^ n - b ^ n‖ + ‖a - b‖ * ‖b‖ ^ n := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_pow]
      _ ≤ 1 * (n * ‖a - b‖) + ‖a - b‖ * 1 := by
          refine add_le_add (mul_le_mul ha ih (norm_nonneg _) zero_le_one) ?_
          exact mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hb) (norm_nonneg _)
      _ = (n + 1 : ℕ) * ‖a - b‖ := by push_cast; ring

/-- **Nearest root of unity.** A unit complex number `z` lies within `2 ‖z ^ N - 1‖` of some
`N`-th root of unity `e(m)`, namely the one nearest to `z`. -/
theorem exists_stdAddChar_near {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ m : ZMod N, ‖z - ZMod.stdAddChar m‖ ≤ 2 * ‖z ^ N - 1‖ := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  obtain ⟨θ, hz'⟩ : ∃ θ : ℝ, Complex.exp (θ * Complex.I) = z := by
    refine ⟨Complex.arg z, ?_⟩
    have h := Complex.norm_mul_exp_arg_mul_I z
    rwa [hz, Complex.ofReal_one, one_mul] at h
  obtain ⟨m, hround⟩ : ∃ m : ℤ, |(N : ℝ) * θ / (2 * π) - m| ≤ 1 / 2 :=
    ⟨round ((N : ℝ) * θ / (2 * π)), abs_sub_round _⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = θ - 2 * π * m / N := ⟨_, rfl⟩
  have hNφ' : (N : ℝ) * φ = N * θ - 2 * π * m := by
    rw [hφ, mul_sub, mul_div_assoc', mul_div_cancel_left₀ _ hN0]
  have hNφ : (N : ℝ) * φ = 2 * π * ((N : ℝ) * θ / (2 * π) - m) := by
    rw [hNφ', mul_sub, mul_div_assoc', mul_div_cancel_left₀ _ (by positivity : (2 * π : ℝ) ≠ 0)]
  have hNφ_le : |(N : ℝ) * φ| ≤ π := by
    rw [hNφ, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    nlinarith [Real.pi_pos]
  refine ⟨(m : ZMod N), ?_⟩
  have hω : (ZMod.stdAddChar (m : ZMod N) : ℂ) =
      Complex.exp (((2 * π * m / N : ℝ) : ℂ) * Complex.I) := by
    rw [ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  have hsplit : z - (ZMod.stdAddChar (m : ZMod N) : ℂ) =
      Complex.exp (((2 * π * m / N : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * φ) - 1) := by
    have hθ : (θ : ℂ) * Complex.I =
        ((2 * π * m / N : ℝ) : ℂ) * Complex.I + Complex.I * φ := by
      rw [hφ]
      push_cast
      ring
    rw [hω, ← hz', hθ, Complex.exp_add]
    ring
  have hpow : z ^ N - 1 = Complex.exp (Complex.I * ((N * φ : ℝ) : ℂ)) - 1 := by
    rw [← hz', ← Complex.exp_nat_mul]
    have h : (N : ℂ) * (θ * Complex.I) =
        Complex.I * ((N * φ : ℝ) : ℂ) + m * (2 * π * Complex.I) := by
      rw [hNφ']
      push_cast
      ring
    rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hsin_lb : ∀ y : ℝ, |y| ≤ π → |y| / 4 ≤ |Real.sin (y / 2)| := by
    have h2 : ∀ t : ℝ, 0 ≤ t → t ≤ π → t / 4 ≤ Real.sin (t / 2) := by
      intro t ht0 ht1
      have hs := Real.mul_le_sin (x := t / 2) (by linarith) (by linarith)
      have hπ : 1 / 2 ≤ 2 / π := by
        rw [le_div_iff₀ Real.pi_pos]
        linarith [Real.pi_le_four]
      linarith [mul_le_mul_of_nonneg_right hπ (by linarith : (0 : ℝ) ≤ t / 2)]
    intro y hy
    rcases le_total 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0] at hy ⊢
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
      exact h2 y hy0 hy
    · rw [abs_of_nonpos hy0] at hy ⊢
      have hs : Real.sin (y / 2) = -Real.sin (-y / 2) := by
        rw [neg_div, Real.sin_neg, neg_neg]
      rw [hs, abs_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
      exact h2 (-y) (by linarith) hy
  have hmain : |φ| ≤ 2 * ‖z ^ N - 1‖ := by
    have h1 : |φ| ≤ |(N : ℝ) * φ| := by
      rw [abs_mul, abs_of_pos hNpos]
      exact le_mul_of_one_le_left (abs_nonneg φ) hN1
    have h3 := hsin_lb ((N : ℝ) * φ) hNφ_le
    have h4 : ‖z ^ N - 1‖ = 2 * |Real.sin ((N : ℝ) * φ / 2)| := by
      rw [hpow, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
    linarith
  rw [hsplit, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  calc ‖Complex.exp (Complex.I * φ) - 1‖ ≤ ‖φ‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = |φ| := Real.norm_eq_abs φ
    _ ≤ 2 * ‖z ^ N - 1‖ := hmain

/-- **Stability of approximate unit characters on `ℤ/Nℤ`.** If `p` takes unit values, `p 0 = 1`
and `‖p (k + 1) - p k · p 1‖ ≤ η`, then `p` is within `3 N² η` of the exact character
`k ↦ e(-s k)` for some `s`. -/
theorem exists_stdAddChar_near_of_approx {p : ZMod N → ℂ} {η : ℝ}
    (hnorm : ∀ k, ‖p k‖ = 1) (h0 : p 0 = 1)
    (hstep : ∀ k, ‖p (k + 1) - p k * p 1‖ ≤ η) :
    ∃ s : ZMod N, ∀ k, ‖p k - ZMod.stdAddChar (-(s * k))‖ ≤ 3 * N ^ 2 * η := by
  have hη : 0 ≤ η := (norm_nonneg _).trans (hstep 0)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hind : ∀ n : ℕ, ‖p (n : ZMod N) - p 1 ^ n‖ ≤ n * η := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      have h : p ((n + 1 : ℕ) : ZMod N) - p 1 ^ (n + 1) =
          (p ((n : ZMod N) + 1) - p (n : ZMod N) * p 1) + (p (n : ZMod N) - p 1 ^ n) * p 1 := by
        push_cast
        ring
      rw [h]
      calc _ ≤ ‖p ((n : ZMod N) + 1) - p (n : ZMod N) * p 1‖ +
            ‖p (n : ZMod N) - p 1 ^ n‖ * ‖p 1‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul]
        _ ≤ η + n * η := by
            rw [hnorm, mul_one]
            exact add_le_add (hstep _) ih
        _ = (n + 1 : ℕ) * η := by push_cast; ring
  have hN : ‖p 1 ^ N - 1‖ ≤ N * η := by
    have h := hind N
    rwa [ZMod.natCast_self, h0, norm_sub_rev] at h
  obtain ⟨m, hm⟩ := exists_stdAddChar_near (N := N) (hnorm 1)
  have hm' : ‖p 1 - ZMod.stdAddChar m‖ ≤ 2 * (N * η) := by linarith
  refine ⟨-m, fun k => ?_⟩
  have hk : (k.val : ZMod N) = k := ZMod.natCast_zmod_val k
  have hkN : (k.val : ℝ) ≤ N := by exact_mod_cast (ZMod.val_lt k).le
  have hχ : (ZMod.stdAddChar (-(-m * k)) : ℂ) = ZMod.stdAddChar m ^ k.val := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, hk, neg_mul, neg_neg, mul_comm m k]
  have hω : ‖(ZMod.stdAddChar m : ℂ)‖ = 1 := AddChar.norm_apply _ _
  have e1 := hind k.val
  rw [hk] at e1
  have e2 := norm_pow_sub_pow_le (hnorm 1).le hω.le k.val
  rw [hχ]
  calc ‖p k - ZMod.stdAddChar m ^ k.val‖
      ≤ ‖p k - p 1 ^ k.val‖ + ‖p 1 ^ k.val - ZMod.stdAddChar m ^ k.val‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ k.val * η + k.val * (2 * (N * η)) :=
        add_le_add e1 (e2.trans (mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg _)))
    _ ≤ 3 * N ^ 2 * η := by
        have a1 := mul_le_mul_of_nonneg_right hkN hη
        have a2 := mul_le_mul_of_nonneg_right hkN (by positivity : (0 : ℝ) ≤ 2 * (N * η))
        have a3 := mul_le_mul_of_nonneg_right hN1 (by positivity : (0 : ℝ) ≤ N * η)
        nlinarith

/-- `unitPart` is multiplicative. -/
theorem unitPart_mul (z w : ℂ) : unitPart (z * w) = unitPart z * unitPart w := by
  simp only [unitPart, norm_mul, Complex.ofReal_mul]
  rw [mul_div_mul_comm]

/-- `unitPart` commutes with conjugation. -/
theorem unitPart_conj (z : ℂ) : unitPart (conj z) = conj (unitPart z) := by
  simp only [unitPart, Complex.norm_conj, map_div₀, Complex.conj_ofReal]

/-- `unitPart z` is a unit vector for `z ≠ 0`. -/
theorem norm_unitPart {z : ℂ} (hz : z ≠ 0) : ‖unitPart z‖ = 1 := by
  rw [unitPart, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hz)]

/-- Normalising to the unit circle at most doubles the distance to `1`. -/
theorem norm_unitPart_sub_one_le {z : ℂ} (hz : z ≠ 0) : ‖unitPart z - 1‖ ≤ 2 * ‖z - 1‖ := by
  have hz' : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have h0 : unitPart z - z = unitPart z * ((1 - ‖z‖ : ℝ) : ℂ) := by
    rw [unitPart]
    push_cast
    rw [mul_sub, mul_one, div_mul_cancel₀ z hz']
  have h1 : ‖unitPart z - z‖ = |1 - ‖z‖| := by
    rw [h0, norm_mul, norm_unitPart hz, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 : |1 - ‖z‖| ≤ ‖z - 1‖ := by
    have := abs_norm_sub_norm_le z 1
    rwa [norm_one, abs_sub_comm] at this
  calc ‖unitPart z - 1‖ = ‖(unitPart z - z) + (z - 1)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖unitPart z - z‖ + ‖z - 1‖ := norm_add_le _ _
    _ ≤ 2 * ‖z - 1‖ := by rw [h1]; linarith

/-- **Core estimate.** Let `u : ZMod N → ℂ` satisfy `u (-k) = conj (u k)` and
`‖u k₁ · u k₂ · u (-(k₁ + k₂)) - 1‖ ≤ δ ≤ 1/8`. Then `|‖u k‖ - 1| ≤ 3 δ` for every `k`, and
`u` is within `9 N² δ` of the character `k ↦ e(-s k)` for some `s : ZMod N`. -/
theorem ratio_core {u : ZMod N → ℂ} {δ : ℝ} (hδ : δ ≤ 1 / 8)
    (hconj : ∀ k, u (-k) = conj (u k))
    (hB : ∀ k₁ k₂, ‖u k₁ * u k₂ * u (-(k₁ + k₂)) - 1‖ ≤ δ) :
    (∀ k, |‖u k‖ - 1| ≤ 3 * δ) ∧
      ∃ s : ZMod N, ∀ k, ‖u k - ZMod.stdAddChar (-(s * k))‖ ≤ 9 * N ^ 2 * δ := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hB 0 0)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have h0c : conj (u 0) = u 0 := by rw [← hconj 0, neg_zero]
  obtain ⟨a, hu0⟩ := Complex.conj_eq_iff_real.mp h0c
  have hcube : |a ^ 3 - 1| ≤ δ := by
    have h := hB 0 0
    rw [add_zero, neg_zero, hu0] at h
    have e : (a : ℂ) * a * a - 1 = ((a ^ 3 - 1 : ℝ) : ℂ) := by push_cast; ring
    rwa [e, Complex.norm_real, Real.norm_eq_abs] at h
  have ha0 : 0 < a := by
    have h3 : 7 / 8 ≤ a ^ 3 := by linarith [(abs_le.mp hcube).1]
    by_contra hneg
    nlinarith [sq_nonneg a, not_lt.mp hneg]
  have ha1 : |a - 1| ≤ δ := by
    have hpos : (0 : ℝ) < a ^ 2 + a + 1 := by nlinarith [sq_nonneg a]
    have hfac : |a ^ 3 - 1| = |a - 1| * (a ^ 2 + a + 1) := by
      rw [show a ^ 3 - 1 = (a - 1) * (a ^ 2 + a + 1) by ring, abs_mul, abs_of_pos hpos]
    have : |a - 1| ≤ |a - 1| * (a ^ 2 + a + 1) :=
      le_mul_of_one_le_right (abs_nonneg _) (by nlinarith [sq_nonneg a])
    linarith
  have hmag : ∀ k, |‖u k‖ ^ 2 * a - 1| ≤ δ := by
    intro k
    have h := hB k (-k)
    rw [add_neg_cancel, neg_zero, hconj k, hu0, Complex.mul_conj'] at h
    have e : (‖u k‖ : ℂ) ^ 2 * a - 1 = ((‖u k‖ ^ 2 * a - 1 : ℝ) : ℂ) := by push_cast; ring
    rwa [e, Complex.norm_real, Real.norm_eq_abs] at h
  have hrbd : ∀ k, ‖u k‖ ^ 2 ≤ 2 ∧ |‖u k‖ ^ 2 - 1| ≤ 3 * δ := by
    intro k
    have h := abs_le.mp (hmag k)
    have h1 := abs_le.mp ha1
    have hr0 : 0 ≤ ‖u k‖ ^ 2 := by positivity
    have e1 : ‖u k‖ ^ 2 * (7 / 8) ≤ ‖u k‖ ^ 2 * a :=
      mul_le_mul_of_nonneg_left (by linarith) hr0
    have hr2 : ‖u k‖ ^ 2 ≤ 2 := by linarith
    have e2 : |‖u k‖ ^ 2 * (a - 1)| ≤ 2 * δ := by
      rw [abs_mul, abs_of_nonneg hr0]
      exact mul_le_mul hr2 ha1 (abs_nonneg _) (by norm_num)
    have h2 := abs_le.mp e2
    refine ⟨hr2, abs_le.mpr ⟨?_, ?_⟩⟩ <;> nlinarith
  have hnorm1 : ∀ k, |‖u k‖ - 1| ≤ 3 * δ := by
    intro k
    have h := (hrbd k).2
    have hfac : |‖u k‖ ^ 2 - 1| = |‖u k‖ - 1| * (‖u k‖ + 1) := by
      rw [show ‖u k‖ ^ 2 - 1 = (‖u k‖ - 1) * (‖u k‖ + 1) by ring, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < ‖u k‖ + 1)]
    have : |‖u k‖ - 1| ≤ |‖u k‖ - 1| * (‖u k‖ + 1) :=
      le_mul_of_one_le_right (abs_nonneg _) (by linarith [norm_nonneg (u k)])
    linarith
  have hne : ∀ k, u k ≠ 0 := by
    intro k hk
    have h := (abs_le.mp (hmag k)).1
    rw [hk, norm_zero] at h
    linarith
  obtain ⟨p, hp⟩ : ∃ p : ZMod N → ℂ, p = fun k => unitPart (u k) := ⟨_, rfl⟩
  have hpn : ∀ k, ‖p k‖ = 1 := fun k => by rw [hp]; exact norm_unitPart (hne k)
  have hp0 : p 0 = 1 := by
    simp only [hp, unitPart, hu0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
    exact div_self (Complex.ofReal_ne_zero.mpr ha0.ne')
  have hstep : ∀ k, ‖p (k + 1) - p k * p 1‖ ≤ 2 * δ := by
    intro k
    have hW1 := hB k 1
    have hW0 : u k * u 1 * u (-(k + 1)) ≠ 0 := by
      intro h0
      rw [h0, zero_sub, norm_neg, norm_one] at hW1
      linarith
    have hpW : p k * p 1 * conj (p (k + 1)) = unitPart (u k * u 1 * u (-(k + 1))) := by
      rw [hconj, unitPart_mul, unitPart_mul, unitPart_conj, hp]
    have hq : conj (p (k + 1)) * p (k + 1) = 1 := by
      rw [Complex.conj_mul', hpn, Complex.ofReal_one, one_pow]
    have hdiff : p k * p 1 - p (k + 1) = (p k * p 1 * conj (p (k + 1)) - 1) * p (k + 1) := by
      linear_combination (-(p k * p 1)) * hq
    rw [norm_sub_rev, hdiff, norm_mul, hpn, mul_one, hpW]
    exact (norm_unitPart_sub_one_le hW0).trans (by linarith)
  obtain ⟨s, hs⟩ := exists_stdAddChar_near_of_approx hpn hp0 hstep
  refine ⟨hnorm1, s, fun k => ?_⟩
  have h' : (‖u k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne k))
  have hu : u k = p k * (‖u k‖ : ℂ) := by
    simp only [hp, unitPart]
    exact (div_mul_cancel₀ (u k) h').symm
  have hup : u k - p k = ((‖u k‖ - 1 : ℝ) : ℂ) * p k := by
    push_cast
    linear_combination hu
  have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1
  calc ‖u k - ZMod.stdAddChar (-(s * k))‖
      ≤ ‖u k - p k‖ + ‖p k - ZMod.stdAddChar (-(s * k))‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 3 * δ + 3 * N ^ 2 * (2 * δ) := by
        refine add_le_add ?_ (hs k)
        rw [hup, norm_mul, hpn, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact hnorm1 k
    _ ≤ 9 * N ^ 2 * δ := by nlinarith [mul_le_mul_of_nonneg_right hN2 hδ0]

/-! ### Stability and uniqueness for real signals -/

/-- From `|a³ - b³| ≤ ε` and `c ≤ |a|` (`c > 0`): `|a - b| ≤ 4 ε / (3 c²)`. -/
theorem abs_sub_le_of_abs_cube_sub_le {a b c ε : ℝ} (hc : 0 < c) (ha : c ≤ |a|)
    (h : |a ^ 3 - b ^ 3| ≤ ε) : |a - b| ≤ 4 * ε / (3 * c ^ 2) := by
  have hca : c ^ 2 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ hc.le ha 2
    rwa [sq_abs] at this
  have hq : 3 / 4 * c ^ 2 ≤ a ^ 2 + a * b + b ^ 2 := by nlinarith [sq_nonneg (b + a / 2)]
  have hfac : |a ^ 3 - b ^ 3| = |a - b| * (a ^ 2 + a * b + b ^ 2) := by
    rw [show a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) by ring, abs_mul,
      abs_of_nonneg (le_trans (by positivity) hq)]
  rw [le_div_iff₀ (mul_pos three_pos (pow_pos hc 2))]
  have hmul := mul_le_mul_of_nonneg_left hq (abs_nonneg (a - b))
  linarith

/-- **Recovering `f̂ 0`.** For real signals, `B(0, 0) = f̂(0)³` and `c ≤ |f̂ 0|` give
`‖f̂ 0 - ĝ 0‖ ≤ 4 ε / (3 c²)` whenever `‖B_f(0, 0) - B_g(0, 0)‖ ≤ ε`. -/
theorem norm_dft_zero_sub_le {f g : ZMod N → ℝ} {c ε : ℝ} (hc : 0 < c)
    (hlow : c ≤ ‖dft (toComplex f) 0‖)
    (hB : ‖bispectrum (toComplex f) 0 0 - bispectrum (toComplex g) 0 0‖ ≤ ε) :
    ‖dft (toComplex f) 0 - dft (toComplex g) 0‖ ≤ 4 * ε / (3 * c ^ 2) := by
  rw [bispectrum_zero_zero, bispectrum_zero_zero, dft_toComplex_zero, dft_toComplex_zero,
    ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at hB
  rw [dft_toComplex_zero, Complex.norm_real, Real.norm_eq_abs] at hlow
  rw [dft_toComplex_zero, dft_toComplex_zero, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  exact abs_sub_le_of_abs_cube_sub_le hc hlow hB

/-- The Fourier ratio `ĝ / f̂` of two real signals with close bispectra satisfies the hypotheses
of `ratio_core` with `δ = ε / c³`. -/
theorem exists_unit_ratio {f g : ZMod N → ℝ} {c ε : ℝ} (hc : 0 < c)
    (hlow : ∀ k, c ≤ ‖dft (toComplex f) k‖)
    (hB : ∀ k₁ k₂, ‖bispectrum (toComplex f) k₁ k₂ - bispectrum (toComplex g) k₁ k₂‖ ≤ ε)
    (hε : ε ≤ c ^ 3 / 8) :
    (∀ k, |‖dft (toComplex g) k / dft (toComplex f) k‖ - 1| ≤ 3 * (ε / c ^ 3)) ∧
      ∃ s : ZMod N, ∀ k, ‖dft (toComplex g) k / dft (toComplex f) k -
        ZMod.stdAddChar (-(s * k))‖ ≤ 9 * N ^ 2 * (ε / c ^ 3) := by
  have hF : ∀ k, dft (toComplex f) k ≠ 0 := fun k h => by
    have := hlow k
    rw [h, norm_zero] at this
    linarith
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hB 0 0)
  have hc3 : 0 < c ^ 3 := pow_pos hc 3
  have h1 : ε / c ^ 3 ≤ 1 / 8 := by
    rw [div_le_iff₀ hc3]
    linarith
  have h2 : ∀ k, dft (toComplex g) (-k) / dft (toComplex f) (-k) =
      conj (dft (toComplex g) k / dft (toComplex f) k) := by
    intro k
    rw [dft_toComplex_neg, dft_toComplex_neg, map_div₀]
  have h3 : ∀ k₁ k₂, ‖dft (toComplex g) k₁ / dft (toComplex f) k₁ *
      (dft (toComplex g) k₂ / dft (toComplex f) k₂) *
      (dft (toComplex g) (-(k₁ + k₂)) / dft (toComplex f) (-(k₁ + k₂))) - 1‖ ≤ ε / c ^ 3 := by
    intro k₁ k₂
    have hP : 0 < ‖bispectrum (toComplex f) k₁ k₂‖ := by
      rw [norm_pos_iff, bispectrum]
      exact mul_ne_zero (mul_ne_zero (hF _) (hF _)) (hF _)
    have hPc : c ^ 3 ≤ ‖bispectrum (toComplex f) k₁ k₂‖ := by
      rw [bispectrum, norm_mul, norm_mul, pow_three, ← mul_assoc]
      exact mul_le_mul (mul_le_mul (hlow _) (hlow _) hc.le (norm_nonneg _)) (hlow _) hc.le
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have heq : dft (toComplex g) k₁ / dft (toComplex f) k₁ *
        (dft (toComplex g) k₂ / dft (toComplex f) k₂) *
        (dft (toComplex g) (-(k₁ + k₂)) / dft (toComplex f) (-(k₁ + k₂))) - 1 =
        -(bispectrum (toComplex f) k₁ k₂ - bispectrum (toComplex g) k₁ k₂) /
          bispectrum (toComplex f) k₁ k₂ := by
      have e1 := hF k₁
      have e2 := hF k₂
      have e3 := hF (-(k₁ + k₂))
      rw [bispectrum, bispectrum]
      field_simp
      ring
    rw [heq, norm_div, norm_neg, div_le_div_iff₀ hP hc3]
    exact mul_le_mul (hB k₁ k₂) hPc hc3.le hε0
  exact ratio_core (N := N) (u := fun k => dft (toComplex g) k / dft (toComplex f) k)
    (δ := ε / c ^ 3) h1 h2 h3

/-- **Recovering the Fourier magnitudes.** `| ‖ĝ k‖ - ‖f̂ k‖ | ≤ 3 M ε / c³`. -/
theorem abs_norm_dft_sub_le {f g : ZMod N → ℝ} {c M ε : ℝ} (hc : 0 < c)
    (hlow : ∀ k, c ≤ ‖dft (toComplex f) k‖) (hup : ∀ k, ‖dft (toComplex f) k‖ ≤ M)
    (hB : ∀ k₁ k₂, ‖bispectrum (toComplex f) k₁ k₂ - bispectrum (toComplex g) k₁ k₂‖ ≤ ε)
    (hε : ε ≤ c ^ 3 / 8) (k : ZMod N) :
    |‖dft (toComplex g) k‖ - ‖dft (toComplex f) k‖| ≤ 3 * M / c ^ 3 * ε := by
  obtain ⟨h1, -⟩ := exists_unit_ratio hc hlow hB hε
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hB 0 0)
  have hFk : 0 < ‖dft (toComplex f) k‖ := hc.trans_le (hlow k)
  have hk := h1 k
  rw [norm_div] at hk
  have e : ‖dft (toComplex g) k‖ - ‖dft (toComplex f) k‖ =
      (‖dft (toComplex g) k‖ / ‖dft (toComplex f) k‖ - 1) * ‖dft (toComplex f) k‖ := by
    rw [sub_mul, div_mul_cancel₀ _ hFk.ne', one_mul]
  rw [e, abs_mul, abs_of_pos hFk]
  calc _ ≤ 3 * (ε / c ^ 3) * M :=
        mul_le_mul hk (hup k) hFk.le (mul_nonneg (by norm_num) (div_nonneg hε0 (pow_pos hc 3).le))
    _ = 3 * M / c ^ 3 * ε := by ring

/-- **Quantitative stability of crystallographic phase retrieval.** Let `f, g` be real signals on
`ℤ/Nℤ` with `c ≤ ‖f̂ k‖ ≤ M` for all `k`, and bispectra within `ε ≤ c³ / 8` of each other at
every frequency pair. Then some cyclic shift of `f` is within `ℓ²` distance
`9 N² M ε / c³` of `g`: `∑ n, ‖f (n - s) - g n‖² ≤ 81 N⁴ M² / c⁶ · ε²`. -/
theorem exists_cyclicShift_sum_sq_le {f g : ZMod N → ℝ} {c M ε : ℝ} (hc : 0 < c)
    (hlow : ∀ k, c ≤ ‖dft (toComplex f) k‖) (hup : ∀ k, ‖dft (toComplex f) k‖ ≤ M)
    (hB : ∀ k₁ k₂, ‖bispectrum (toComplex f) k₁ k₂ - bispectrum (toComplex g) k₁ k₂‖ ≤ ε)
    (hε : ε ≤ c ^ 3 / 8) :
    ∃ s : ZMod N, ∑ n : ZMod N, ‖cyclicShift s f n - g n‖ ^ 2 ≤
      81 * (N : ℝ) ^ 4 * M ^ 2 / c ^ 6 * ε ^ 2 := by
  obtain ⟨-, s, hs⟩ := exists_unit_ratio hc hlow hB hε
  refine ⟨s, ?_⟩
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hB 0 0)
  have hF : ∀ k, dft (toComplex f) k ≠ 0 := fun k h => by
    have := hlow k
    rw [h, norm_zero] at this
    linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 9 * N ^ 2 * (ε / c ^ 3) * M := ⟨_, rfl⟩
  have hk : ∀ k, ‖dft (cyclicShift s (toComplex f) - toComplex g) k‖ ≤ K := by
    intro k
    rw [dft_sub, dft_cyclicShift, hK]
    have e : ZMod.stdAddChar (-(s * k)) * dft (toComplex f) k - dft (toComplex g) k =
        -((dft (toComplex g) k / dft (toComplex f) k - ZMod.stdAddChar (-(s * k))) *
          dft (toComplex f) k) := by
      rw [sub_mul, div_mul_cancel₀ _ (hF k)]
      ring
    rw [e, norm_neg, norm_mul]
    exact mul_le_mul (hs k) (hup k) (norm_nonneg _)
      (mul_nonneg (by positivity) (div_nonneg hε0 (pow_pos hc 3).le))
  have hreal : ∑ n : ZMod N, ‖cyclicShift s f n - g n‖ ^ 2 =
      ∑ n : ZMod N, ‖(cyclicShift s (toComplex f) - toComplex g) n‖ ^ 2 := by
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [cyclicShift, toComplex, Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real]
  rw [hreal, plancherel]
  calc (N : ℝ)⁻¹ * ∑ k : ZMod N, ‖dft (cyclicShift s (toComplex f) - toComplex g) k‖ ^ 2
      ≤ (N : ℝ)⁻¹ * ∑ _k : ZMod N, K ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
        exact pow_le_pow_left₀ (norm_nonneg _) (hk k) 2
    _ = K ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hN0, one_mul]
    _ = 81 * (N : ℝ) ^ 4 * M ^ 2 / c ^ 6 * ε ^ 2 := by
        rw [hK]
        ring

/-- **Exact uniqueness up to cyclic shift.** Two real signals on `ℤ/Nℤ` with the same bispectrum,
the first having no vanishing Fourier coefficient, differ by a cyclic shift. -/
theorem exists_cyclicShift_of_bispectrum_eq {f g : ZMod N → ℝ}
    (hF : ∀ k, dft (toComplex f) k ≠ 0)
    (hB : ∀ k₁ k₂, bispectrum (toComplex f) k₁ k₂ = bispectrum (toComplex g) k₁ k₂) :
    ∃ s : ZMod N, ∀ n, g n = cyclicShift s f n := by
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ,
      c = Finset.univ.inf' Finset.univ_nonempty (fun k => ‖dft (toComplex f) k‖) := ⟨_, rfl⟩
  have hc : 0 < c := by
    rw [hcdef]
    exact (Finset.lt_inf'_iff _).2 fun k _ => norm_pos_iff.2 (hF k)
  have hlow : ∀ k, c ≤ ‖dft (toComplex f) k‖ := fun k => by
    rw [hcdef]
    exact Finset.inf'_le _ (Finset.mem_univ k)
  have hup : ∀ k, ‖dft (toComplex f) k‖ ≤ ∑ j : ZMod N, ‖dft (toComplex f) j‖ := fun k =>
    Finset.single_le_sum (fun j _ => norm_nonneg (dft (toComplex f) j)) (Finset.mem_univ k)
  have hB0 : ∀ k₁ k₂,
      ‖bispectrum (toComplex f) k₁ k₂ - bispectrum (toComplex g) k₁ k₂‖ ≤ 0 := fun k₁ k₂ => by
    rw [hB, sub_self, norm_zero]
  obtain ⟨s, hs⟩ := exists_cyclicShift_sum_sq_le hc hlow hup hB0
    (div_nonneg (pow_pos hc 3).le (by norm_num))
  refine ⟨s, fun n => ?_⟩
  have hs0 : ∑ n : ZMod N, ‖cyclicShift s f n - g n‖ ^ 2 = 0 :=
    le_antisymm (by simpa using hs) (Finset.sum_nonneg fun _ _ => by positivity)
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).1 hs0 n
    (Finset.mem_univ n)
  rw [pow_eq_zero_iff two_ne_zero, norm_eq_zero, sub_eq_zero] at h
  exact h.symm

/-! ### Explicit counterexample: homometric mirror images in `ℤ/7ℤ` -/

/-- Atom sites `{0, 1, 3} ⊂ ℤ/7ℤ` (gaps `1, 2, 4`; a perfect difference set). -/
def atomSites : Finset (ZMod 7) := {0, 1, 3}

/-- The unit-weight atom configuration supported on `atomSites`. -/
noncomputable def atoms7 (n : ZMod 7) : ℝ := if n ∈ atomSites then 1 else 0

/-- The mirror image `-atomSites = {0, 4, 6}` is not a translate of `atomSites`. -/
theorem atomSites_not_translate :
    ∀ s : ZMod 7, ∃ n : ZMod 7, ¬((-n ∈ atomSites) ↔ (n - s ∈ atomSites)) := by
  decide

/-- Fourier coefficients of `atoms7`: `1 + a + a³` with `a = e(-k)` a `7`-th root of unity. -/
theorem dft_atoms7 (k : ZMod 7) :
    dft (toComplex atoms7) k = 1 + ZMod.stdAddChar (-k) + ZMod.stdAddChar (-k) ^ 3 := by
  have h : ∀ n, toComplex atoms7 n * ZMod.stdAddChar (-(n * k)) =
      if n ∈ atomSites then (ZMod.stdAddChar (-(n * k)) : ℂ) else 0 := by
    intro n
    simp only [toComplex, atoms7]
    split_ifs <;> simp
  have e3 : (3 : ℕ) • (-k) = -(3 * k) := by
    rw [nsmul_eq_mul]
    push_cast
    ring
  simp only [dft, h, Finset.sum_ite_mem, Finset.univ_inter]
  rw [atomSites, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [zero_mul, neg_zero, AddChar.map_zero_eq_one, one_mul]
  rw [← AddChar.map_nsmul_eq_pow, e3]
  ring

/-- No Fourier coefficient of `atoms7` vanishes: `1 + a + a³` and `a⁷ - 1` are coprime. -/
theorem dft_atoms7_ne_zero (k : ZMod 7) : dft (toComplex atoms7) k ≠ 0 := by
  have h7 : (ZMod.stdAddChar (-k) : ℂ) ^ 7 = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  rw [dft_atoms7]
  generalize (ZMod.stdAddChar (-k) : ℂ) = a at h7 ⊢
  intro h
  have h6 : (6 : ℂ) = 0 := by
    linear_combination (2 - a - a ^ 2 - a ^ 3 + 2 * a ^ 4 - a ^ 5 + 2 * a ^ 6) * h +
      (-4 + a - 2 * a ^ 2) * h7
  norm_num at h6

/-- The mirror image of `atoms7` is not a cyclic shift of `atoms7`. -/
theorem reflect_atoms7_ne_cyclicShift (s : ZMod 7) : reflect atoms7 ≠ cyclicShift s atoms7 := by
  intro h
  obtain ⟨n, hn⟩ := atomSites_not_translate s
  have hv := congrFun h n
  simp only [reflect, cyclicShift, atoms7] at hv
  split_ifs at hv <;> simp_all

/-- **Power spectrum fails, bispectrum separates.** The configuration `atoms7` on `ℤ/7ℤ` and its
mirror image `reflect atoms7` have identical power spectra, lie in different cyclic-shift
orbits, and have different bispectra. -/
theorem atoms7_counterexample :
    (∀ k, powerSpec (toComplex atoms7) k = powerSpec (toComplex (reflect atoms7)) k) ∧
      (∀ s : ZMod 7, reflect atoms7 ≠ cyclicShift s atoms7) ∧
      ∃ k₁ k₂ : ZMod 7, bispectrum (toComplex atoms7) k₁ k₂ ≠
        bispectrum (toComplex (reflect atoms7)) k₁ k₂ := by
  refine ⟨fun k => (powerSpec_reflect atoms7 k).symm, reflect_atoms7_ne_cyclicShift, ?_⟩
  by_contra h
  simp only [not_exists, ne_eq, not_not] at h
  obtain ⟨s, hs⟩ := exists_cyclicShift_of_bispectrum_eq dft_atoms7_ne_zero h
  exact reflect_atoms7_ne_cyclicShift s (funext hs)

end MathlibExt.Analysis.Fourier.CrystallographicPhaseRetrieval
