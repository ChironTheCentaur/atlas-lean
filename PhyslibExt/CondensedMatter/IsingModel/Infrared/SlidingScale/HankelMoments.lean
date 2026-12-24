/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.Measure.UnitIntervalMoments
public import Mathlib.Algebra.Polynomial.Eval.Degree
import MathlibExt.MeasureTheory.Measure.UnitIntervalMomentRepresentation

/-!
# Bounded sequences with two positive Hankel forms are moment sequences on `[0, 1]`

Let `f : ℕ → ℝ` be bounded with `∑ c_i c_j f (i + j) ≥ 0` and `∑ c_i c_j f (i + j + 1) ≥ 0` for all
finite real sequences `c`. Then `f n = ∫ x ^ n dμ` for a finite measure `μ` on `[0, 1]`
(`exists_measure_of_hankel`).

In reflection positive lattice models `f n` is a sum of the two-point function over the hyperplane
at height `n`; the two forms are positive by reflection in site and in bond planes. This is the
one-dimensional spectral representation of the transfer matrix, obtained without constructing the
transfer matrix.

Proof. Let `L` be the linear form on polynomials with `L (X ^ n) = f n`. For a polynomial `q` the
sequence `m ↦ L (X ^ m q ^ 2)` is nonnegative, convex and bounded, hence nonincreasing. So
`L (X ^ a (1 - X) ^ b) ≥ 0` for all `a`, `b`, and the claim is Hausdorff's moment theorem.
-/

@[expose] public section

namespace StatMech.Ising.Infrared.SlidingScale

open Polynomial Finset MeasureTheory unitInterval

/-- The Hankel form of `f` is nonnegative: `∑_{i, j < N} c_i c_j f (i + j) ≥ 0`. -/
def HankelNonneg (f : ℕ → ℝ) : Prop :=
  ∀ (N : ℕ) (c : ℕ → ℝ), 0 ≤ ∑ i ∈ range N, ∑ j ∈ range N, c i * c j * f (i + j)

/-- A convex sequence bounded above is nonincreasing at the first step. -/
lemma one_le_zero_of_convex_bdd {g : ℕ → ℝ} {C : ℝ} (hb : ∀ n, g n ≤ C)
    (hc : ∀ n, 0 ≤ g n - 2 * g (n + 1) + g (n + 2)) : g 1 ≤ g 0 := by
  by_contra! h
  have hstep : ∀ n, g 1 - g 0 ≤ g (n + 1) - g n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => have := hc n; linarith
  have hlin : ∀ n : ℕ, g 0 + n * (g 1 - g 0) ≤ g n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => have := hstep n; push_cast; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((C - g 0) / (g 1 - g 0))
  rw [div_lt_iff₀ (by linarith)] at hn
  linarith [hlin n, hb n]

/-- The linear form on polynomials with `X ^ n ↦ f n`. -/
noncomputable def momentForm (f : ℕ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  Polynomial.lsum fun n => f n • LinearMap.id

lemma momentForm_apply (f : ℕ → ℝ) (p : ℝ[X]) :
    momentForm f p = p.sum fun n a => a * f n := by
  simp [momentForm, Polynomial.lsum_apply, mul_comm]

lemma momentForm_monomial (f : ℕ → ℝ) (n : ℕ) (a : ℝ) :
    momentForm f (monomial n a) = a * f n := by
  rw [momentForm_apply, sum_monomial_index _ _ (by simp)]

lemma momentForm_X_pow (f : ℕ → ℝ) (n : ℕ) : momentForm f (X ^ n) = f n := by
  rw [X_pow_eq_monomial, momentForm_monomial, one_mul]

lemma momentForm_X_pow_mul (f : ℕ → ℝ) (m : ℕ) (p : ℝ[X]) :
    momentForm f (X ^ m * p) = momentForm (fun n => f (n + m)) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq]
  | monomial n a =>
    rw [X_pow_mul_monomial, momentForm_monomial, momentForm_monomial]

lemma momentForm_mul_self {f : ℕ → ℝ} (hf : HankelNonneg f) (p : ℝ[X]) :
    0 ≤ momentForm f (p * p) := by
  have hp := p.as_sum_range
  have : momentForm f (p * p) = ∑ i ∈ range (p.natDegree + 1), ∑ j ∈ range (p.natDegree + 1),
      p.coeff i * p.coeff j * f (i + j) := by
    conv_lhs => rw [hp, sum_mul_sum]
    simp only [map_sum, monomial_mul_monomial, momentForm_monomial]
  rw [this]
  exact hf _ _

lemma abs_momentForm_le {f : ℕ → ℝ} {C : ℝ} (hb : ∀ n, |f n| ≤ C) (p : ℝ[X]) :
    |momentForm f p| ≤ p.sum fun _ a => |a| * C := by
  rw [momentForm_apply, Polynomial.sum, Polynomial.sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb n) (abs_nonneg _)

/-- `L (X ^ m q ^ 2) ≥ 0`. -/
lemma momentForm_X_pow_mul_sq {f : ℕ → ℝ} (h0 : HankelNonneg f)
    (h1 : HankelNonneg fun n => f (n + 1)) (m : ℕ) (q : ℝ[X]) :
    0 ≤ momentForm f (X ^ m * (q * q)) := by
  obtain ⟨k, rfl | rfl⟩ := m.even_or_odd'
  · have : (X : ℝ[X]) ^ (2 * k) * (q * q) = (X ^ k * q) * (X ^ k * q) := by ring
    rw [this]
    exact momentForm_mul_self h0 _
  · have : (X : ℝ[X]) ^ (2 * k + 1) * (q * q) = X ^ 1 * ((X ^ k * q) * (X ^ k * q)) := by ring
    rw [this, momentForm_X_pow_mul]
    exact momentForm_mul_self h1 _

/-- `L (X ^ a (1 - X) ^ b) ≥ 0`. -/
lemma momentForm_bernstein_nonneg {f : ℕ → ℝ} {C : ℝ} (hb : ∀ n, |f n| ≤ C) (h0 : HankelNonneg f)
    (h1 : HankelNonneg fun n => f (n + 1)) (a b : ℕ) :
    0 ≤ momentForm f (X ^ a * (1 - X) ^ b) := by
  obtain ⟨k, rfl | rfl⟩ := b.even_or_odd'
  · have : (X : ℝ[X]) ^ a * (1 - X) ^ (2 * k) = X ^ a * ((1 - X) ^ k * (1 - X) ^ k) := by ring
    rw [this]
    exact momentForm_X_pow_mul_sq h0 h1 _ _
  · set q : ℝ[X] := (1 - X) ^ k with hq
    let g : ℕ → ℝ := fun m => momentForm f (X ^ (a + m) * (q * q))
    have hbd : ∀ m, g m ≤ (q * q).sum fun _ x => |x| * C := fun m => by
      simp only [g]
      rw [momentForm_X_pow_mul]
      exact (le_abs_self _).trans (abs_momentForm_le (fun n => hb _) _)
    have hconv : ∀ m, 0 ≤ g m - 2 * g (m + 1) + g (m + 2) := fun m => by
      have h := momentForm_X_pow_mul_sq h0 h1 (a + m) ((1 - X) * q)
      have e : (X : ℝ[X]) ^ (a + m) * ((1 - X) * q * ((1 - X) * q)) =
          X ^ (a + m) * (q * q) - (2 : ℝ) • (X ^ (a + (m + 1)) * (q * q)) +
            X ^ (a + (m + 2)) * (q * q) := by
        rw [two_smul]; ring
      rw [e, map_add, map_sub, map_smul, smul_eq_mul] at h
      exact h
    have h := one_le_zero_of_convex_bdd hbd hconv
    have e : (X : ℝ[X]) ^ a * (1 - X) ^ (2 * k + 1) =
        X ^ (a + 0) * (q * q) - X ^ (a + 1) * (q * q) := by rw [hq]; ring
    rw [e, map_sub]
    exact sub_nonneg.mpr h

open MathlibExt.Biology.PopulationGenetics.Coalescent in
/-- **Moment representation.** A bounded sequence with nonnegative Hankel forms `f (i + j)` and
`f (i + j + 1)` is the moment sequence of a finite measure on `[0, 1]`. -/
theorem exists_measure_of_hankel {f : ℕ → ℝ} {C : ℝ} (hb : ∀ n, |f n| ≤ C)
    (h0 : HankelNonneg f) (h1 : HankelNonneg fun n => f (n + 1)) :
    ∃ μ : Measure I, IsFiniteMeasure μ ∧ ∀ n, f n = ∫ x, (x : ℝ) ^ n ∂μ := by
  let w : ℕ → ℕ → ℝ := fun a b => momentForm f (X ^ a * (1 - X) ^ b)
  have hw : ∀ a b, w a b = w a (b + 1) + w (a + 1) b := fun a b => by
    simp only [w]
    rw [← map_add]
    congr 1; ring
  obtain ⟨μ, hμ, hr⟩ :=
    LambdaCoalescentWanted.exists_measure_of_consistent
      (fun b k => w (k - 2) (b - k)) (fun b k _ _ => momentForm_bernstein_nonneg hb h0 h1 _ _)
      (fun b k hk hkb => by
        rw [hw, show b + 1 - k = b - k + 1 by omega, show k + 1 - 2 = k - 2 + 1 by omega,
          show b + 1 - (k + 1) = b - k by omega])
  refine ⟨μ, hμ, fun n => ?_⟩
  have := hr (n + 2) (n + 2) (by omega) le_rfl
  simpa [w, unitIntervalMoment, momentForm_X_pow] using this

end StatMech.Ising.Infrared.SlidingScale
