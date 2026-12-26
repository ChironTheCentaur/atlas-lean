/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.KerrKNonVacuity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.KerrKNonVacuity3D`

Axiom guards for rung R5 of `kerr-k`, and non-vacuity on a Legendre interval: `k² = 7` is not in
`ℤ + ½`, so Theorem K's `kerrNonVacuousK` does not reach it, but `KGap √7` holds.
-/

open MeasureTheory Set Real
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
open MathlibExt.Analysis.Scattering.KerrMaxwellForward3D

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.kerrNonVacuousKk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kerrNonVacuousKk

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.kerrStabThmKk_hyp_nonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kerrStabThmKk_hyp_nonempty

/-- `k² = 7` is not a half-integer. -/
example : ¬ ∃ m : ℤ, (√7) ^ 2 = m + 1 / 2 := by
  rintro ⟨m, hm⟩
  rw [Real.sq_sqrt (by norm_num)] at hm
  have h : (2 * m : ℝ) = 13 := by linarith
  have h' : (2 * m : ℤ) = 13 := by exact_mod_cast h
  omega

/-- `7` is not a sum of three squares (mod 8). -/
lemma not_three_sq_seven (a b c : ℤ) : a ^ 2 + b ^ 2 + c ^ 2 ≠ 7 := by
  intro h
  have h8 : (a ^ 2 + b ^ 2 + c ^ 2) % 8 = 7 := by rw [h]; rfl
  have hs : ∀ x : ℤ, x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
    intro x
    have : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨
        x % 8 = 6 ∨ x % 8 = 7 := by omega
    rcases this with h | h | h | h | h | h | h | h <;> simp [pow_two, Int.mul_emod, h]
  rcases hs a with ha | ha | ha <;> rcases hs b with hb | hb | hb <;>
    rcases hs c with hc | hc | hc <;> omega

/-- `KGap √7`: the Legendre interval around `m = 7` is admissible for Theorem K_k. -/
lemma kGap_sqrt_seven : KGap (√7) := by
  intro n
  rw [Real.sq_sqrt (by norm_num)]
  have hne : (n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 ≠ 7 := not_three_sq_seven _ _ _
  have hs : sqn n = (((n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 : ℤ) : ℝ) := by
    simp [sqn, Fin.sum_univ_three]
  rw [hs]
  rcases lt_or_gt_of_ne hne with h | h
  · have : (n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 ≤ 6 := by omega
    have : (((n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 : ℤ) : ℝ) ≤ 6 := by exact_mod_cast this
    rw [abs_of_neg (by linarith)]; linarith
  · have : 8 ≤ (n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 := by omega
    have : (8 : ℝ) ≤ (((n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 : ℤ) : ℝ) := by exact_mod_cast this
    rw [abs_of_pos (by linarith)]; linarith

/-- Non-vacuity at `k = √7`, outside `k² ∈ ℤ + ½`. -/
example {a M r₁ : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (hM : 0 < M) (hr₁ : 0 < r₁) :
    ∃ ρ₀ r₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ r₁ ∧ 0 < r₀ ∧ r₀ ≤ r₁ ∧ ∀ δ : ℝ, 0 < δ →
      ∃ q q' : R3 → ℝ, KClass a M q ∧ KClass a M q' ∧ q ≠ q' ∧ KDataClose (√7) ρ₀ r₀ δ q q' := by
  obtain ⟨ρ₀, r₀, h1, h2, h3, h4, h⟩ := kerrNonVacuousKk a ha ha2 M hM r₁ hr₁
  exact ⟨ρ₀, r₀, h1, h2, h3, h4, h _ (by positivity) kGap_sqrt_seven⟩
