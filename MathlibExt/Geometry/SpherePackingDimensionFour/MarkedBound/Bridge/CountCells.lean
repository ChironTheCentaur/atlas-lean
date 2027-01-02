/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

set_option autoImplicit false

/-!
# Trapezoid cells for a pair row with counts

The pole pair row of a file with counts of Lemma C.5 (b) is, after the counts are subtracted,
piecewise affine in the mark `u` with breaks on finitely many lines `u = σ x + τ`. Its bound is
proved on cells

`{x₁ ≤ x ≤ x₂, σ₁ x + τ₁ ≤ u ≤ σ₂ x + τ₂}`

on which the branch of every `min`/`max` in the counts is fixed. This file has the two facts
about such a cell that do not depend on the row:

* `lin_nonneg_trap`: an affine function of `(x, u)` that is `≥ 0` at the four corners is `≥ 0` on
  the cell (so a branch condition is checked at the corners);
* `le_of_trap_edges`: a function `P x + u Q x` that is `≤ L` on the two edges `u = σ_i x + τ_i`
  is `≤ L` on the cell (so the bound is two one-variable tests).
-/

namespace D4Packing.MarkedBridge.Cells

/-- An affine function of `x` that is `≥ 0` at both ends of `[x₁, x₂]` is `≥ 0` on it. -/
theorem affine_nonneg_Icc {α γ x1 x2 x : ℝ} (h1 : 0 ≤ α * x1 + γ) (h2 : 0 ≤ α * x2 + γ)
    (hx1 : x1 ≤ x) (hx2 : x ≤ x2) : 0 ≤ α * x + γ := by
  rcases eq_or_lt_of_le (hx1.trans hx2) with h | h
  · have : x = x1 := le_antisymm (h ▸ hx2) hx1
    rw [this]; exact h1
  · have hd : 0 < x2 - x1 := sub_pos.2 h
    have key : (x2 - x1) * (α * x + γ) = (x2 - x) * (α * x1 + γ) + (x - x1) * (α * x2 + γ) := by
      ring
    have : 0 ≤ (x2 - x1) * (α * x + γ) := by
      rw [key]
      exact add_nonneg (mul_nonneg (sub_nonneg.2 hx2) h1) (mul_nonneg (sub_nonneg.2 hx1) h2)
    exact (mul_nonneg_iff_of_pos_left hd).1 this

/-- **Corners suffice for an affine condition.** `f(x, u) = α x + β u + γ ≥ 0` at the four corners
of the cell `x₁ ≤ x ≤ x₂`, `σ₁ x + τ₁ ≤ u ≤ σ₂ x + τ₂` gives it on the cell. -/
theorem lin_nonneg_trap {α β γ x1 x2 s1 t1 s2 t2 : ℝ}
    (h11 : 0 ≤ α * x1 + β * (s1 * x1 + t1) + γ) (h21 : 0 ≤ α * x2 + β * (s1 * x2 + t1) + γ)
    (h12 : 0 ≤ α * x1 + β * (s2 * x1 + t2) + γ) (h22 : 0 ≤ α * x2 + β * (s2 * x2 + t2) + γ)
    {x u : ℝ} (hx1 : x1 ≤ x) (hx2 : x ≤ x2) (hu1 : s1 * x + t1 ≤ u) (hu2 : u ≤ s2 * x + t2) :
    0 ≤ α * x + β * u + γ := by
  have e1 : 0 ≤ (α + β * s1) * x + (β * t1 + γ) :=
    affine_nonneg_Icc (by linarith) (by linarith) hx1 hx2
  have e2 : 0 ≤ (α + β * s2) * x + (β * t2 + γ) :=
    affine_nonneg_Icc (by linarith) (by linarith) hx1 hx2
  set lo := s1 * x + t1
  set hi := s2 * x + t2
  have g1 : 0 ≤ α * x + β * lo + γ := by simp only [lo]; linarith
  have g2 : 0 ≤ α * x + β * hi + γ := by simp only [hi]; linarith
  rcases eq_or_lt_of_le (hu1.trans hu2) with h | h
  · have : u = lo := le_antisymm (h ▸ hu2) hu1
    rw [this]; exact g1
  · have hd : 0 < hi - lo := sub_pos.2 h
    have key : (hi - lo) * (α * x + β * u + γ) =
        (hi - u) * (α * x + β * lo + γ) + (u - lo) * (α * x + β * hi + γ) := by ring
    have hk : 0 ≤ (hi - lo) * (α * x + β * u + γ) := by
      rw [key]
      exact add_nonneg (mul_nonneg (sub_nonneg.2 hu2) g1) (mul_nonneg (sub_nonneg.2 hu1) g2)
    exact (mul_nonneg_iff_of_pos_left hd).1 hk

/-- **Two edges suffice for a function affine in `u`.** If `P x + u Q x ≤ L` on both edges
`u = σ_i x + τ_i` for `x ∈ [x₁, x₂]`, it holds on the cell. -/
theorem le_of_trap_edges {P Q : ℝ → ℝ} {L x1 x2 s1 t1 s2 t2 : ℝ}
    (h1 : ∀ x, x1 ≤ x → x ≤ x2 → P x + (s1 * x + t1) * Q x ≤ L)
    (h2 : ∀ x, x1 ≤ x → x ≤ x2 → P x + (s2 * x + t2) * Q x ≤ L)
    {x u : ℝ} (hx1 : x1 ≤ x) (hx2 : x ≤ x2) (hu1 : s1 * x + t1 ≤ u) (hu2 : u ≤ s2 * x + t2) :
    P x + u * Q x ≤ L := by
  set lo := s1 * x + t1
  set hi := s2 * x + t2
  have g1 := h1 x hx1 hx2
  have g2 := h2 x hx1 hx2
  rcases eq_or_lt_of_le (hu1.trans hu2) with h | h
  · have : u = lo := le_antisymm (h ▸ hu2) hu1
    rw [this]; exact g1
  · have hd : 0 < hi - lo := sub_pos.2 h
    have key : (hi - lo) * (L - (P x + u * Q x)) =
        (hi - u) * (L - (P x + lo * Q x)) + (u - lo) * (L - (P x + hi * Q x)) := by ring
    have hk : 0 ≤ (hi - lo) * (L - (P x + u * Q x)) := by
      rw [key]
      exact add_nonneg (mul_nonneg (sub_nonneg.2 hu2) (by linarith))
        (mul_nonneg (sub_nonneg.2 hu1) (by linarith))
    linarith [(mul_nonneg_iff_of_pos_left hd).1 hk]

end D4Packing.MarkedBridge.Cells
