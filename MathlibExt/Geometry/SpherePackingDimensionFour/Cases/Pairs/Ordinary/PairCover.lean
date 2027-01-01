/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.RadialChecks

/-!
# One-variable sign tests on a cover of `[0, 1]`

The pair charts of a marked certificate are polynomials in one variable `t ∈ [0, 1]`. Their sign
test needs no Gram tensor: cut `[0, 1]` into consecutive intervals `[u/d, (u + w)/d]` with a
common denominator `d` and test each piece with `oneOK` (exact Bernstein coefficients of the
pullback to `[0, 1]`, `Reduction/RadialChecks.lean`).

* `coverOK Q d N u ws`: the pieces start at `u` and have the widths `ws`, all positive, and `oneOK`
  accepts `Q` on each (degree bound `N`).
* `nonneg_of_coverOK`: then `0 ≤ Q` on `[u/d, (u + Σ ws)/d]`.
* `nonneg01_of_cover`: with `u = 0` and `Σ ws = d`, `0 ≤ Q` on `[0, 1]`.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.Ordinary

open PackedBernstein D4Packing.Reduction

/-- The kernel's test that `Q ≥ 0` on consecutive pieces `[u/d, (u + w)/d]`, `w` running over
`ws` (at least one piece), each piece's test of degree `N`. -/
def coverOK (Q : List ℤ) (d : ℤ) (N : ℕ) : ℤ → List ℤ → Bool
  | _, [] => false
  | u, [w] => decide (0 < w) && oneOK Q ([u, w], d, N)
  | u, w :: w' :: ws => decide (0 < w) && oneOK Q ([u, w], d, N) && coverOK Q d N (u + w) (w' :: ws)

theorem nonneg_of_coverOK {Q : List ℤ} {d : ℤ} {N : ℕ} :
    ∀ (ws : List ℤ) (u : ℤ), coverOK Q d N u ws = true → ∀ x : ℝ,
      (u : ℝ) / d ≤ x → x ≤ ((u + ws.sum : ℤ) : ℝ) / d → 0 ≤ IPoly.ev Q x
  | [], u, h, _, _, _ => by simp [coverOK] at h
  | [w], u, h, x, h1, h2 => by
    simp only [coverOK, Bool.and_eq_true, decide_eq_true_eq] at h
    refine oneOK_spec h.2 ⟨?_, ?_⟩
    · simpa [Axis.lo] using h1
    · simpa [Axis.hi] using h2
  | w :: w' :: ws, u, h, x, h1, h2 => by
    simp only [coverOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨_, hone⟩, hrest⟩ := h
    by_cases hx : x ≤ ((u + w : ℤ) : ℝ) / d
    · refine oneOK_spec hone ⟨?_, ?_⟩
      · simpa [Axis.lo] using h1
      · simpa [Axis.hi] using hx
    · push Not at hx
      refine nonneg_of_coverOK (w' :: ws) (u + w) hrest x hx.le ?_
      simpa [List.sum_cons, add_assoc] using h2

/-- **A one-variable test on `[0, 1]`.** Pieces from `0` with widths summing to `d`. -/
theorem nonneg01_of_cover {Q : List ℤ} {d : ℤ} (hd : 0 < d) {N : ℕ} {ws : List ℤ}
    (hsum : ws.sum = d) (h : coverOK Q d N 0 ws = true) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ IPoly.ev Q x := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  refine nonneg_of_coverOK ws 0 h x (by simpa using hx.1) ?_
  rw [zero_add, hsum, div_self hdR.ne']
  exact hx.2

end D4Packing.CasePairs.Ordinary
