/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Polynomial.BernsteinSubdivision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# De Casteljau steps rounded down

The de Casteljau recurrence at a dyadic parameter `t = p / 2^q` (`0 ≤ p ≤ 2^q`) on integers,
every step rounded down: `deCasteljauFloor p q c (n+1)` is
`⌊((2^q − p) · deCasteljauFloor p q c n + p · deCasteljauFloor p q (c ∘ succ) n) / 2^q⌋`.
Each step has nonnegative weights, so rounding down keeps a lower bound: if the integers `c j`
are below real numbers `d j` (scaled by the same `S > 0`), then the rounded value is below
`deCasteljau (p/2^q) d n` (`deCasteljauFloor_le`). Integer lower bounds therefore survive any
number of halvings (`p = 1`, `q = 1`) and cuts, with the integers kept small.

A common offset `β` commutes with every step (`deCasteljauFloor_add_const`), so signed values can
be stored as `value + β ≥ 0`, as natural numbers in the lanes of `Nat.ofLanes`.
-/

@[expose] public section

namespace bernsteinPolynomial

/-- The de Casteljau recurrence on integers at `t = p / 2^q`, each step rounded down. -/
def deCasteljauFloor (p q : ℕ) (c : ℕ → ℤ) : ℕ → ℤ
  | 0 => c 0
  | n + 1 => ((2 ^ q - p : ℤ) * deCasteljauFloor p q c n +
      p * deCasteljauFloor p q (fun j => c (j + 1)) n) / 2 ^ q

/-- **Rounding down keeps a lower bound.** If `c j ≤ S · d j` for `j ≤ n`, with `S ≥ 0` and
`p ≤ 2^q`, then the rounded recurrence is at most `S` times the real one at `t = p / 2^q`. -/
theorem deCasteljauFloor_le {p q : ℕ} (hp : p ≤ 2 ^ q) {S : ℝ} (hS : 0 ≤ S) :
    ∀ (n : ℕ) {c : ℕ → ℤ} {d : ℕ → ℝ}, (∀ j ≤ n, (c j : ℝ) ≤ S * d j) →
      (deCasteljauFloor p q c n : ℝ) ≤ S * deCasteljau ((p : ℝ) / 2 ^ q) d n
  | 0, c, d, h => h 0 le_rfl
  | n + 1, c, d, h => by
    have h0 := deCasteljauFloor_le hp hS n (c := c) (d := d) (fun j hj => h j (by omega))
    have h1 := deCasteljauFloor_le hp hS n (c := fun j => c (j + 1)) (d := fun j => d (j + 1))
      (fun j hj => h (j + 1) (by omega))
    have hQ : (0 : ℝ) < 2 ^ q := by positivity
    have hpR : (p : ℝ) ≤ 2 ^ q := by exact_mod_cast hp
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    set X := deCasteljauFloor p q c n
    set Y := deCasteljauFloor p q (fun j => c (j + 1)) n
    have hfl : ((((2 ^ q - p : ℤ) * X + p * Y) / 2 ^ q : ℤ) : ℝ) * 2 ^ q ≤
        (((2 ^ q - p : ℤ) * X + p * Y : ℤ) : ℝ) := by
      have := Int.ediv_mul_le ((2 ^ q - p : ℤ) * X + p * Y) (by positivity : (2 : ℤ) ^ q ≠ 0)
      exact_mod_cast this
    simp only [deCasteljauFloor, deCasteljau]
    rw [← mul_le_mul_iff_of_pos_right hQ]
    refine hfl.trans ?_
    push_cast
    have e : S * ((1 - (p : ℝ) / 2 ^ q) * deCasteljau ((p : ℝ) / 2 ^ q) d n +
        (p : ℝ) / 2 ^ q * deCasteljau ((p : ℝ) / 2 ^ q) (fun j => d (j + 1)) n) * 2 ^ q =
        (2 ^ q - p) * (S * deCasteljau ((p : ℝ) / 2 ^ q) d n) +
          p * (S * deCasteljau ((p : ℝ) / 2 ^ q) (fun j => d (j + 1)) n) := by
      field_simp
    rw [e]
    exact add_le_add (mul_le_mul_of_nonneg_left h0 (by linarith))
      (mul_le_mul_of_nonneg_left h1 hp0)

/-- A common offset commutes with every rounded step. -/
theorem deCasteljauFloor_add_const {p q : ℕ} (hp : p ≤ 2 ^ q) (β : ℤ) :
    ∀ (n : ℕ) (c : ℕ → ℤ),
      deCasteljauFloor p q (fun j => c j + β) n = deCasteljauFloor p q c n + β
  | 0, c => rfl
  | n + 1, c => by
    simp only [deCasteljauFloor]
    rw [deCasteljauFloor_add_const hp β n c,
      deCasteljauFloor_add_const hp β n (fun j => c (j + 1))]
    have e : (2 ^ q - p : ℤ) * (deCasteljauFloor p q c n + β) +
        p * (deCasteljauFloor p q (fun j => c (j + 1)) n + β) =
        ((2 ^ q - p : ℤ) * deCasteljauFloor p q c n +
          p * deCasteljauFloor p q (fun j => c (j + 1)) n) + β * 2 ^ q := by ring
    rw [e, Int.add_mul_ediv_right _ _ (by positivity : (2 : ℤ) ^ q ≠ 0)]

/-- At `t = 1/2` (`p = 1`, `q = 1`) one step is the floor of the average. -/
theorem deCasteljauFloor_half_succ (c : ℕ → ℤ) (n : ℕ) :
    deCasteljauFloor 1 1 c (n + 1) =
      (deCasteljauFloor 1 1 c n + deCasteljauFloor 1 1 (fun j => c (j + 1)) n) / 2 := by
  simp [deCasteljauFloor]

end bernsteinPolynomial
