/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.IntegralTest

/-!
# Splitting the integral test of Jaswal's scalar inequality into leaf boxes

Source: M. Jaswal, *The sphere packing problem in dimension 4* (2026), doi:10.5281/zenodo.25255648,
Appendix A.5, and its Lean package (doi:10.5281/zenodo.25255650), field `scalar` of
`Hypotheses.CertificateChecks`, which is `Ineq25Check`, that is `ineq25Test 42 = true`.

`ineq25Test` runs the subdivision `boxesC` of `[0, 1]²` in one closed computation, which is too
large to check by `decide +kernel` in one go. This file cuts it into one check per box of the
subdivision tree. A `BoxTree` is the shape of a subdivision; `BoxTree.Passes` says that each leaf
box passes the test (`boxMissedC … = some 0`), that each inner box fails at some pair of indices
without failing at a corner (`boxMissedC … = some (k + 1)`) and has depth below `12`, and that each
tensor has rows of the right length. The tensor of a box is the root tensor halved along the path
from the root (`splitT`), so a leaf check names only its path.

* `BoxTree.boxesC_eq_some`: a tree that passes, with enough fuel, makes `boxesC` succeed, with its
  number of leaves and its depth.
* `ineq25Test_of_passes`: `convertOK` and a passing tree of depth at most `12` from the root box
  give `ineq25Test N = true`; for `N = 42` this is the field `scalar` (`ineq25Check_of_passes`).

The per-leaf checks for `N = 42` are not in this file: see the pull request for the measured cost.
-/

@[expose] public section

namespace D4Packing.Scalar.Dep

/-- The shape of a subdivision of a box: a leaf, or a box halved into two subtrees (the left half
first). -/
inductive BoxTree where
  /-- A box that is not subdivided. -/
  | leaf : BoxTree
  /-- A box halved into its left and right halves. -/
  | node : BoxTree → BoxTree → BoxTree
  deriving DecidableEq, Repr

namespace BoxTree

/-- The number of leaves. -/
def leaves : BoxTree → ℕ
  | leaf => 1
  | node l r => l.leaves + r.leaves

/-- The depth: `0` for a leaf. -/
def depth : BoxTree → ℕ
  | leaf => 0
  | node l r => max l.depth r.depth + 1

/-- Every row of `U` has length `(n + 1)(r + 1)`. -/
def RowsOK (n r : ℕ) (U : Mat) : Prop := (U.all fun row => row.length == (n + 1) * (r + 1)) = true

/-- The tree `t` is a passing subdivision of the box with tensor `U`, depth `plen`, lower corner
`(x, B)` and sides `dx`, `dB`, with the halving rule of `boxesC` (in `B` at even depth, in `ξ` at
odd depth). -/
def Passes (n r : ℕ) : BoxTree → Mat → ℕ → ℚ → ℚ → ℚ → ℚ → Prop
  | leaf, U, _, x, B, dx, dB => RowsOK n r U ∧ boxMissedC U n r x B dx dB = some 0
  | node t0 t1, U, plen, x, B, dx, dB =>
    RowsOK n r U ∧ (∃ k, boxMissedC U n r x B dx dB = some (k + 1)) ∧ plen < 12 ∧
      let axisB : Bool := plen % 2 == 0
      let dx' := if axisB then dx else dx / 2
      let dB' := if axisB then dB / 2 else dB
      Passes n r t0 (splitT U n r axisB false) (plen + 1) x B dx' dB' ∧
      Passes n r t1 (splitT U n r axisB true) (plen + 1)
        (if axisB then x else x + dx') (if axisB then B + dB' else B) dx' dB'

/-- Tree soundness: a passing subdivision makes `boxesC` succeed, given more fuel than its depth,
with the tree's number of leaves and its deepest level. -/
theorem boxesC_eq_some {n r : ℕ} :
    ∀ (t : BoxTree) (fuel : ℕ) (U : Mat) (plen : ℕ) (x B dx dB : ℚ),
      t.Passes n r U plen x B dx dB → t.depth < fuel →
        boxesC n r fuel U plen x B dx dB = some (t.leaves, plen + t.depth)
  | leaf, fuel + 1, U, plen, x, B, dx, dB, ⟨hrow, hmiss⟩, _ => by
    simp only [RowsOK] at hrow
    simp [boxesC, hrow, hmiss, leaves, depth]
  | node t0 t1, fuel + 1, U, plen, x, B, dx, dB, ⟨hrow, ⟨k, hmiss⟩, hplen, h0, h1⟩, hd => by
    simp only [RowsOK] at hrow
    have hd' : t0.depth < fuel ∧ t1.depth < fuel := by
      simp only [depth] at hd; omega
    have e0 := boxesC_eq_some t0 fuel _ _ _ _ _ _ h0 hd'.1
    have e1 := boxesC_eq_some t1 fuel _ _ _ _ _ _ h1 hd'.2
    have hnot : ¬ 12 ≤ plen := by omega
    simp only [boxesC, hrow, hmiss, hnot, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      e0, e1, leaves, depth]
    congr 2
    omega

/-- `boxesC` succeeds on a passing subdivision. -/
theorem isSome_boxesC {n r fuel : ℕ} {U : Mat} {plen : ℕ} {x B dx dB : ℚ} (t : BoxTree)
    (ht : t.Passes n r U plen x B dx dB) (hfuel : t.depth < fuel) :
    (boxesC n r fuel U plen x B dx dB).isSome := by
  rw [boxesC_eq_some t fuel U plen x B dx dB ht hfuel]
  rfl

end BoxTree

/-- The test of (2.5) at order `N` holds once `convertOK` holds and some subdivision of depth at
most `12` of the root box `[0, 1]²` passes. -/
theorem ineq25Test_of_passes {N : ℕ} (hconv : convertOK (termsB N) N = true) (t : BoxTree)
    (ht : t.Passes (2 * N + 2) (3 * N + 4) (convert (termsB N) N) 0 0 0 1 1)
    (hdepth : t.depth ≤ 12) : ineq25Test N = true := by
  have h := BoxTree.isSome_boxesC (fuel := 13) t ht (by omega)
  simp [ineq25Test, hconv, h]

/-- The field `scalar` of Jaswal's certificate checks from a passing subdivision at `N = 42`. -/
theorem ineq25Check_of_passes (hconv : convertOK (termsB 42) 42 = true) (t : BoxTree)
    (ht : t.Passes 86 130 (convert (termsB 42) 42) 0 0 0 1 1) (hdepth : t.depth ≤ 12) :
    D4Packing.Scalar.Ineq25Check :=
  ineq25Test_of_passes hconv t ht hdepth

end D4Packing.Scalar.Dep
