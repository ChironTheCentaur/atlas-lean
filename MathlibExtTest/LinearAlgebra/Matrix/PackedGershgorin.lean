/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.PackedGershgorin

/-!
# Positive definiteness by the packed Gershgorin check: API checks

* An end-to-end run of `posDef_of_check` and of `posDef_of_chunks` on `[[3, 1], [1, 3]]`
  (`T = 1`, zero witness, `τ = 1`: the diagonal `3 ≥ (2 - 1) · 1 + 1`).
* The checks can fail: `rowsOK` rejects `[[2, 2], [2, 2]]` (an entry off the diagonal larger than
  `τ`), and `dataOK` rejects an entry not less than `2^wm`.
* An axiom audit of the main theorems.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExtTest.LinearAlgebra.Matrix.PackedGershgorin

open MathlibExt.LinearAlgebra.UpperRows MathlibExt.LinearAlgebra.PackedGershgorin

/-- `n = 2`, `wm = 3`, `wl = 1`, `w = 4`, `T = 1`, `τ = 1`, `Dmax = 0`. -/
def p : Params := ⟨2, 3, 1, 4, 1, 1, 0⟩

/-- `[[3, 1], [1, 3]]` as upper rows plus `2^2`. -/
def U : List (List (List ℕ)) := [[[7, 5]], [[7]]]

/-- The zero witness (entries plus `2^0`). -/
def W : List (ℕ × List (List ℕ)) := [(0, [[1, 1]]), (0, [[1]])]

example : decodeRows p U = [[3, 1], [3]] := by decide

/-- `[[3, 1], [1, 3]]` is positive definite, end to end. -/
example : ((symMat (decodeRows p U) 2).map (Int.cast : ℤ → ℝ)).PosDef :=
  posDef_of_check (W := W) (by decide +kernel) fun i hi => by
    match i, hi with
    | 0, _ => decide +kernel
    | 1, _ => decide +kernel

/-- The same, from pieces of one row. -/
example : ((symMat (decodeRows p U) 2).map (Int.cast : ℤ → ℝ)).PosDef :=
  posDef_of_chunks (W := W) 1 2 (by decide) (by decide +kernel) fun q hq => by
    match q, hq with
    | 0, _ => decide +kernel
    | 1, _ => decide +kernel

/-- The row check fails on `[[2, 2], [2, 2]]`. -/
example : rowsOK p W 0 [[[6, 6]], [[6]]] = false := by decide +kernel

/-- The data check fails on an entry `8 = 2^wm`. -/
example : dataOK p [[[8, 5]], [[7]]] W = false := by decide +kernel

/-- info: 'MathlibExt.LinearAlgebra.PackedGershgorin.posDef_of_check'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.LinearAlgebra.PackedGershgorin.posDef_of_check

/-- info: 'MathlibExt.LinearAlgebra.PackedGershgorin.posDef_of_chunks'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.LinearAlgebra.PackedGershgorin.posDef_of_chunks

/-- info: 'MathlibExt.LinearAlgebra.PackedGershgorin.rowNum_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.LinearAlgebra.PackedGershgorin.rowNum_eq

/-- info: 'MathlibExt.LinearAlgebra.PackedGershgorin.gershgorin'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.LinearAlgebra.PackedGershgorin.gershgorin

end MathlibExtTest.LinearAlgebra.Matrix.PackedGershgorin
