/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.UpperRowsPosDef

/-!
# Positive definite matrices from upper rows: API checks

* `symEntry` reads the stored upper triangle symmetrically, and `shiftDiag` changes only the
  diagonal.
* An end-to-end run of `posDef_of_psdZ` on `[[3, 1], [1, 3]]` with a witness from the same
  generator (`gen_slices_pd.py`, scale `2^16`) as the Jaswal slice blocks.
* The check can fail: `psdZ` rejects the shifted rows of the indefinite `[[2, 2], [2, 2]] - 1`
  with that witness, and it rejects a witness with a negative pivot.
* An axiom audit of every public lemma.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExtTest.LinearAlgebra.Matrix.UpperRowsPosDef

open MathlibExt.LinearAlgebra.UpperRows MathlibExt.Geometry.BachocVallentin.PolyCheck

example : symEntry [[3, 1], [3]] 1 0 = (1 : ℤ) := by decide
example : symEntry [[3, 1], [3]] 0 1 = (1 : ℤ) := by decide
example : symEntry [[3, 1], [3]] 2 0 = (0 : ℤ) := by decide
example : shiftDiag 1 [[3, 1], [3]] = [[2, 1], [2]] := by decide

/-- Witness for `[[3, 1], [1, 3]]` with `1` subtracted from the diagonal, scale `2^16`. -/
def w : List (ℤ × List ℤ) := [(131068, [65536, 32769]), (98301, [65536])]

/-- `[[3, 1], [1, 3]]` is positive definite, end to end. -/
example : ((symMat ([[3, 1], [3]] : List (List ℤ)) 2).map (Int.cast : ℤ → ℝ)).PosDef :=
  posDef_of_psdZ (c := 1) (m := 2 ^ 48) (W := w) (by decide +kernel) (by decide)
    (by decide +kernel)

/-- The check fails on an indefinite matrix. -/
example : psdZ (shiftDiag 1 [[2, 2], [2]]) 1 (2 ^ 48) w = false := by decide +kernel

/-- The check fails on a witness with a negative pivot. -/
example : psdZ (shiftDiag 1 [[3, 1], [3]]) 1 (2 ^ 48)
    [(-131068, [65536, 32769]), (98301, [65536])] = false := by decide +kernel

/-- info: 'MathlibExt.LinearAlgebra.UpperRows.symEntry_comm'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.LinearAlgebra.UpperRows.symEntry_comm

/-- info: 'MathlibExt.LinearAlgebra.UpperRows.symEntry_shiftDiag'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.LinearAlgebra.UpperRows.symEntry_shiftDiag

/-- info: 'MathlibExt.LinearAlgebra.UpperRows.symEntry_castRows'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.LinearAlgebra.UpperRows.symEntry_castRows

/-- info: 'MathlibExt.LinearAlgebra.UpperRows.dotR_ofFn'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.LinearAlgebra.UpperRows.dotR_ofFn

/-- info: 'MathlibExt.LinearAlgebra.UpperRows.bf_ofFn'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.LinearAlgebra.UpperRows.bf_ofFn

/-- info: 'MathlibExt.LinearAlgebra.UpperRows.posDef_of_psdZ'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.LinearAlgebra.UpperRows.posDef_of_psdZ

end MathlibExtTest.LinearAlgebra.Matrix.UpperRowsPosDef
