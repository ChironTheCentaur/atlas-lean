/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Spherical.BachocVallentinFlatCheck

/-!
# The flat natural-number PSD check: API checks

Consumers with the exact binders of the public statements, non-vacuity runs (a matrix that is not
diagonally dominant passes only with its `LDLᵀ` witness; a matrix that is not positive
semidefinite is rejected), and an axiom audit of the public theorems.
-/

@[expose] public section

namespace MathlibExtTest.Geometry.Spherical.BachocVallentinFlatCheck

open MathlibExt.Geometry.BachocVallentin.PolyCheck
open MathlibExt.Geometry.BachocVallentin.PolyCheck.Flat

/-- Soundness with its exact binders. -/
example (Q : List (List ℕ)) (den : ℚ) (m : ℕ) (d : List ℕ) (L : List (List ℕ))
    (hden : 0 < den) (hm : 0 < m) (h : chkN d m 0 Q L [] = true) :
    PSDForm ((Q.map (·.map unzigZ)).map (·.map fun z : ℤ => (z : ℚ) / den)) :=
  psdN_sound Q den m d L hden hm h

/-- Splitting with its exact binders. -/
example (d : List ℕ) (m k s : ℕ) (Q L : List (List ℕ)) (c c' : List ℕ)
    (h : runN d m k s Q L c = some c') (h' : chkN d m (s + k) (Q.drop k) (L.drop k) c' = true) :
    chkN d m s Q L c = true :=
  chkN_of_runN d m k s Q L c c' h h'

/-- `[[1, 2], [2, 5]]` (zigzag `[[2, 4], [10]]`) is not diagonally dominant; with `L = [[1], [2, 1]]`
(zigzag `[[2], [4, 2]]`) and `d = [1, 1]` the remainder is `0`. -/
theorem nonvacuous_ldl : PSDForm (([[2, 4], [10]].map (·.map unzigZ)).map
    (·.map fun z : ℤ => (z : ℚ) / 1)) :=
  psdN_sound _ 1 1 [1, 1] [[2], [4, 2]] (by norm_num) (by norm_num) (by decide)

/-- Without the witness the same matrix fails the dominance test. -/
example : chkN [] 1 0 [[2, 4], [10]] [[0], [0, 0]] [] = false := by decide

/-- `[[1, 2], [2, 1]]` is indefinite; it fails with its (pivot-negative) `LDLᵀ` read as `d ≥ 0`. -/
example : chkN [1, 1] 1 0 [[2, 4], [2]] [[2], [4, 2]] [] = false := by decide

/-- A diagonally dominant matrix passes with the empty witness. -/
example : chkN [] 1 0 [[4, 2], [4]] [[0], [0, 0]] [] = true := by decide

/-- info: 'MathlibExt.Geometry.BachocVallentin.PolyCheck.Flat.psdN_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.PolyCheck.Flat.psdN_sound

/-- info: 'MathlibExt.Geometry.BachocVallentin.PolyCheck.Flat.chkN_of_runN' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.PolyCheck.Flat.chkN_of_runN

/-- info: 'MathlibExt.Geometry.BachocVallentin.PolyCheck.Flat.OK_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.PolyCheck.Flat.OK_sound

/-- info: 'MathlibExt.Geometry.BachocVallentin.PolyCheck.Flat.chkN_OK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.PolyCheck.Flat.chkN_OK

end MathlibExtTest.Geometry.Spherical.BachocVallentinFlatCheck
