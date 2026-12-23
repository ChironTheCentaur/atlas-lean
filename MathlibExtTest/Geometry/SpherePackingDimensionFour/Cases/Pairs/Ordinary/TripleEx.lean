/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Data.F26_25
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.TripleEx

/-!
# Tests for the triple rows of a file as pieces

On the file `pairs/26-25`, triple type `(0, 0, 1)`, chart `F = (0, h, free)`, `J = {12}`: the
13 pieces are computable, every constant is encoded exactly with `P = [num ū₀, num ū₁, 2, 3, 5, 7,
11, 13]`, and not with `[2, 3, 5, 7, 11, 13]` alone (the weight `1 − a/ū` of the state-`0` pieces
needs the numerators of `ū`). The main theorems use the standard axioms only.
-/

set_option autoImplicit false

namespace D4Packing.CasePairs.Ordinary.TripleEx.Test

open F26_25

/-- The encoding base for the file. -/
def P : List ℕ := [(ubar 0).num.natAbs, (ubar 1).num.natAbs, 2, 3, 5, 7, 11, 13]

/-- `E = 10⁶`, the file's unit. -/
def E : ℚ := 1000000

/-- The triple type `(0, 0, 1)`. -/
def t0 : Fin 2 × Fin 2 × Fin 2 := (0, 0, 1)

/-- The file's mark box of the positions. -/
def hA : Fin 3 → ℚ := ![hF[0]! / E, hF[0]! / E, hF[1]! / E]

/-- The file's caps `b` of the sides `01`, `02`, `12`. -/
def b : Fin 3 → ℚ := ![(bF[0]!)[0]! / E, (bF[0]!)[1]! / E, (bF[0]!)[1]! / E]

/-- The file's slopes, in the layout of `wrow`. -/
def w : Fin 3 → Fin 3 → ℚ :=
  wrow ((wF[0]!)[0]! / E) ((wF[0]!)[0]! / E) ((wF[0]!)[1]! / E) ((wF[1]!)[0]! / E)
    ((wF[0]!)[1]! / E) ((wF[1]!)[0]! / E)

/-- The chart: mark `0` at `0`, mark `1` at `h`, mark `2` free; side `12` at its cap. -/
def F : Fin 3 → Option Bool := ![some false, some true, none]

/-- The sides at their caps. -/
def J : Finset (Fin 3) := {2}

example : (rowPieces tab ubar t0 (upT[1]! : ℚ) hA b w F J).length = 13 := by decide +kernel

example : (rowPieces tab ubar t0 (upT[1]! : ℚ) hA b w F J).all (QE.ok P) = true := by
  decide +kernel

example : (rowPieces tab ubar t0 (upT[1]! : ℚ) hA b w F J).all (QE.ok [2, 3, 5, 7, 11, 13]) =
    false := by
  decide +kernel

/-- info: 'D4Packing.CasePairs.Ordinary.TripleEx.QE.ev_toEx' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms QE.ev_toEx

/-- info: 'D4Packing.CasePairs.Ordinary.TripleEx.sum_pieces' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sum_pieces

/-- info: 'D4Packing.CasePairs.Ordinary.TripleEx.tripleCharts_of' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tripleCharts_of

/-- info: 'D4Packing.CasePairs.Ordinary.TripleEx.tripleCharts_rowT' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tripleCharts_rowT

/-- info: 'D4Packing.CasePairs.Ordinary.TripleEx.tripleCharts_mono' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tripleCharts_mono

/-- info: 'D4Packing.CasePairs.Ordinary.TripleEx.rowT_affT' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rowT_affT

end D4Packing.CasePairs.Ordinary.TripleEx.Test
