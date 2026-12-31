/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Data.T2dM2

/-!
# `ladders/N23/m2.json` (field `c2302`) under the ladder cut kit's names

The data of the file is `T2d.Data.T2dM2` (the module `Cert2302F` is stated for). The ladder cut kit
(`scripts/jaswal_ladder_cut`) reads a file's data as `D4Packing.CasePairs.Ladder.F<N>_<m>`; these
abbreviations give it the T2d module's own definitions, so every cell, row and the file's triples are
stated for `T2dM2.tab` itself (no second copy of the data, no bridge).

sha256 of the file: `33d68878338d55cef04bfcb0821d06bbdce55e4cc23928f04b7833c92c565a43`.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.Ladder.F23_2

open D4Packing.CasePairs.Ordinary

abbrev lamS : ℕ := T2dM2.lamS
abbrev ubar : Fin 2 → ℚ := T2dM2.ubar
abbrev hF : List ℤ := T2dM2.hF
abbrev bF : List (List ℤ) := T2dM2.bF
abbrev wF : List (List ℤ) := T2dM2.wF
abbrev upT : List ℤ := T2dM2.upT
abbrev tab : FileTab 2 := T2dM2.tab

end D4Packing.CasePairs.Ladder.F23_2
