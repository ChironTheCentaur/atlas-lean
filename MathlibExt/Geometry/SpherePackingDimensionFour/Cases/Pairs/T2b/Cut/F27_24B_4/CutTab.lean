/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-
Generated from M. Jaswal, "The sphere packing problem in dimension 4" (2026),
certificate deposit doi:10.5281/zenodo.25255648 (CC BY 4.0) and Lean package
doi:10.5281/zenodo.25255650 (Apache-2.0).
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_4.Tab
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FExCut

/-!
# Shared data of the cut cells of `pairs/27-24/marked3_2.28-2.30.json` (`F27_24B_4`)

No number typed: the encoding primes `P`, the sides' `b` and `w` of a triple, its bound `L` and the
pieces of `L − rowT` on a cell are read from the file's data module. Same layout as the `CutTab` of
the ladder cut files.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2b.Cut.F27_24B_4.CutTab

open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a D4Packing.CasePairs.T2a.FastFEx
open D4Packing.CasePairs.T2b.F27_24B_4 D4Packing.CasePairs.T2b.Triples.F27_24B_4.Tab

/-- The encoding bases: the numerators of `ū` (for the weights `1 − u/ū` of a cell), the primes
`2, 3, 5` of the file's constants (`2` at index `2`), and the third class. -/
def P : List ℕ := [(ubar 0).num.natAbs, (ubar 1).num.natAbs, 2, 3, 5, (ubar 2).num.natAbs]

theorem hP : ∀ p ∈ P, 0 < p := by decide +kernel

/-- The index of `2` in `P`. -/
theorem hi2 : P.getD 2 0 = 2 := by decide +kernel

theorem hilen : 2 < P.length := by decide +kernel

/-- The sides' constants `b` of the triple `t`. -/
def bq (t : Fin 3 × Fin 3 × Fin 3) : Fin 3 → ℚ := ![bQ t.1 t.2.1, bQ t.1 t.2.2, bQ t.2.1 t.2.2]

/-- The sides' slopes `w` of the triple `t`. -/
def wq (t : Fin 3 × Fin 3 × Fin 3) : Fin 3 → Fin 3 → ℚ :=
  wrow (wQ t.1 t.2.1) (wQ t.2.1 t.1) (wQ t.1 t.2.2) (wQ t.2.2 t.1) (wQ t.2.1 t.2.2) (wQ t.2.2 t.2.1)

/-- The bound of the triple row `t`. -/
def L (t : Fin 3 × Fin 3 × Fin 3) : ℚ := (((tab.ts.zip upT).lookup t).getD 0 : ℤ)

/-- The pieces of `L − rowT` of the triple `t` on the cell `cl` of a chart with tight sides `J`. -/
def pieces (t : Fin 3 × Fin 3 × Fin 3) (J : Finset (Fin 4)) (cl : Cell) : List QE :=
  rowPiecesC tab ubar t (L t) (bq t) (wq t) J cl

/-- The fast pieces of `L − rowT` of the triple `t` on the cell `cl` of the cut chart `(F, J)`. -/
def cpieces (t : Fin 3 × Fin 3 × Fin 3) (F : Fin 3 → Option Bool) (J : Finset (Fin 4))
    (cl : Cell) : List FEx :=
  FExCut.cutPieces P fastTab ubar t (L t) F (bq t) (wq t) J cl

/-- The Legendre indices at which the `g3` pieces are split (smaller kernel terms). -/
def splits : List ℕ := [8, 4, 12, 2, 1, 3, 6, 10]

/-- The pieces as bound: `cpieces` with the `g3` pieces split at `splits`. -/
def fpieces (t : Fin 3 × Fin 3 × Fin 3) (F : Fin 3 → Option Bool) (J : Finset (Fin 4))
    (cl : Cell) : List FEx :=
  FExBridge.splitAll splits (cpieces t F J cl)

/-- The decidable side conditions of a cell (`chartFExOK`, `cutOK`, `g3ok`). -/
def fOK (t : Fin 3 × Fin 3 × Fin 3) (F : Fin 3 → Option Bool) (J : Finset (Fin 4)) (cl : Cell) :
    Bool :=
  FExBridge.chartFExOK P fastTab t (L t) F ∅ && FExCut.cutOK P ubar t F (bq t) (wq t) J cl &&
    (cpieces t F J cl).all FExBridge.g3ok

end D4Packing.CasePairs.T2b.Cut.F27_24B_4.CutTab
