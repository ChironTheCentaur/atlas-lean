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

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Data.F27_20_le
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FExCut
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.RootB.Cells.FExDecEq
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.Tab

/-!
# Shared data of the cut cells of `F27_20_le`

The constants of the triple rows of the file, read from its data module (no number typed): the
encoding primes `P`, the sides' `b` and `w` of a triple as rationals, its bound `L`, and the
pieces of `L − rowT` on a cell (`rowPiecesC`).
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2a.Triples.F27_20_le.CutTab

open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a.F27_20_le D4Packing.CasePairs.T2a.FastFEx

/-- The encoding bases: the numerators of `ū` (for the weights `1 − u/ū` of a cell), then the
file's primes `2, 3, 5`. -/
def P : List ℕ := [(ubar 0).num.natAbs, (ubar 1).num.natAbs, 2, 3, 5]

theorem hP : ∀ p ∈ P, 0 < p := by decide +kernel

/-- The index of `2` in `P`. -/
theorem hi2 : P.getD 2 0 = 2 := by decide +kernel

theorem hilen : 2 < P.length := by decide +kernel

/-- The file's `b` between classes `r`, `s` (units `10⁻⁶`). -/
def bv (r s : Fin 2) : ℚ := ((bF.getD r []).getD s 0 : ℚ) / 1000000

/-- The file's `w` between classes `r`, `s` (units `10⁻⁶`). -/
def wv (r s : Fin 2) : ℚ := ((wF.getD r []).getD s 0 : ℚ) / 1000000

/-- The sides' constants `b` of the triple `t`. -/
def bq (t : Fin 2 × Fin 2 × Fin 2) : Fin 3 → ℚ := ![bv t.1 t.2.1, bv t.1 t.2.2, bv t.2.1 t.2.2]

/-- The sides' slopes `w` of the triple `t`. -/
def wq (t : Fin 2 × Fin 2 × Fin 2) : Fin 3 → Fin 3 → ℚ :=
  wrow (wv t.1 t.2.1) (wv t.2.1 t.1) (wv t.1 t.2.2) (wv t.2.2 t.1) (wv t.2.1 t.2.2) (wv t.2.2 t.2.1)

/-- The bound of the triple row `t`. -/
def L (t : Fin 2 × Fin 2 × Fin 2) : ℚ := (((tab.ts.zip upT).lookup t).getD 0 : ℤ)

/-- The pieces of `L − rowT` of the triple `t` on the cell `cl` of a chart with tight sides `J`. -/
def pieces (t : Fin 2 × Fin 2 × Fin 2) (J : Finset (Fin 4)) (cl : Cell) : List QE :=
  rowPiecesC tab ubar t (L t) (bq t) (wq t) J cl

/-- The fast pieces of `L − rowT` of the triple `t` on the cell `cl` of the cut chart `(F, J)`. -/
def cpieces (t : Fin 2 × Fin 2 × Fin 2) (F : Fin 3 → Option Bool) (J : Finset (Fin 4))
    (cl : Cell) : List FEx :=
  FExCut.cutPieces P fastTab ubar t (L t) F (bq t) (wq t) J cl

/-- The Legendre indices at which the `g3` pieces are split (smaller kernel terms). -/
def splits : List ℕ := [8, 4, 12, 2, 1, 3, 6, 10]

/-- The pieces as bound: `cpieces` with the `g3` pieces split at `splits`. -/
def fpieces (t : Fin 2 × Fin 2 × Fin 2) (F : Fin 3 → Option Bool) (J : Finset (Fin 4))
    (cl : Cell) : List FEx :=
  FExBridge.splitAll splits (cpieces t F J cl)

/-- The decidable side conditions of a cell (`chartFExOK`, `cutOK`). -/
def fOK (t : Fin 2 × Fin 2 × Fin 2) (F : Fin 3 → Option Bool) (J : Finset (Fin 4)) (cl : Cell) :
    Bool :=
  FExBridge.chartFExOK P fastTab t (L t) F ∅ && FExCut.cutOK P ubar t F (bq t) (wq t) J cl &&
    (cpieces t F J cl).all FExBridge.g3ok

end D4Packing.CasePairs.T2a.Triples.F27_20_le.CutTab
