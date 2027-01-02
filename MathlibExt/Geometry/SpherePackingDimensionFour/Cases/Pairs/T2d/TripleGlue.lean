/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.TripleSym

/-!
# One box chart of a triple row from the sum of its pieces

The generated chart modules of the T2d files (`T2d/Triples/<file>/<chart>/Top.lean`) prove, on the
unit cube where the chart's Gram determinant is `≥ 0`, that the pieces `rowPieces` of the row sum
to `≥ 0`. `chartOK_of_pieces` turns that into `ChartOK` of the bridge's row `rowT` (the pieces add
up to `L − rowT`, `sum_pieces`), the form the symmetry reduction of `T2a/TripleSym` works with.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2d.TripleGlue

open D4Packing.Marked D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx D4Packing.CasePairs.T2a

/-- **A box chart of a triple row from its pieces.** -/
theorem chartOK_of_pieces {c : ℕ} {ι : Type} [Fintype ι] (T : FileTab c) (ubar : Fin c → ℚ)
    (S : System (Fin c) ι) (hh : ∀ r, S.h r = ubar r) (hn : ∀ r, ncl S.cls r = T.n.getD r 0)
    (t : Fin c × Fin c × Fin c) (L : ℚ) (hA b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ)
    (F : Fin 3 → Option Bool) (J : Finset (Fin 3)) (hJ : J.card = nfree F)
    (H : ∀ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) →
      0 ≤ gram (fun e => (chartX hA b w F J e).ev z) →
        0 ≤ ((rowPieces T ubar t L hA b w F J).map (QE.ev z)).sum) :
    ChartOK ![(hA 0 : ℝ), hA 1, hA 2] ![(b 0 : ℝ), b 1, b 2]
      (triW (w 0 0) (w 0 1) (w 1 0) (w 1 2) (w 2 1) (w 2 2)) (L : ℝ) (rowT S T.fd T.md t) F J :=
  chartOK_of_cube hA b w L _ F J hJ fun z hz hg => by
    have h := H z hz hg
    rw [rowPieces, sum_pieces T ubar S z hh hn] at h
    linarith

end D4Packing.CasePairs.T2d.TripleGlue
