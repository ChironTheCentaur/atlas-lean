/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.W19.FastFEx

/-!
# Decidable equality of `FEx`

Lets a cell module check `ps.map Prod.fst = CutTab.fpieces …` by `decide +kernel` (the kernel
evaluates both sides) instead of an elaborator `rfl`, which unfolds the pieces in `whnf` and took
minutes per cell.
-/

@[expose] public section

deriving instance DecidableEq for D4Packing.CasePairs.T2a.W19.FastFEx.FEx
