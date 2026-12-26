/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.CeilChart

/-!
# Splitting the check of a ceiling chart into modules

`checkC_node`: the check of a `CTree` node from the checks of its two halves, with the halved nets
given as numbers. A chart whose whole check needs more memory than one process has is then checked
subtree by subtree, each in a module of its own.
-/

@[expose] public section

namespace D4Packing.CasePairs.T2a.CeilChart

open PackedBernstein D4Packing.CasePairs.T2a D4Packing.CasePairs.T2a.FastFEx D4Packing.CasePairs.T2a.FastCut

/-- `checkC` of a node, from its halves with their nets as given numbers. -/
theorem checkC_node {c : Cfg} {HS : List (Tree × ℕ × ℕ)} {a : ℕ} {l r : CTree} {x xl xr : ℕ}
    {ys yl yr : List ℕ} (hxl : halve c a 0 false x = xl) (hyl : ys.map (halve c a 0 true) = yl)
    (hxr : halve c a 1 false x = xr) (hyr : ys.map (halve c a 1 true) = yr)
    (hl : checkC c HS l xl yl = true) (hr : checkC c HS r xr yr = true) :
    checkC c HS (.node a l r) x ys = true := by
  subst hxl hyl hxr hyr
  simp [checkC, hl, hr]

end D4Packing.CasePairs.T2a.CeilChart
