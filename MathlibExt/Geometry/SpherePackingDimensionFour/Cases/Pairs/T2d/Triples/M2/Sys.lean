/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Data.T2dM2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Layout
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.FixedSteps
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2dScalars

/-!
# The statement's system of `ladders/N23/m2.json`, without the file's pair rows

`S` is `FM2.S` verbatim (the two agree by `rfl` where both are imported), with `hh` and `hn`, so the
triple-chart modules need not import the file's pair and PSD modules.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2d.Triples.M2

open D4Packing.Marked D4Packing.MarkedBridge D4Packing.CasePairs D4Packing.CasePairs.Ordinary
  D4Packing.CasePairs.Ordinary.FileTab D4Packing.CasePairsData D4Packing.CasePairsData.T2dScalars

/-- The statement's system (mark bounds `1`, the file's `h`), as `FM2.S`. -/
noncomputable abbrev S : System (Fin 2) (Fin 25) :=
  sysOf (cls2 (n := 25) 23) (fun _ => 1)
    (capGen (stepV a2302 v2302 d2302) (kapA a2302) (slopeW a2302 (stepV a2302 v2302 d2302) d2302))

theorem hh : ∀ r, S.h r = T2dM2.ubar r := by
  intro r; fin_cases r <;> norm_num [S, sysOf, T2dM2.ubar]

theorem hn : ∀ q, ncl S.cls q = (T2dM2.tab.n.getD q 0 : ℝ) := by
  intro q; rw [(T2d.layout_m2 S rfl).2.2.2.2.2.2 q]; fin_cases q <;> simp [T2dM2.tab]

end D4Packing.CasePairs.T2d.Triples.M2
