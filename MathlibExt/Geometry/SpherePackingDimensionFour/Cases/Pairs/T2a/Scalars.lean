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

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.TabScalars
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Data.F27_25
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Data.F27_20_le
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Data.F27_20_ge

/-!
# Scalar one-point conditions of the BB7-T2a files (`c2725`, `c2720`)
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace D4Packing.CasePairs.T2a

open D4Packing.CasePairs.Ordinary

/-- The scalar conditions of `F27_25` (`hc`, `hS1`, `C + Σ L < 0`). -/
theorem scalars_F27_25 :
    F27_25.tab.scalarsOK F27_25.ubar F27_25.cC F27_25.upP F27_25.upT = true := by
  decide +kernel

/-- The scalar conditions of `F27_20_le` (`hc`, `hS1`, `C + Σ L < 0`). -/
theorem scalars_F27_20_le :
    F27_20_le.tab.scalarsOK F27_20_le.ubar F27_20_le.cC F27_20_le.upP F27_20_le.upT = true := by
  decide +kernel

/-- The scalar conditions of `F27_20_ge` (`hc`, `hS1`, `C + Σ L < 0`). -/
theorem scalars_F27_20_ge :
    F27_20_ge.tab.scalarsOK F27_20_ge.ubar F27_20_ge.cC F27_20_ge.upP F27_20_ge.upT = true := by
  decide +kernel

end D4Packing.CasePairs.T2a
