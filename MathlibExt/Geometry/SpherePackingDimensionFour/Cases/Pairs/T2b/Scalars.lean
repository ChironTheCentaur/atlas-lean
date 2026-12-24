/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.TabScalars
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Data.F28_24_1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Data.F28_24_2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Data.F28_24_3
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Data.F28_24_4
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Data.F28_24_5
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Data.F28_24_6
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Data.F27_24A_1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Data.F27_24A_2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Data.F27_24A_3
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Data.F27_24A_4
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Data.F27_24A_5
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Data.F27_24B_1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Data.F27_24B_2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Data.F27_24B_3
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Data.F27_24B_4
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Data.F27_24C

/-!
# Scalar one-point conditions of the BB7-T2b files (`c2824`, `c2724`)
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace D4Packing.CasePairs.T2b

open D4Packing.CasePairs.Ordinary

/-- The scalar conditions of `F28_24_1` (`hc`, `hS1`, `C + Σ L < 0`). -/
theorem scalars_F28_24_1 :
    F28_24_1.tab.scalarsOK F28_24_1.ubar F28_24_1.cC F28_24_1.upP F28_24_1.upT = true := by
  decide +kernel

/-- The scalar conditions of `F28_24_2` (`hc`, `hS1`, `C + Σ L < 0`). -/
theorem scalars_F28_24_2 :
    F28_24_2.tab.scalarsOK F28_24_2.ubar F28_24_2.cC F28_24_2.upP F28_24_2.upT = true := by
  decide +kernel

/-- The scalar conditions of `F28_24_3` (`hc`, `hS1`, `C + Σ L < 0`). -/
theorem scalars_F28_24_3 :
    F28_24_3.tab.scalarsOK F28_24_3.ubar F28_24_3.cC F28_24_3.upP F28_24_3.upT = true := by
  decide +kernel

/-- The scalar conditions of `F28_24_4` (`hc`, `hS1`, `C + Σ L < 0`). -/
theorem scalars_F28_24_4 :
    F28_24_4.tab.scalarsOK F28_24_4.ubar F28_24_4.cC F28_24_4.upP F28_24_4.upT = true := by
  decide +kernel

/-- The scalar conditions of `F28_24_5` (`hc`, `hS1`, `C + Σ L < 0`). -/
theorem scalars_F28_24_5 :
    F28_24_5.tab.scalarsOK F28_24_5.ubar F28_24_5.cC F28_24_5.upP F28_24_5.upT = true := by
  decide +kernel

/-- The scalar conditions of `F28_24_6` (`hc`, `hS1`, `C + Σ L < 0`). -/
theorem scalars_F28_24_6 :
    F28_24_6.tab.scalarsOK F28_24_6.ubar F28_24_6.cC F28_24_6.upP F28_24_6.upT = true := by
  decide +kernel

/-- The scalar conditions of `F27_24A_1` (`hc`, `hS1`, `C + Σ L < 0`). -/
theorem scalars_F27_24A_1 :
    F27_24A_1.tab.scalarsOK F27_24A_1.ubar F27_24A_1.cC F27_24A_1.upP F27_24A_1.upT = true := by
  decide +kernel

/-- The scalar conditions of `F27_24A_2` (`hc`, `hS1`, `C + Σ L < 0`). -/
theorem scalars_F27_24A_2 :
    F27_24A_2.tab.scalarsOK F27_24A_2.ubar F27_24A_2.cC F27_24A_2.upP F27_24A_2.upT = true := by
  decide +kernel

/-- The scalar conditions of `F27_24A_3` (`hc`, `hS1`, `C + Σ L < 0`). -/
theorem scalars_F27_24A_3 :
    F27_24A_3.tab.scalarsOK F27_24A_3.ubar F27_24A_3.cC F27_24A_3.upP F27_24A_3.upT = true := by
  decide +kernel

/-- The scalar conditions of `F27_24A_4` (`hc`, `hS1`, `C + Σ L < 0`). -/
theorem scalars_F27_24A_4 :
    F27_24A_4.tab.scalarsOK F27_24A_4.ubar F27_24A_4.cC F27_24A_4.upP F27_24A_4.upT = true := by
  decide +kernel

/-- The scalar conditions of `F27_24A_5` (`hc`, `hS1`, `C + Σ L < 0`). -/
theorem scalars_F27_24A_5 :
    F27_24A_5.tab.scalarsOK F27_24A_5.ubar F27_24A_5.cC F27_24A_5.upP F27_24A_5.upT = true := by
  decide +kernel

/-- The scalar conditions of `F27_24B_1` (`hc`, `hS1`, `C + Σ L < 0`). -/
theorem scalars_F27_24B_1 :
    F27_24B_1.tab.scalarsOK F27_24B_1.ubar F27_24B_1.cC F27_24B_1.upP F27_24B_1.upT = true := by
  decide +kernel

/-- The scalar conditions of `F27_24B_2` (`hc`, `hS1`, `C + Σ L < 0`). -/
theorem scalars_F27_24B_2 :
    F27_24B_2.tab.scalarsOK F27_24B_2.ubar F27_24B_2.cC F27_24B_2.upP F27_24B_2.upT = true := by
  decide +kernel

/-- The scalar conditions of `F27_24B_3` (`hc`, `hS1`, `C + Σ L < 0`). -/
theorem scalars_F27_24B_3 :
    F27_24B_3.tab.scalarsOK F27_24B_3.ubar F27_24B_3.cC F27_24B_3.upP F27_24B_3.upT = true := by
  decide +kernel

/-- The scalar conditions of `F27_24B_4` (`hc`, `hS1`, `C + Σ L < 0`). -/
theorem scalars_F27_24B_4 :
    F27_24B_4.tab.scalarsOK F27_24B_4.ubar F27_24B_4.cC F27_24B_4.upP F27_24B_4.upT = true := by
  decide +kernel

/-- The scalar conditions of `F27_24C` (`hc`, `hS1`, `C + Σ L < 0`). -/
theorem scalars_F27_24C :
    F27_24C.tab.scalarsOK F27_24C.ubar F27_24C.cC F27_24C.upP F27_24C.upT = true := by
  decide +kernel

end D4Packing.CasePairs.T2b
