/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Closed.F27_24A_1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Closed.F27_24A_2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Closed.F27_24A_3
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Closed.F27_24A_4
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Closed.F27_24A_5
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Closed.F27_24B_1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Closed.F27_24B_2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Closed.F27_24B_3
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Closed.F27_24B_4
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Closed.F27_24C
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Side2824

/-!
# `Cert2724F`, assembled

The ten windows of `c2724` from the closed files `T2b.Closed.F27_24A_1 .. F27_24C`
(M. Jaswal, "The sphere packing problem in dimension 4" (2026), certificate deposit
doi:10.5281/zenodo.25255648), through `Side2824.cert2724F_of`.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2b

open D4Packing.CasePairsData

/-- `Cert2724F`: every window of the `c2724` side, with no hypotheses. -/
theorem cert2724F : Cert2724F :=
  Side2824.cert2724F_of marked_F27_24A_1 marked_F27_24A_2 marked_F27_24A_3 marked_F27_24A_4
    marked_F27_24A_5 marked_F27_24B_1 marked_F27_24B_2 marked_F27_24B_3 marked_F27_24B_4
    marked_F27_24C

end D4Packing.CasePairs.T2b
