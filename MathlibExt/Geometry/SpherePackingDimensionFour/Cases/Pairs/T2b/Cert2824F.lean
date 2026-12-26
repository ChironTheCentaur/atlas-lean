/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Closed.F28_24_1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Closed.F28_24_2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Closed.F28_24_3
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Closed.F28_24_4
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Closed.F28_24_5
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Closed.F28_24_6
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Side2824

/-!
# `Cert2824F`, assembled

The six pieces of `c2824` from the closed files `T2b.Closed.F28_24_1 .. F28_24_6`
(M. Jaswal, "The sphere packing problem in dimension 4" (2026), certificate deposit
doi:10.5281/zenodo.25255648), through `Side2824.cert2824F_of`.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2b

open D4Packing.CasePairsData

/-- `Cert2824F`: every piece of the `c2824` side, with no hypotheses. -/
theorem cert2824F : Cert2824F :=
  Side2824.cert2824F_of marked_F28_24_1 marked_F28_24_2 marked_F28_24_3 marked_F28_24_4
    marked_F28_24_5 marked_F28_24_6

end D4Packing.CasePairs.T2b
