/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal

Ported to ATLAS from `D4Packing/Flags/Scalar/Coeffs24G2.lean` of the package
`sphere-packing-dimension-4-lean` (doi:10.5281/zenodo.25255650, Apache-2.0), release `v1` of
the deposit (`Downloads.zip` sha256 `48ee4eb0…9580`). Modifications: the file is made a
`module` with its imports renamed to their ATLAS paths, `maxHeartbeats` options are removed and
long lines are wrapped; any other change is listed in the PR's `patches/`.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.Ineq24Ranges
public import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.Data24

@[expose] public section

set_option autoImplicit false

/-!
# The data of the polynomial `q4G2` of (2.4)

The integer data `data_q4G2` are `denL q4G2 · q4G2`, computed from the definitions by kernel
reduction.
-/

namespace D4Packing.Scalar

/-- The integer data `data_q4G2` are `denL q4G2 · q4G2`, with integer entries. -/
theorem q4d_G2 : q4data q4G2 data_q4G2 = true := by decide +kernel

end D4Packing.Scalar
