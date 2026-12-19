/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal

Ported to ATLAS from `D4Packing/Flags/Scalar/Coeffs24R1hi.lean` of the package
`sphere-packing-dimension-4-lean` (doi:10.5281/zenodo.25255650, Apache-2.0), release `v1` of
the deposit (`Downloads.zip` sha256 `48ee4eb0…9580`). Modifications: the file is made a
`module` with its imports renamed to their ATLAS paths, `maxHeartbeats` options are removed and
long lines are wrapped; any other change is listed in the PR's `patches/`.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.Coeffs24R1hi.Part1
public import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.Coeffs24R1hi.Part2
public import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.Coeffs24R1hi.Part3
public import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.Coeffs24R1hi.Part4
public import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.Coeffs24R1hi.Part5
public import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.Coeffs24R1hi.Part6

@[expose] public section

set_option autoImplicit false

/-!
# The data of the polynomial `q4R1hi` of (2.4)

The integer data `data_q4R1hi` are `dR1hi · q4R1hi`, from the six pieces of rows `Part1`–`Part6`.
-/

namespace D4Packing.Scalar

/-- The integer data `data_q4R1hi` are `dR1hi · q4R1hi`, with integer entries. -/
theorem q4d_R1hi : okD dR1hi q4R1hi data_q4R1hi = true := by
  have h := okD_drop 0 7 7 rfl q4d_R1hi_part1 <| okD_drop 7 7 14 rfl q4d_R1hi_part2 <|
    okD_drop 14 7 21 rfl q4d_R1hi_part3 <| okD_drop 21 7 28 rfl q4d_R1hi_part4 <|
    okD_drop 28 7 35 rfl q4d_R1hi_part5 q4d_R1hi_part6
  simpa only [List.drop_zero] using h

end D4Packing.Scalar
