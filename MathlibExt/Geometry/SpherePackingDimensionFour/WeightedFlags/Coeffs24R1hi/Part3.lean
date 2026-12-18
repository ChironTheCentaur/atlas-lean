/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal

Ported to ATLAS from `D4Packing/Flags/Scalar/Coeffs24R1hi/Part3.lean` of the package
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
# The data of `q4R1hi`, rows 14–20

`dR1hi · q4R1hi` has integer coefficients in the rows 14–20, and they are those of `data_q4R1hi`; by
kernel reduction.
-/

namespace D4Packing.Scalar

/-- The rows 14–20 of `dR1hi · q4R1hi` are integers, those of `data_q4R1hi`. -/
theorem q4d_R1hi_part3 :
    okD dR1hi ((q4R1hi.drop 14).take 7) ((data_q4R1hi.drop 14).take 7) = true := by
  decide +kernel

end D4Packing.Scalar
