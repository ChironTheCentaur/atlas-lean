/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal

Ported to ATLAS from `D4Packing/Flags/Scalar/Coeffs24R1lo/Part5.lean` of the package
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
# The data of `q4R1lo`, rows 28–34

`dR1lo · q4R1lo` has integer coefficients in the rows 28–34, and they are those of `data_q4R1lo`; by
kernel reduction.
-/

namespace D4Packing.Scalar

/-- The rows 28–34 of `dR1lo · q4R1lo` are integers, those of `data_q4R1lo`. -/
theorem q4d_R1lo_part5 :
    okD dR1lo ((q4R1lo.drop 28).take 7) ((data_q4R1lo.drop 28).take 7) = true := by
  decide +kernel

end D4Packing.Scalar
