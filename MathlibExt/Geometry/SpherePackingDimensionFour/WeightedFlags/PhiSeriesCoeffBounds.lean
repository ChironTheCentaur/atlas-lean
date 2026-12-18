/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal

Ported to ATLAS from `D4Packing/Flags/Scalar/LemmaA1Bounds.lean` of the package
`sphere-packing-dimension-4-lean` (doi:10.5281/zenodo.25255650, Apache-2.0), release `v1` of
the deposit (`Downloads.zip` sha256 `48ee4eb0…9580`). Modifications: the file is made a
`module` with its imports renamed to their ATLAS paths, `maxHeartbeats` options are removed and
long lines are wrapped; any other change is listed in the PR's `patches/`.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.PhiSeriesCoeffs
public import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.IntegralTest

@[expose] public section

set_option autoImplicit false

/-!
# The bounds `q_j⁺` of Lemma A.1

For `j ≤ ν = 42`, the certificate package's bound `q_j⁺` (`Dep.qplus 42 j`, computed with `π₋` and
`π₊`) is at least the rational upper bound `qHi j` of `q_j`, by a kernel comparison of 43 rational
numbers; so `q_j ≤ q_j⁺`, the upper bound of Lemma A.1, for the bound used by the certificate
package.
-/

namespace D4Packing.Scalar

/-- `qHi j ≤ q_j⁺` for `j ≤ 42`, with `q_j⁺` as computed by the certificate package. -/
theorem qHi_le_qplus_chk : (List.range 43).all (fun n =>
    decide (qHi n ≤ Dep.qplus 42 n)) = true := by
  decide +kernel

end D4Packing.Scalar
