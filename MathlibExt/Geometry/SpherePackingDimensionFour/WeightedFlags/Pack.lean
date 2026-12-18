/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal

Ported to ATLAS from `D4Packing/Flags/Scalar/Pack.lean` of the package
`sphere-packing-dimension-4-lean` (doi:10.5281/zenodo.25255650, Apache-2.0), release `v1` of
the deposit (`Downloads.zip` sha256 `48ee4eb0…9580`). Modifications: the file is made a
`module` with its imports renamed to their ATLAS paths, `maxHeartbeats` options are removed and
long lines are wrapped; any other change is listed in the PR's `patches/`.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.Bern2

@[expose] public section

set_option autoImplicit false

/-!
# Integer data packed into one natural number

The integer coefficients of the sign tests of Appendix A.5 are stored as one natural number each, a
single literal that elaborates fast. An entry `c` is stored as `c + 2^(W−1)` in `W` bits, the first
entry in the lowest bits. The decoded lists are only inputs of the sign tests, whose soundness does
not depend on where their input comes from.
-/

namespace D4Packing.Scalar

/-- The list of `k` entries of width `W` read from `N`, lowest bits first. -/
def unpackList (W : ℕ) : ℕ → ℕ → List ℤ
  | 0, _ => []
  | k + 1, N => ((N &&& (2 ^ W - 1) : ℕ) - (2 ^ (W - 1) : ℕ) : ℤ) :: unpackList W k (N >>> W)

/-- The natural number whose base-`2²⁵⁶` digits, most significant first, are `ws`. The long
literals of the data files are written as `natWords` of hexadecimal pieces of at most 64 digits, so
that no line exceeds 100 columns (ATLAS port; not in the package). -/
def natWords (ws : List ℕ) : ℕ := ws.foldl (fun a w => a * 2 ^ 256 + w) 0

end D4Packing.Scalar
