/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal

Ported to ATLAS from `D4Packing/Flags/Scalar/IntegralTestValues.lean` of the package
`sphere-packing-dimension-4-lean` (doi:10.5281/zenodo.25255650, Apache-2.0). Its declarations,
unchanged, are in `IntegralTestColumn`, which joins it with the package's `IntegralTestValues`,
`BernsteinBasis`, `ListMatrix` and `IntegralTestColumn` files; this module re-exports them.
-/

module

public import Mathlib
public import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.IntegralTestColumn

/-!
# `IntegralTestValues` of the scalar integral test

The package's `Flags/Scalar/IntegralTestValues.lean`. Its declarations are those of the joined module
`IntegralTestColumn` (one copy of each, so the scalar-tree checks and the port share them).
-/
