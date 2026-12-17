/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.IntegralTest

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.WeightedFlags.IntegralTest

open D4Packing.Scalar.Dep

-- The field `scalar` of Jaswal's certificate checks is the closed test at order `42`.
example : D4Packing.Scalar.Ineq25Check = (ineq25Test 42 = true) := rfl

-- `bin` is the binomial coefficient on small values.
example : bin 10 3 = 120 ∧ bin 6 0 = 1 := by decide +kernel

-- Polynomial arithmetic on coefficient lists: `(1 + X)² = 1 + 2X + X²`.
example : ppow [1, 1] 2 = [1, 2, 1] := by decide +kernel

-- A one-entry tensor with a nonnegative coefficient passes its box with no miss.
example : boxMissedC [[1]] 0 0 0 0 1 1 = some 0 := by decide +kernel

-- A negative coefficient whose integral bound is negative fails at a corner.
example : boxMissedC [[-1]] 0 0 0 0 1 1 = none := by decide +kernel

end MathlibExtTest.Geometry.SpherePackingDimensionFour.WeightedFlags.IntegralTest
