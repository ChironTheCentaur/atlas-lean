/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAZ

open SpherePackingDimensionFour.Capture

-- Routing into the accumulator tree: one term lands on its key only.
example : (accOf 1 [(VE.al 0, [(3, VE.e0)])]).getD 67 (0, 0) = (3, 0) := by decide +kernel
example : (accOf 1 [(VE.al 0, [(3, VE.e0)])]).getD 66 (0, 0) = (0, 0) := by decide +kernel
example : (accOf 1 [(VE.al 0, [(3, VE.e0)])]).length = 512 := by decide +kernel
