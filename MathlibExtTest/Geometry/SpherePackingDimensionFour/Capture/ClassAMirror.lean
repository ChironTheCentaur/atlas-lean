/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAMirror

open SpherePackingDimensionFour.Capture

-- The index of the upper triangle and the integer inner products.
example : triIdx 0 0 = 0 ∧ triIdx 0 23 = 23 ∧ triIdx 1 1 = 24 ∧ triIdx 23 23 = 299 := by
  decide +kernel
example : uu4 0 0 = 4 ∧ uu4 0 1 = -4 := by decide +kernel
