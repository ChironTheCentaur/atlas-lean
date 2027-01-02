/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.RootLeaf0Mid

set_option autoImplicit false

-- Negative control: the two checkpoints differ.
example : D4Packing.Scalar.Dep.Root.midLit5 ≠ D4Packing.Scalar.Dep.Root.midLit10 := by
  decide +kernel
