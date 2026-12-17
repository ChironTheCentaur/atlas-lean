/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAEnc

open SpherePackingDimensionFour.Capture

-- The codes of the forms, the signed integers and the permutation table.
example : nameOf (24 * 1 + 2) = .cap 1 2 := by decide +kernel
example : nameOf (576 * 3 + 5) = .defect 5 := by decide +kernel
example : nameOf (576 * 11) = .sigma := by decide +kernel
example : zzI 7 = -3 ∧ zzI 8 = 4 := by decide +kernel
example : g0Tab.length = 48 ∧ g0Tab.all (fun p => p.length == 24 && p.head? == some 0) = true := by
  decide +kernel
