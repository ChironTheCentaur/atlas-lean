/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAPack

open SpherePackingDimensionFour.Capture

-- Positions of the coordinates and a small pack.
example : xPos 0 0 = 67 ∧ xPos 0 1 = 91 ∧ xPos 1 0 = 91 ∧ xPos 22 23 = 366 := by decide +kernel
example : (VE.add VE.e0 (VE.smul (-2) (VE.al 1))).pkP 1 = (1, 2 * 2 ^ 68) := by decide +kernel
