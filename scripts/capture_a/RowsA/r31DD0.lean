/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r31Mat

/-! Class A row `low_t-0.4356-0.4489_a-0.0775-0.08.json`: dominance blocks, part 0. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

theorem r31glob : r31dd.globOK = true := by decide +kernel

theorem r31col0 : FastEng.blockOK r31dd.colOK 367 (92 * 0) 92 = true := by
  decide +kernel

theorem r31col1 : FastEng.blockOK r31dd.colOK 367 (92 * 1) 92 = true := by
  decide +kernel

theorem r31col2 : FastEng.blockOK r31dd.colOK 367 (92 * 2) 92 = true := by
  decide +kernel

theorem r31col3 : FastEng.blockOK r31dd.colOK 367 (92 * 3) 92 = true := by
  decide +kernel

theorem r31row0 : FastEng.blockOK r31dd.rowOK 367 (23 * 0) 23 = true := by
  decide +kernel

theorem r31row1 : FastEng.blockOK r31dd.rowOK 367 (23 * 1) 23 = true := by
  decide +kernel

theorem r31row2 : FastEng.blockOK r31dd.rowOK 367 (23 * 2) 23 = true := by
  decide +kernel

theorem r31row3 : FastEng.blockOK r31dd.rowOK 367 (23 * 3) 23 = true := by
  decide +kernel

theorem r31row4 : FastEng.blockOK r31dd.rowOK 367 (23 * 4) 23 = true := by
  decide +kernel

theorem r31row5 : FastEng.blockOK r31dd.rowOK 367 (23 * 5) 23 = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
