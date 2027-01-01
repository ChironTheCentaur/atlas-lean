/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r19Mat

/-! Class A row `low_t-0.4096-0.4624_a-0.04-0.05.json`: dominance blocks, part 0. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

theorem r19glob : r19dd.globOK = true := by decide +kernel

theorem r19col0 : FastEng.blockOK r19dd.colOK 367 (92 * 0) 92 = true := by
  decide +kernel

theorem r19col1 : FastEng.blockOK r19dd.colOK 367 (92 * 1) 92 = true := by
  decide +kernel

theorem r19col2 : FastEng.blockOK r19dd.colOK 367 (92 * 2) 92 = true := by
  decide +kernel

theorem r19col3 : FastEng.blockOK r19dd.colOK 367 (92 * 3) 92 = true := by
  decide +kernel

theorem r19row0 : FastEng.blockOK r19dd.rowOK 367 (23 * 0) 23 = true := by
  decide +kernel

theorem r19row1 : FastEng.blockOK r19dd.rowOK 367 (23 * 1) 23 = true := by
  decide +kernel

theorem r19row2 : FastEng.blockOK r19dd.rowOK 367 (23 * 2) 23 = true := by
  decide +kernel

theorem r19row3 : FastEng.blockOK r19dd.rowOK 367 (23 * 3) 23 = true := by
  decide +kernel

theorem r19row4 : FastEng.blockOK r19dd.rowOK 367 (23 * 4) 23 = true := by
  decide +kernel

theorem r19row5 : FastEng.blockOK r19dd.rowOK 367 (23 * 5) 23 = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
