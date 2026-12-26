/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r16Mat

/-! Class A row `low_t-0.4096-0.4356_a-0.05-0.06.json`: dominance blocks, part 0. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

theorem r16glob : r16dd.globOK = true := by decide +kernel

theorem r16col0 : FastEng.blockOK r16dd.colOK 367 (92 * 0) 92 = true := by
  decide +kernel

theorem r16col1 : FastEng.blockOK r16dd.colOK 367 (92 * 1) 92 = true := by
  decide +kernel

theorem r16col2 : FastEng.blockOK r16dd.colOK 367 (92 * 2) 92 = true := by
  decide +kernel

theorem r16col3 : FastEng.blockOK r16dd.colOK 367 (92 * 3) 92 = true := by
  decide +kernel

theorem r16row0 : FastEng.blockOK r16dd.rowOK 367 (23 * 0) 23 = true := by
  decide +kernel

theorem r16row1 : FastEng.blockOK r16dd.rowOK 367 (23 * 1) 23 = true := by
  decide +kernel

theorem r16row2 : FastEng.blockOK r16dd.rowOK 367 (23 * 2) 23 = true := by
  decide +kernel

theorem r16row3 : FastEng.blockOK r16dd.rowOK 367 (23 * 3) 23 = true := by
  decide +kernel

theorem r16row4 : FastEng.blockOK r16dd.rowOK 367 (23 * 4) 23 = true := by
  decide +kernel

theorem r16row5 : FastEng.blockOK r16dd.rowOK 367 (23 * 5) 23 = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
