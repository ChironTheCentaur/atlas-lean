/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r32Mat

/-! Class A row `low_t-0.4356-0.4624_a-0.05-0.06.json`: dominance blocks, part 0. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

theorem r32glob : r32dd.globOK = true := by decide +kernel

theorem r32col0 : FastEng.blockOK r32dd.colOK 367 (92 * 0) 92 = true := by
  decide +kernel

theorem r32col1 : FastEng.blockOK r32dd.colOK 367 (92 * 1) 92 = true := by
  decide +kernel

theorem r32col2 : FastEng.blockOK r32dd.colOK 367 (92 * 2) 92 = true := by
  decide +kernel

theorem r32col3 : FastEng.blockOK r32dd.colOK 367 (92 * 3) 92 = true := by
  decide +kernel

theorem r32row0 : FastEng.blockOK r32dd.rowOK 367 (23 * 0) 23 = true := by
  decide +kernel

theorem r32row1 : FastEng.blockOK r32dd.rowOK 367 (23 * 1) 23 = true := by
  decide +kernel

theorem r32row2 : FastEng.blockOK r32dd.rowOK 367 (23 * 2) 23 = true := by
  decide +kernel

theorem r32row3 : FastEng.blockOK r32dd.rowOK 367 (23 * 3) 23 = true := by
  decide +kernel

theorem r32row4 : FastEng.blockOK r32dd.rowOK 367 (23 * 4) 23 = true := by
  decide +kernel

theorem r32row5 : FastEng.blockOK r32dd.rowOK 367 (23 * 5) 23 = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
