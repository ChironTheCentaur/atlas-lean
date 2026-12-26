/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r02Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r02DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r02DD1

/-! Class A row `low_t-0.36-0.4096_a-0.015-0.04.json` (sha256 `770e081e554b271c6105349e8191f17d70511354bb6d80874d64485e081c3eb0`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.36-0.4096_a-0.015-0.04.json` pass on the stored matrix. -/
theorem r02dd_ok : r02dd.globOK = true ∧ (∀ k < 367, r02dd.colOK k = true) ∧
    ∀ i < 367, r02dd.rowOK i = true :=
  ⟨r02glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r02col0) r02col1) r02col2) r02col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r02row0) r02row1) r02row2) r02row3) r02row4) r02row5) r02row6) r02row7) r02row8) r02row9) r02row10) r02row11) r02row12) r02row13) r02row14) r02row15)⟩

/-- The column tiles of row `low_t-0.36-0.4096_a-0.015-0.04.json` agree with the stored matrix. -/
theorem r02tiles_ok :
    FastEng.tileOK 92 r02offS 0 3 r02cv r02PZ r02SC r02E r02Ml = true ∧
    FastEng.tileOK 92 r02offS 3 6 r02cv r02PZ r02SC r02E r02Ml = true ∧
    FastEng.tileOK 92 r02offS 6 9 r02cv r02PZ r02SC r02E r02Ml = true ∧
    FastEng.tileOK 92 r02offS 9 12 r02cv r02PZ r02SC r02E r02Ml = true ∧
    FastEng.tileOK 92 r02offS 12 16 r02cv r02PZ r02SC r02E r02Ml = true ∧
    FastEng.tileOK 92 r02offS 16 24 r02cv r02PZ r02SC r02E r02Ml = true :=
  ⟨r02tile0, r02tile1, r02tile2, r02tile3, r02tile4, r02tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
