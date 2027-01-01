/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r05Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r05DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r05DD1

/-! Class A row `low_t-0.36-0.4096_a-0.06-0.065.json` (sha256 `85e97d5d74b4b8939ac61cf26e04f2ac8fab7e5f42a7152ec159fd2122c060e7`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.36-0.4096_a-0.06-0.065.json` pass on the stored matrix. -/
theorem r05dd_ok : r05dd.globOK = true ∧ (∀ k < 367, r05dd.colOK k = true) ∧
    ∀ i < 367, r05dd.rowOK i = true :=
  ⟨r05glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r05col0) r05col1) r05col2) r05col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r05row0) r05row1) r05row2) r05row3) r05row4) r05row5) r05row6) r05row7) r05row8) r05row9) r05row10) r05row11) r05row12) r05row13) r05row14) r05row15)⟩

/-- The column tiles of row `low_t-0.36-0.4096_a-0.06-0.065.json` agree with the stored matrix. -/
theorem r05tiles_ok :
    FastEng.tileOK 94 r05offS 0 3 r05cv r05PZ r05SC r05E r05Ml = true ∧
    FastEng.tileOK 94 r05offS 3 6 r05cv r05PZ r05SC r05E r05Ml = true ∧
    FastEng.tileOK 94 r05offS 6 9 r05cv r05PZ r05SC r05E r05Ml = true ∧
    FastEng.tileOK 94 r05offS 9 12 r05cv r05PZ r05SC r05E r05Ml = true ∧
    FastEng.tileOK 94 r05offS 12 16 r05cv r05PZ r05SC r05E r05Ml = true ∧
    FastEng.tileOK 94 r05offS 16 24 r05cv r05PZ r05SC r05E r05Ml = true :=
  ⟨r05tile0, r05tile1, r05tile2, r05tile3, r05tile4, r05tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
