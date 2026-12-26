/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r15Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r15DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r15DD1

/-! Class A row `low_t-0.3844-0.4096_a-0.07-0.075.json` (sha256 `06059785c90023c851f329a1107692e86fab2d8e6c06d75bed669fff505c3293`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.3844-0.4096_a-0.07-0.075.json` pass on the stored matrix. -/
theorem r15dd_ok : r15dd.globOK = true ∧ (∀ k < 367, r15dd.colOK k = true) ∧
    ∀ i < 367, r15dd.rowOK i = true :=
  ⟨r15glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r15col0) r15col1) r15col2) r15col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r15row0) r15row1) r15row2) r15row3) r15row4) r15row5) r15row6) r15row7) r15row8) r15row9) r15row10) r15row11) r15row12) r15row13) r15row14) r15row15)⟩

/-- The column tiles of row `low_t-0.3844-0.4096_a-0.07-0.075.json` agree with the stored matrix. -/
theorem r15tiles_ok :
    FastEng.tileOK 92 r15offS 0 3 r15cv r15PZ r15SC r15E r15Ml = true ∧
    FastEng.tileOK 92 r15offS 3 6 r15cv r15PZ r15SC r15E r15Ml = true ∧
    FastEng.tileOK 92 r15offS 6 9 r15cv r15PZ r15SC r15E r15Ml = true ∧
    FastEng.tileOK 92 r15offS 9 12 r15cv r15PZ r15SC r15E r15Ml = true ∧
    FastEng.tileOK 92 r15offS 12 16 r15cv r15PZ r15SC r15E r15Ml = true ∧
    FastEng.tileOK 92 r15offS 16 24 r15cv r15PZ r15SC r15E r15Ml = true :=
  ⟨r15tile0, r15tile1, r15tile2, r15tile3, r15tile4, r15tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
