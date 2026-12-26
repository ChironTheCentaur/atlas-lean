/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r34Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r34DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r34DD1

/-! Class A row `low_t-0.4624-0.49_a-0.019-0.04.json` (sha256 `287351c67db32398cb15d4d189224bb0c80d756529e6f82d9529dba7f12892f2`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.4624-0.49_a-0.019-0.04.json` pass on the stored matrix. -/
theorem r34dd_ok : r34dd.globOK = true ∧ (∀ k < 367, r34dd.colOK k = true) ∧
    ∀ i < 367, r34dd.rowOK i = true :=
  ⟨r34glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r34col0) r34col1) r34col2) r34col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r34row0) r34row1) r34row2) r34row3) r34row4) r34row5) r34row6) r34row7) r34row8) r34row9) r34row10) r34row11) r34row12) r34row13) r34row14) r34row15)⟩

/-- The column tiles of row `low_t-0.4624-0.49_a-0.019-0.04.json` agree with the stored matrix. -/
theorem r34tiles_ok :
    FastEng.tileOK 91 r34offS 0 3 r34cv r34PZ r34SC r34E r34Ml = true ∧
    FastEng.tileOK 91 r34offS 3 6 r34cv r34PZ r34SC r34E r34Ml = true ∧
    FastEng.tileOK 91 r34offS 6 9 r34cv r34PZ r34SC r34E r34Ml = true ∧
    FastEng.tileOK 91 r34offS 9 12 r34cv r34PZ r34SC r34E r34Ml = true ∧
    FastEng.tileOK 91 r34offS 12 16 r34cv r34PZ r34SC r34E r34Ml = true ∧
    FastEng.tileOK 91 r34offS 16 24 r34cv r34PZ r34SC r34E r34Ml = true :=
  ⟨r34tile0, r34tile1, r34tile2, r34tile3, r34tile4, r34tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
