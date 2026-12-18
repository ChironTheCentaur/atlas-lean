/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r04Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r04DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r04DD1

/-! Class A row `low_t-0.36-0.4096_a-0.05-0.06.json` (sha256 `fb2bf633600ca149e836a7feabcf46b0c3855e4fcc63a11bb895029ce3c35c4d`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.36-0.4096_a-0.05-0.06.json` pass on the stored matrix. -/
theorem r04dd_ok : r04dd.globOK = true ∧ (∀ k < 367, r04dd.colOK k = true) ∧
    ∀ i < 367, r04dd.rowOK i = true :=
  ⟨r04glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r04col0) r04col1) r04col2) r04col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r04row0) r04row1) r04row2) r04row3) r04row4) r04row5) r04row6) r04row7) r04row8) r04row9) r04row10) r04row11) r04row12) r04row13) r04row14) r04row15)⟩

/-- The column tiles of row `low_t-0.36-0.4096_a-0.05-0.06.json` agree with the stored matrix. -/
theorem r04tiles_ok :
    FastEng.tileOK 95 r04offS 0 3 r04cv r04PZ r04SC r04E r04Ml = true ∧
    FastEng.tileOK 95 r04offS 3 6 r04cv r04PZ r04SC r04E r04Ml = true ∧
    FastEng.tileOK 95 r04offS 6 9 r04cv r04PZ r04SC r04E r04Ml = true ∧
    FastEng.tileOK 95 r04offS 9 12 r04cv r04PZ r04SC r04E r04Ml = true ∧
    FastEng.tileOK 95 r04offS 12 16 r04cv r04PZ r04SC r04E r04Ml = true ∧
    FastEng.tileOK 95 r04offS 16 24 r04cv r04PZ r04SC r04E r04Ml = true :=
  ⟨r04tile0, r04tile1, r04tile2, r04tile3, r04tile4, r04tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
