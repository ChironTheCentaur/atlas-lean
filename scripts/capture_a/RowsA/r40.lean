/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r40Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r40DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r40DD1

/-! Class A row `low_t-0.4624-0.49_a-0.075-0.08.json` (sha256 `1039f532c9ff5ac85a1788a8e4dd8cc5850a4dd9326cbeb045aef98a201b6180`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.4624-0.49_a-0.075-0.08.json` pass on the stored matrix. -/
theorem r40dd_ok : r40dd.globOK = true ∧ (∀ k < 367, r40dd.colOK k = true) ∧
    ∀ i < 367, r40dd.rowOK i = true :=
  ⟨r40glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r40col0) r40col1) r40col2) r40col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r40row0) r40row1) r40row2) r40row3) r40row4) r40row5) r40row6) r40row7) r40row8) r40row9) r40row10) r40row11) r40row12) r40row13) r40row14) r40row15)⟩

/-- The column tiles of row `low_t-0.4624-0.49_a-0.075-0.08.json` agree with the stored matrix. -/
theorem r40tiles_ok :
    FastEng.tileOK 89 r40offS 0 3 r40cv r40PZ r40SC r40E r40Ml = true ∧
    FastEng.tileOK 89 r40offS 3 6 r40cv r40PZ r40SC r40E r40Ml = true ∧
    FastEng.tileOK 89 r40offS 6 9 r40cv r40PZ r40SC r40E r40Ml = true ∧
    FastEng.tileOK 89 r40offS 9 12 r40cv r40PZ r40SC r40E r40Ml = true ∧
    FastEng.tileOK 89 r40offS 12 16 r40cv r40PZ r40SC r40E r40Ml = true ∧
    FastEng.tileOK 89 r40offS 16 24 r40cv r40PZ r40SC r40E r40Ml = true :=
  ⟨r40tile0, r40tile1, r40tile2, r40tile3, r40tile4, r40tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
