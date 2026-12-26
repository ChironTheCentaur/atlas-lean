/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r43Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r43DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r43DD1

/-! Class A row `low_t-0.4624-0.49_a-0.09-0.1.json` (sha256 `e6e11266b8b13dcf439ae5deb9014011aaf4931aa81cde6808b0b5d004bdc2ba`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.4624-0.49_a-0.09-0.1.json` pass on the stored matrix. -/
theorem r43dd_ok : r43dd.globOK = true ∧ (∀ k < 367, r43dd.colOK k = true) ∧
    ∀ i < 367, r43dd.rowOK i = true :=
  ⟨r43glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r43col0) r43col1) r43col2) r43col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r43row0) r43row1) r43row2) r43row3) r43row4) r43row5) r43row6) r43row7) r43row8) r43row9) r43row10) r43row11) r43row12) r43row13) r43row14) r43row15)⟩

/-- The column tiles of row `low_t-0.4624-0.49_a-0.09-0.1.json` agree with the stored matrix. -/
theorem r43tiles_ok :
    FastEng.tileOK 91 r43offS 0 3 r43cv r43PZ r43SC r43E r43Ml = true ∧
    FastEng.tileOK 91 r43offS 3 6 r43cv r43PZ r43SC r43E r43Ml = true ∧
    FastEng.tileOK 91 r43offS 6 9 r43cv r43PZ r43SC r43E r43Ml = true ∧
    FastEng.tileOK 91 r43offS 9 12 r43cv r43PZ r43SC r43E r43Ml = true ∧
    FastEng.tileOK 91 r43offS 12 16 r43cv r43PZ r43SC r43E r43Ml = true ∧
    FastEng.tileOK 91 r43offS 16 24 r43cv r43PZ r43SC r43E r43Ml = true :=
  ⟨r43tile0, r43tile1, r43tile2, r43tile3, r43tile4, r43tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
