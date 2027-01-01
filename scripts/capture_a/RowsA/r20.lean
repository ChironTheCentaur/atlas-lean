/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r20Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r20DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r20DD1

/-! Class A row `low_t-0.4096-0.4624_a-0.06-0.065.json` (sha256 `313060692c2b7bd178ad10a4ce537378bdd64286ca1706598fe974215422af7a`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.4096-0.4624_a-0.06-0.065.json` pass on the stored matrix. -/
theorem r20dd_ok : r20dd.globOK = true ∧ (∀ k < 367, r20dd.colOK k = true) ∧
    ∀ i < 367, r20dd.rowOK i = true :=
  ⟨r20glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r20col0) r20col1) r20col2) r20col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r20row0) r20row1) r20row2) r20row3) r20row4) r20row5) r20row6) r20row7) r20row8) r20row9) r20row10) r20row11) r20row12) r20row13) r20row14) r20row15)⟩

/-- The column tiles of row `low_t-0.4096-0.4624_a-0.06-0.065.json` agree with the stored matrix. -/
theorem r20tiles_ok :
    FastEng.tileOK 95 r20offS 0 3 r20cv r20PZ r20SC r20E r20Ml = true ∧
    FastEng.tileOK 95 r20offS 3 6 r20cv r20PZ r20SC r20E r20Ml = true ∧
    FastEng.tileOK 95 r20offS 6 9 r20cv r20PZ r20SC r20E r20Ml = true ∧
    FastEng.tileOK 95 r20offS 9 12 r20cv r20PZ r20SC r20E r20Ml = true ∧
    FastEng.tileOK 95 r20offS 12 16 r20cv r20PZ r20SC r20E r20Ml = true ∧
    FastEng.tileOK 95 r20offS 16 24 r20cv r20PZ r20SC r20E r20Ml = true :=
  ⟨r20tile0, r20tile1, r20tile2, r20tile3, r20tile4, r20tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
