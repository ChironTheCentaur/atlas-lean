/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r25Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r25DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r25DD1

/-! Class A row `low_t-0.4096-0.4624_a-0.1-0.12.json` (sha256 `ffc590d89681a686d6c69bf7bf3f31a9915aa08e0feec36b090c710dbde22a10`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.4096-0.4624_a-0.1-0.12.json` pass on the stored matrix. -/
theorem r25dd_ok : r25dd.globOK = true ∧ (∀ k < 367, r25dd.colOK k = true) ∧
    ∀ i < 367, r25dd.rowOK i = true :=
  ⟨r25glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r25col0) r25col1) r25col2) r25col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r25row0) r25row1) r25row2) r25row3) r25row4) r25row5) r25row6) r25row7) r25row8) r25row9) r25row10) r25row11) r25row12) r25row13) r25row14) r25row15)⟩

/-- The column tiles of row `low_t-0.4096-0.4624_a-0.1-0.12.json` agree with the stored matrix. -/
theorem r25tiles_ok :
    FastEng.tileOK 93 r25offS 0 3 r25cv r25PZ r25SC r25E r25Ml = true ∧
    FastEng.tileOK 93 r25offS 3 6 r25cv r25PZ r25SC r25E r25Ml = true ∧
    FastEng.tileOK 93 r25offS 6 9 r25cv r25PZ r25SC r25E r25Ml = true ∧
    FastEng.tileOK 93 r25offS 9 12 r25cv r25PZ r25SC r25E r25Ml = true ∧
    FastEng.tileOK 93 r25offS 12 16 r25cv r25PZ r25SC r25E r25Ml = true ∧
    FastEng.tileOK 93 r25offS 16 24 r25cv r25PZ r25SC r25E r25Ml = true :=
  ⟨r25tile0, r25tile1, r25tile2, r25tile3, r25tile4, r25tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
