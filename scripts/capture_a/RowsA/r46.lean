/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r46Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r46DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r46DD1

/-! Class A row `low_t-0.4624-0.49_a-0.16-0.2.json` (sha256 `0ce0b7db882b544da213c249d40c73f5b89ed9702d4bb675f0672a85629b9625`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.4624-0.49_a-0.16-0.2.json` pass on the stored matrix. -/
theorem r46dd_ok : r46dd.globOK = true ∧ (∀ k < 367, r46dd.colOK k = true) ∧
    ∀ i < 367, r46dd.rowOK i = true :=
  ⟨r46glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r46col0) r46col1) r46col2) r46col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r46row0) r46row1) r46row2) r46row3) r46row4) r46row5) r46row6) r46row7) r46row8) r46row9) r46row10) r46row11) r46row12) r46row13) r46row14) r46row15)⟩

/-- The column tiles of row `low_t-0.4624-0.49_a-0.16-0.2.json` agree with the stored matrix. -/
theorem r46tiles_ok :
    FastEng.tileOK 91 r46offS 0 3 r46cv r46PZ r46SC r46E r46Ml = true ∧
    FastEng.tileOK 91 r46offS 3 6 r46cv r46PZ r46SC r46E r46Ml = true ∧
    FastEng.tileOK 91 r46offS 6 9 r46cv r46PZ r46SC r46E r46Ml = true ∧
    FastEng.tileOK 91 r46offS 9 12 r46cv r46PZ r46SC r46E r46Ml = true ∧
    FastEng.tileOK 91 r46offS 12 16 r46cv r46PZ r46SC r46E r46Ml = true ∧
    FastEng.tileOK 91 r46offS 16 24 r46cv r46PZ r46SC r46E r46Ml = true :=
  ⟨r46tile0, r46tile1, r46tile2, r46tile3, r46tile4, r46tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
