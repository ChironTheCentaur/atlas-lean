/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r06Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r06DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r06DD1

/-! Class A row `low_t-0.36-0.4096_a-0.065-0.07.json` (sha256 `a21db4344ab7b3a636f0d4d77494d2f3c9efb2ff045a85c88553b6e7f7575bc4`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.36-0.4096_a-0.065-0.07.json` pass on the stored matrix. -/
theorem r06dd_ok : r06dd.globOK = true ∧ (∀ k < 367, r06dd.colOK k = true) ∧
    ∀ i < 367, r06dd.rowOK i = true :=
  ⟨r06glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r06col0) r06col1) r06col2) r06col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r06row0) r06row1) r06row2) r06row3) r06row4) r06row5) r06row6) r06row7) r06row8) r06row9) r06row10) r06row11) r06row12) r06row13) r06row14) r06row15)⟩

/-- The column tiles of row `low_t-0.36-0.4096_a-0.065-0.07.json` agree with the stored matrix. -/
theorem r06tiles_ok :
    FastEng.tileOK 94 r06offS 0 3 r06cv r06PZ r06SC r06E r06Ml = true ∧
    FastEng.tileOK 94 r06offS 3 6 r06cv r06PZ r06SC r06E r06Ml = true ∧
    FastEng.tileOK 94 r06offS 6 9 r06cv r06PZ r06SC r06E r06Ml = true ∧
    FastEng.tileOK 94 r06offS 9 12 r06cv r06PZ r06SC r06E r06Ml = true ∧
    FastEng.tileOK 94 r06offS 12 16 r06cv r06PZ r06SC r06E r06Ml = true ∧
    FastEng.tileOK 94 r06offS 16 24 r06cv r06PZ r06SC r06E r06Ml = true :=
  ⟨r06tile0, r06tile1, r06tile2, r06tile3, r06tile4, r06tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
