/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r01Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r01DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r01DD1

/-! Class A row `low_t-0.36-0.3844_a-0.07-0.075.json` (sha256 `039d7ed0190ecf8c985e5ecb6756c9716a37e21bbd80fb744b56fb02a5d4a4b2`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.36-0.3844_a-0.07-0.075.json` pass on the stored matrix. -/
theorem r01dd_ok : r01dd.globOK = true ∧ (∀ k < 367, r01dd.colOK k = true) ∧
    ∀ i < 367, r01dd.rowOK i = true :=
  ⟨r01glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r01col0) r01col1) r01col2) r01col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r01row0) r01row1) r01row2) r01row3) r01row4) r01row5) r01row6) r01row7) r01row8) r01row9) r01row10) r01row11) r01row12) r01row13) r01row14) r01row15)⟩

/-- The column tiles of row `low_t-0.36-0.3844_a-0.07-0.075.json` agree with the stored matrix. -/
theorem r01tiles_ok :
    FastEng.tileOK 91 r01offS 0 3 r01cv r01PZ r01SC r01E r01Ml = true ∧
    FastEng.tileOK 91 r01offS 3 6 r01cv r01PZ r01SC r01E r01Ml = true ∧
    FastEng.tileOK 91 r01offS 6 9 r01cv r01PZ r01SC r01E r01Ml = true ∧
    FastEng.tileOK 91 r01offS 9 12 r01cv r01PZ r01SC r01E r01Ml = true ∧
    FastEng.tileOK 91 r01offS 12 16 r01cv r01PZ r01SC r01E r01Ml = true ∧
    FastEng.tileOK 91 r01offS 16 24 r01cv r01PZ r01SC r01E r01Ml = true :=
  ⟨r01tile0, r01tile1, r01tile2, r01tile3, r01tile4, r01tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
