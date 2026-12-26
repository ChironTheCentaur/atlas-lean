/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r50Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r50DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r50DD1

/-! Class A row `low_ladder_rho-0.45.json` (sha256 `405fe925313835b6609c38f0726bb3fc2634104be3deac0e969eb76b685c5c94`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_ladder_rho-0.45.json` pass on the stored matrix. -/
theorem r50dd_ok : r50dd.globOK = true ∧ (∀ k < 367, r50dd.colOK k = true) ∧
    ∀ i < 367, r50dd.rowOK i = true :=
  ⟨r50glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r50col0) r50col1) r50col2) r50col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r50row0) r50row1) r50row2) r50row3) r50row4) r50row5) r50row6) r50row7) r50row8) r50row9) r50row10) r50row11) r50row12) r50row13) r50row14) r50row15)⟩

/-- The column tiles of row `low_ladder_rho-0.45.json` agree with the stored matrix. -/
theorem r50tiles_ok :
    FastEng.tileOK 86 r50offS 0 3 r50cv r50PZ r50SC r50E r50Ml = true ∧
    FastEng.tileOK 86 r50offS 3 6 r50cv r50PZ r50SC r50E r50Ml = true ∧
    FastEng.tileOK 86 r50offS 6 9 r50cv r50PZ r50SC r50E r50Ml = true ∧
    FastEng.tileOK 86 r50offS 9 12 r50cv r50PZ r50SC r50E r50Ml = true ∧
    FastEng.tileOK 86 r50offS 12 16 r50cv r50PZ r50SC r50E r50Ml = true ∧
    FastEng.tileOK 86 r50offS 16 24 r50cv r50PZ r50SC r50E r50Ml = true :=
  ⟨r50tile0, r50tile1, r50tile2, r50tile3, r50tile4, r50tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
