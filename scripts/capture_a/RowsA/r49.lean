/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r49Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r49DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r49DD1

/-! Class A row `low_ladder_rho-0.6.json` (sha256 `118c6c3bef68946880b9333b4168404d0ffbf696cb6aacd5205347ff906620f0`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_ladder_rho-0.6.json` pass on the stored matrix. -/
theorem r49dd_ok : r49dd.globOK = true ∧ (∀ k < 367, r49dd.colOK k = true) ∧
    ∀ i < 367, r49dd.rowOK i = true :=
  ⟨r49glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r49col0) r49col1) r49col2) r49col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r49row0) r49row1) r49row2) r49row3) r49row4) r49row5) r49row6) r49row7) r49row8) r49row9) r49row10) r49row11) r49row12) r49row13) r49row14) r49row15)⟩

/-- The column tiles of row `low_ladder_rho-0.6.json` agree with the stored matrix. -/
theorem r49tiles_ok :
    FastEng.tileOK 84 r49offS 0 3 r49cv r49PZ r49SC r49E r49Ml = true ∧
    FastEng.tileOK 84 r49offS 3 6 r49cv r49PZ r49SC r49E r49Ml = true ∧
    FastEng.tileOK 84 r49offS 6 9 r49cv r49PZ r49SC r49E r49Ml = true ∧
    FastEng.tileOK 84 r49offS 9 12 r49cv r49PZ r49SC r49E r49Ml = true ∧
    FastEng.tileOK 84 r49offS 12 16 r49cv r49PZ r49SC r49E r49Ml = true ∧
    FastEng.tileOK 84 r49offS 16 24 r49cv r49PZ r49SC r49E r49Ml = true :=
  ⟨r49tile0, r49tile1, r49tile2, r49tile3, r49tile4, r49tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
