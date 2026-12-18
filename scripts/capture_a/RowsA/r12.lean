/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r12Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r12DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r12DD1

/-! Class A row `low_t-0.36-0.4096_a-0.16-0.2.json` (sha256 `7242908fbb1cc90217d081bca1e7ef87a67a9a6e6533325d84f3a31ea957c488`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.36-0.4096_a-0.16-0.2.json` pass on the stored matrix. -/
theorem r12dd_ok : r12dd.globOK = true ∧ (∀ k < 367, r12dd.colOK k = true) ∧
    ∀ i < 367, r12dd.rowOK i = true :=
  ⟨r12glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r12col0) r12col1) r12col2) r12col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r12row0) r12row1) r12row2) r12row3) r12row4) r12row5) r12row6) r12row7) r12row8) r12row9) r12row10) r12row11) r12row12) r12row13) r12row14) r12row15)⟩

/-- The column tiles of row `low_t-0.36-0.4096_a-0.16-0.2.json` agree with the stored matrix. -/
theorem r12tiles_ok :
    FastEng.tileOK 90 r12offS 0 3 r12cv r12PZ r12SC r12E r12Ml = true ∧
    FastEng.tileOK 90 r12offS 3 6 r12cv r12PZ r12SC r12E r12Ml = true ∧
    FastEng.tileOK 90 r12offS 6 9 r12cv r12PZ r12SC r12E r12Ml = true ∧
    FastEng.tileOK 90 r12offS 9 12 r12cv r12PZ r12SC r12E r12Ml = true ∧
    FastEng.tileOK 90 r12offS 12 16 r12cv r12PZ r12SC r12E r12Ml = true ∧
    FastEng.tileOK 90 r12offS 16 24 r12cv r12PZ r12SC r12E r12Ml = true :=
  ⟨r12tile0, r12tile1, r12tile2, r12tile3, r12tile4, r12tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
