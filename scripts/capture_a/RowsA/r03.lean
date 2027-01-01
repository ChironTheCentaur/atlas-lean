/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r03Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r03DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r03DD1

/-! Class A row `low_t-0.36-0.4096_a-0.04-0.05.json` (sha256 `1157c2450761a4883613bb896abb1dce0cc9d1c27004b440a1f520bc9a792db2`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.36-0.4096_a-0.04-0.05.json` pass on the stored matrix. -/
theorem r03dd_ok : r03dd.globOK = true ∧ (∀ k < 367, r03dd.colOK k = true) ∧
    ∀ i < 367, r03dd.rowOK i = true :=
  ⟨r03glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r03col0) r03col1) r03col2) r03col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r03row0) r03row1) r03row2) r03row3) r03row4) r03row5) r03row6) r03row7) r03row8) r03row9) r03row10) r03row11) r03row12) r03row13) r03row14) r03row15)⟩

/-- The column tiles of row `low_t-0.36-0.4096_a-0.04-0.05.json` agree with the stored matrix. -/
theorem r03tiles_ok :
    FastEng.tileOK 93 r03offS 0 3 r03cv r03PZ r03SC r03E r03Ml = true ∧
    FastEng.tileOK 93 r03offS 3 6 r03cv r03PZ r03SC r03E r03Ml = true ∧
    FastEng.tileOK 93 r03offS 6 9 r03cv r03PZ r03SC r03E r03Ml = true ∧
    FastEng.tileOK 93 r03offS 9 12 r03cv r03PZ r03SC r03E r03Ml = true ∧
    FastEng.tileOK 93 r03offS 12 16 r03cv r03PZ r03SC r03E r03Ml = true ∧
    FastEng.tileOK 93 r03offS 16 24 r03cv r03PZ r03SC r03E r03Ml = true :=
  ⟨r03tile0, r03tile1, r03tile2, r03tile3, r03tile4, r03tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
