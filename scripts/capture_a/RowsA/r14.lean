/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r14Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r14DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r14DD1

/-! Class A row `low_t-0.36-0.4096_a-0.3-0.4096.json` (sha256 `f8060c93f2d930dc623989d819177ee4d878663edc8107f459cea6165deb716c`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.36-0.4096_a-0.3-0.4096.json` pass on the stored matrix. -/
theorem r14dd_ok : r14dd.globOK = true ∧ (∀ k < 367, r14dd.colOK k = true) ∧
    ∀ i < 367, r14dd.rowOK i = true :=
  ⟨r14glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r14col0) r14col1) r14col2) r14col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r14row0) r14row1) r14row2) r14row3) r14row4) r14row5) r14row6) r14row7) r14row8) r14row9) r14row10) r14row11) r14row12) r14row13) r14row14) r14row15)⟩

/-- The column tiles of row `low_t-0.36-0.4096_a-0.3-0.4096.json` agree with the stored matrix. -/
theorem r14tiles_ok :
    FastEng.tileOK 88 r14offS 0 3 r14cv r14PZ r14SC r14E r14Ml = true ∧
    FastEng.tileOK 88 r14offS 3 6 r14cv r14PZ r14SC r14E r14Ml = true ∧
    FastEng.tileOK 88 r14offS 6 9 r14cv r14PZ r14SC r14E r14Ml = true ∧
    FastEng.tileOK 88 r14offS 9 12 r14cv r14PZ r14SC r14E r14Ml = true ∧
    FastEng.tileOK 88 r14offS 12 16 r14cv r14PZ r14SC r14E r14Ml = true ∧
    FastEng.tileOK 88 r14offS 16 24 r14cv r14PZ r14SC r14E r14Ml = true :=
  ⟨r14tile0, r14tile1, r14tile2, r14tile3, r14tile4, r14tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
