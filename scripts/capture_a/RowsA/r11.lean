/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r11Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r11DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r11DD1

/-! Class A row `low_t-0.36-0.4096_a-0.12-0.16.json` (sha256 `14ddd1d0a1b33ed66791fac723cac1aa16d61512639f698343d364c3e8be15ee`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.36-0.4096_a-0.12-0.16.json` pass on the stored matrix. -/
theorem r11dd_ok : r11dd.globOK = true ∧ (∀ k < 367, r11dd.colOK k = true) ∧
    ∀ i < 367, r11dd.rowOK i = true :=
  ⟨r11glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r11col0) r11col1) r11col2) r11col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r11row0) r11row1) r11row2) r11row3) r11row4) r11row5) r11row6) r11row7) r11row8) r11row9) r11row10) r11row11) r11row12) r11row13) r11row14) r11row15)⟩

/-- The column tiles of row `low_t-0.36-0.4096_a-0.12-0.16.json` agree with the stored matrix. -/
theorem r11tiles_ok :
    FastEng.tileOK 91 r11offS 0 3 r11cv r11PZ r11SC r11E r11Ml = true ∧
    FastEng.tileOK 91 r11offS 3 6 r11cv r11PZ r11SC r11E r11Ml = true ∧
    FastEng.tileOK 91 r11offS 6 9 r11cv r11PZ r11SC r11E r11Ml = true ∧
    FastEng.tileOK 91 r11offS 9 12 r11cv r11PZ r11SC r11E r11Ml = true ∧
    FastEng.tileOK 91 r11offS 12 16 r11cv r11PZ r11SC r11E r11Ml = true ∧
    FastEng.tileOK 91 r11offS 16 24 r11cv r11PZ r11SC r11E r11Ml = true :=
  ⟨r11tile0, r11tile1, r11tile2, r11tile3, r11tile4, r11tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
