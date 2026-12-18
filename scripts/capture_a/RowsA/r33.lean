/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r33Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r33DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r33DD1

/-! Class A row `low_t-0.4489-0.4624_a-0.075-0.08.json` (sha256 `3125e894fb6e7e528091f4fb6e9df512a8e4e1cd198e675458bed6dcad27d0e4`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.4489-0.4624_a-0.075-0.08.json` pass on the stored matrix. -/
theorem r33dd_ok : r33dd.globOK = true ∧ (∀ k < 367, r33dd.colOK k = true) ∧
    ∀ i < 367, r33dd.rowOK i = true :=
  ⟨r33glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r33col0) r33col1) r33col2) r33col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r33row0) r33row1) r33row2) r33row3) r33row4) r33row5) r33row6) r33row7) r33row8) r33row9) r33row10) r33row11) r33row12) r33row13) r33row14) r33row15)⟩

/-- The column tiles of row `low_t-0.4489-0.4624_a-0.075-0.08.json` agree with the stored matrix. -/
theorem r33tiles_ok :
    FastEng.tileOK 94 r33offS 0 3 r33cv r33PZ r33SC r33E r33Ml = true ∧
    FastEng.tileOK 94 r33offS 3 6 r33cv r33PZ r33SC r33E r33Ml = true ∧
    FastEng.tileOK 94 r33offS 6 9 r33cv r33PZ r33SC r33E r33Ml = true ∧
    FastEng.tileOK 94 r33offS 9 12 r33cv r33PZ r33SC r33E r33Ml = true ∧
    FastEng.tileOK 94 r33offS 12 16 r33cv r33PZ r33SC r33E r33Ml = true ∧
    FastEng.tileOK 94 r33offS 16 24 r33cv r33PZ r33SC r33E r33Ml = true :=
  ⟨r33tile0, r33tile1, r33tile2, r33tile3, r33tile4, r33tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
