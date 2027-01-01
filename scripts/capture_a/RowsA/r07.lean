/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r07Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r07DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r07DD1

/-! Class A row `low_t-0.36-0.4096_a-0.075-0.08.json` (sha256 `aee2d22bab0797385d25329513ce46af4e8b5b3e77586f9de076e7e59a78d46e`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.36-0.4096_a-0.075-0.08.json` pass on the stored matrix. -/
theorem r07dd_ok : r07dd.globOK = true ∧ (∀ k < 367, r07dd.colOK k = true) ∧
    ∀ i < 367, r07dd.rowOK i = true :=
  ⟨r07glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r07col0) r07col1) r07col2) r07col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r07row0) r07row1) r07row2) r07row3) r07row4) r07row5) r07row6) r07row7) r07row8) r07row9) r07row10) r07row11) r07row12) r07row13) r07row14) r07row15)⟩

/-- The column tiles of row `low_t-0.36-0.4096_a-0.075-0.08.json` agree with the stored matrix. -/
theorem r07tiles_ok :
    FastEng.tileOK 95 r07offS 0 3 r07cv r07PZ r07SC r07E r07Ml = true ∧
    FastEng.tileOK 95 r07offS 3 6 r07cv r07PZ r07SC r07E r07Ml = true ∧
    FastEng.tileOK 95 r07offS 6 9 r07cv r07PZ r07SC r07E r07Ml = true ∧
    FastEng.tileOK 95 r07offS 9 12 r07cv r07PZ r07SC r07E r07Ml = true ∧
    FastEng.tileOK 95 r07offS 12 16 r07cv r07PZ r07SC r07E r07Ml = true ∧
    FastEng.tileOK 95 r07offS 16 24 r07cv r07PZ r07SC r07E r07Ml = true :=
  ⟨r07tile0, r07tile1, r07tile2, r07tile3, r07tile4, r07tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
