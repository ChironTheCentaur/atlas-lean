/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r21Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r21DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r21DD1

/-! Class A row `low_t-0.4096-0.4624_a-0.065-0.07.json` (sha256 `7d6d22105d2dcf1f83115da7547702d8c1b755d3f64cd8ef16b033b62fa2c657`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.4096-0.4624_a-0.065-0.07.json` pass on the stored matrix. -/
theorem r21dd_ok : r21dd.globOK = true ∧ (∀ k < 367, r21dd.colOK k = true) ∧
    ∀ i < 367, r21dd.rowOK i = true :=
  ⟨r21glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r21col0) r21col1) r21col2) r21col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r21row0) r21row1) r21row2) r21row3) r21row4) r21row5) r21row6) r21row7) r21row8) r21row9) r21row10) r21row11) r21row12) r21row13) r21row14) r21row15)⟩

/-- The column tiles of row `low_t-0.4096-0.4624_a-0.065-0.07.json` agree with the stored matrix. -/
theorem r21tiles_ok :
    FastEng.tileOK 95 r21offS 0 3 r21cv r21PZ r21SC r21E r21Ml = true ∧
    FastEng.tileOK 95 r21offS 3 6 r21cv r21PZ r21SC r21E r21Ml = true ∧
    FastEng.tileOK 95 r21offS 6 9 r21cv r21PZ r21SC r21E r21Ml = true ∧
    FastEng.tileOK 95 r21offS 9 12 r21cv r21PZ r21SC r21E r21Ml = true ∧
    FastEng.tileOK 95 r21offS 12 16 r21cv r21PZ r21SC r21E r21Ml = true ∧
    FastEng.tileOK 95 r21offS 16 24 r21cv r21PZ r21SC r21E r21Ml = true :=
  ⟨r21tile0, r21tile1, r21tile2, r21tile3, r21tile4, r21tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
