/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r26Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r26DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r26DD1

/-! Class A row `low_t-0.4096-0.4624_a-0.12-0.16.json` (sha256 `555636ec567c1d0bd9cec1e7c5ebc26d03c66bc28806b4f1182294c1d4d33f64`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.4096-0.4624_a-0.12-0.16.json` pass on the stored matrix. -/
theorem r26dd_ok : r26dd.globOK = true ∧ (∀ k < 367, r26dd.colOK k = true) ∧
    ∀ i < 367, r26dd.rowOK i = true :=
  ⟨r26glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r26col0) r26col1) r26col2) r26col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r26row0) r26row1) r26row2) r26row3) r26row4) r26row5) r26row6) r26row7) r26row8) r26row9) r26row10) r26row11) r26row12) r26row13) r26row14) r26row15)⟩

/-- The column tiles of row `low_t-0.4096-0.4624_a-0.12-0.16.json` agree with the stored matrix. -/
theorem r26tiles_ok :
    FastEng.tileOK 92 r26offS 0 3 r26cv r26PZ r26SC r26E r26Ml = true ∧
    FastEng.tileOK 92 r26offS 3 6 r26cv r26PZ r26SC r26E r26Ml = true ∧
    FastEng.tileOK 92 r26offS 6 9 r26cv r26PZ r26SC r26E r26Ml = true ∧
    FastEng.tileOK 92 r26offS 9 12 r26cv r26PZ r26SC r26E r26Ml = true ∧
    FastEng.tileOK 92 r26offS 12 16 r26cv r26PZ r26SC r26E r26Ml = true ∧
    FastEng.tileOK 92 r26offS 16 24 r26cv r26PZ r26SC r26E r26Ml = true :=
  ⟨r26tile0, r26tile1, r26tile2, r26tile3, r26tile4, r26tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
