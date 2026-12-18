/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r16Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r16DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r16DD1

/-! Class A row `low_t-0.4096-0.4356_a-0.05-0.06.json` (sha256 `8eefbc2a2ac3d37de239bca1d287c55c3fa706c6087c216af86d83a96c30cf8c`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.4096-0.4356_a-0.05-0.06.json` pass on the stored matrix. -/
theorem r16dd_ok : r16dd.globOK = true ∧ (∀ k < 367, r16dd.colOK k = true) ∧
    ∀ i < 367, r16dd.rowOK i = true :=
  ⟨r16glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r16col0) r16col1) r16col2) r16col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r16row0) r16row1) r16row2) r16row3) r16row4) r16row5) r16row6) r16row7) r16row8) r16row9) r16row10) r16row11) r16row12) r16row13) r16row14) r16row15)⟩

/-- The column tiles of row `low_t-0.4096-0.4356_a-0.05-0.06.json` agree with the stored matrix. -/
theorem r16tiles_ok :
    FastEng.tileOK 94 r16offS 0 3 r16cv r16PZ r16SC r16E r16Ml = true ∧
    FastEng.tileOK 94 r16offS 3 6 r16cv r16PZ r16SC r16E r16Ml = true ∧
    FastEng.tileOK 94 r16offS 6 9 r16cv r16PZ r16SC r16E r16Ml = true ∧
    FastEng.tileOK 94 r16offS 9 12 r16cv r16PZ r16SC r16E r16Ml = true ∧
    FastEng.tileOK 94 r16offS 12 16 r16cv r16PZ r16SC r16E r16Ml = true ∧
    FastEng.tileOK 94 r16offS 16 24 r16cv r16PZ r16SC r16E r16Ml = true :=
  ⟨r16tile0, r16tile1, r16tile2, r16tile3, r16tile4, r16tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
