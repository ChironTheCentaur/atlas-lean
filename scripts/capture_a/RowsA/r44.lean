/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r44Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r44DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r44DD1

/-! Class A row `low_t-0.4624-0.49_a-0.1-0.12.json` (sha256 `82fbf8b2fd5d5ce4185a08c917facf039837af520b3eb5729884ad49e07e88ee`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.4624-0.49_a-0.1-0.12.json` pass on the stored matrix. -/
theorem r44dd_ok : r44dd.globOK = true ∧ (∀ k < 367, r44dd.colOK k = true) ∧
    ∀ i < 367, r44dd.rowOK i = true :=
  ⟨r44glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r44col0) r44col1) r44col2) r44col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r44row0) r44row1) r44row2) r44row3) r44row4) r44row5) r44row6) r44row7) r44row8) r44row9) r44row10) r44row11) r44row12) r44row13) r44row14) r44row15)⟩

/-- The column tiles of row `low_t-0.4624-0.49_a-0.1-0.12.json` agree with the stored matrix. -/
theorem r44tiles_ok :
    FastEng.tileOK 92 r44offS 0 3 r44cv r44PZ r44SC r44E r44Ml = true ∧
    FastEng.tileOK 92 r44offS 3 6 r44cv r44PZ r44SC r44E r44Ml = true ∧
    FastEng.tileOK 92 r44offS 6 9 r44cv r44PZ r44SC r44E r44Ml = true ∧
    FastEng.tileOK 92 r44offS 9 12 r44cv r44PZ r44SC r44E r44Ml = true ∧
    FastEng.tileOK 92 r44offS 12 16 r44cv r44PZ r44SC r44E r44Ml = true ∧
    FastEng.tileOK 92 r44offS 16 24 r44cv r44PZ r44SC r44E r44Ml = true :=
  ⟨r44tile0, r44tile1, r44tile2, r44tile3, r44tile4, r44tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
