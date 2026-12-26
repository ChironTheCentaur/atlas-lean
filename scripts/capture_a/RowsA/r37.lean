/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r37Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r37DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r37DD1

/-! Class A row `low_t-0.4624-0.49_a-0.06-0.065.json` (sha256 `aaf694ebd17fa443a1c709f53a465b3ffa75b6f281fb07642f1b0bcb111b10ad`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.4624-0.49_a-0.06-0.065.json` pass on the stored matrix. -/
theorem r37dd_ok : r37dd.globOK = true ∧ (∀ k < 367, r37dd.colOK k = true) ∧
    ∀ i < 367, r37dd.rowOK i = true :=
  ⟨r37glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r37col0) r37col1) r37col2) r37col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r37row0) r37row1) r37row2) r37row3) r37row4) r37row5) r37row6) r37row7) r37row8) r37row9) r37row10) r37row11) r37row12) r37row13) r37row14) r37row15)⟩

/-- The column tiles of row `low_t-0.4624-0.49_a-0.06-0.065.json` agree with the stored matrix. -/
theorem r37tiles_ok :
    FastEng.tileOK 93 r37offS 0 3 r37cv r37PZ r37SC r37E r37Ml = true ∧
    FastEng.tileOK 93 r37offS 3 6 r37cv r37PZ r37SC r37E r37Ml = true ∧
    FastEng.tileOK 93 r37offS 6 9 r37cv r37PZ r37SC r37E r37Ml = true ∧
    FastEng.tileOK 93 r37offS 9 12 r37cv r37PZ r37SC r37E r37Ml = true ∧
    FastEng.tileOK 93 r37offS 12 16 r37cv r37PZ r37SC r37E r37Ml = true ∧
    FastEng.tileOK 93 r37offS 16 24 r37cv r37PZ r37SC r37E r37Ml = true :=
  ⟨r37tile0, r37tile1, r37tile2, r37tile3, r37tile4, r37tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
