/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r27Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r27DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r27DD1

/-! Class A row `low_t-0.4096-0.4624_a-0.16-0.2.json` (sha256 `b84701b55260ae0d2992dc4f510240900c2c8d407884b5d7c50e3bbfd888a3dc`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.4096-0.4624_a-0.16-0.2.json` pass on the stored matrix. -/
theorem r27dd_ok : r27dd.globOK = true ∧ (∀ k < 367, r27dd.colOK k = true) ∧
    ∀ i < 367, r27dd.rowOK i = true :=
  ⟨r27glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r27col0) r27col1) r27col2) r27col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r27row0) r27row1) r27row2) r27row3) r27row4) r27row5) r27row6) r27row7) r27row8) r27row9) r27row10) r27row11) r27row12) r27row13) r27row14) r27row15)⟩

/-- The column tiles of row `low_t-0.4096-0.4624_a-0.16-0.2.json` agree with the stored matrix. -/
theorem r27tiles_ok :
    FastEng.tileOK 91 r27offS 0 3 r27cv r27PZ r27SC r27E r27Ml = true ∧
    FastEng.tileOK 91 r27offS 3 6 r27cv r27PZ r27SC r27E r27Ml = true ∧
    FastEng.tileOK 91 r27offS 6 9 r27cv r27PZ r27SC r27E r27Ml = true ∧
    FastEng.tileOK 91 r27offS 9 12 r27cv r27PZ r27SC r27E r27Ml = true ∧
    FastEng.tileOK 91 r27offS 12 16 r27cv r27PZ r27SC r27E r27Ml = true ∧
    FastEng.tileOK 91 r27offS 16 24 r27cv r27PZ r27SC r27E r27Ml = true :=
  ⟨r27tile0, r27tile1, r27tile2, r27tile3, r27tile4, r27tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
