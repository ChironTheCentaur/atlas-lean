/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r30Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r30DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r30DD1

/-! Class A row `low_t-0.4356-0.4489_a-0.075-0.0775.json` (sha256 `6acb20b9157c207b2f32090700d86bcd758f46ae37afadc825012327a0fafff2`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.4356-0.4489_a-0.075-0.0775.json` pass on the stored matrix. -/
theorem r30dd_ok : r30dd.globOK = true ∧ (∀ k < 367, r30dd.colOK k = true) ∧
    ∀ i < 367, r30dd.rowOK i = true :=
  ⟨r30glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r30col0) r30col1) r30col2) r30col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r30row0) r30row1) r30row2) r30row3) r30row4) r30row5) r30row6) r30row7) r30row8) r30row9) r30row10) r30row11) r30row12) r30row13) r30row14) r30row15)⟩

/-- The column tiles of row `low_t-0.4356-0.4489_a-0.075-0.0775.json` agree with the stored matrix. -/
theorem r30tiles_ok :
    FastEng.tileOK 94 r30offS 0 3 r30cv r30PZ r30SC r30E r30Ml = true ∧
    FastEng.tileOK 94 r30offS 3 6 r30cv r30PZ r30SC r30E r30Ml = true ∧
    FastEng.tileOK 94 r30offS 6 9 r30cv r30PZ r30SC r30E r30Ml = true ∧
    FastEng.tileOK 94 r30offS 9 12 r30cv r30PZ r30SC r30E r30Ml = true ∧
    FastEng.tileOK 94 r30offS 12 16 r30cv r30PZ r30SC r30E r30Ml = true ∧
    FastEng.tileOK 94 r30offS 16 24 r30cv r30PZ r30SC r30E r30Ml = true :=
  ⟨r30tile0, r30tile1, r30tile2, r30tile3, r30tile4, r30tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
