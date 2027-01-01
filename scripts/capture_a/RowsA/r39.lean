/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r39Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r39DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r39DD1

/-! Class A row `low_t-0.4624-0.49_a-0.07-0.075.json` (sha256 `9bf3767b6d6488b2dc68dbc6743a126d3e48ef834b44b79e6cb9af153715bc8f`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.4624-0.49_a-0.07-0.075.json` pass on the stored matrix. -/
theorem r39dd_ok : r39dd.globOK = true ∧ (∀ k < 367, r39dd.colOK k = true) ∧
    ∀ i < 367, r39dd.rowOK i = true :=
  ⟨r39glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r39col0) r39col1) r39col2) r39col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r39row0) r39row1) r39row2) r39row3) r39row4) r39row5) r39row6) r39row7) r39row8) r39row9) r39row10) r39row11) r39row12) r39row13) r39row14) r39row15)⟩

/-- The column tiles of row `low_t-0.4624-0.49_a-0.07-0.075.json` agree with the stored matrix. -/
theorem r39tiles_ok :
    FastEng.tileOK 90 r39offS 0 3 r39cv r39PZ r39SC r39E r39Ml = true ∧
    FastEng.tileOK 90 r39offS 3 6 r39cv r39PZ r39SC r39E r39Ml = true ∧
    FastEng.tileOK 90 r39offS 6 9 r39cv r39PZ r39SC r39E r39Ml = true ∧
    FastEng.tileOK 90 r39offS 9 12 r39cv r39PZ r39SC r39E r39Ml = true ∧
    FastEng.tileOK 90 r39offS 12 16 r39cv r39PZ r39SC r39E r39Ml = true ∧
    FastEng.tileOK 90 r39offS 16 24 r39cv r39PZ r39SC r39E r39Ml = true :=
  ⟨r39tile0, r39tile1, r39tile2, r39tile3, r39tile4, r39tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
