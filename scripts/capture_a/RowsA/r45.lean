/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r45Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r45DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r45DD1

/-! Class A row `low_t-0.4624-0.49_a-0.12-0.16.json` (sha256 `607e12bcb71bc61c1b1a7eb35e6db70a5c90126101aec6362fdad06e0551b16d`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.4624-0.49_a-0.12-0.16.json` pass on the stored matrix. -/
theorem r45dd_ok : r45dd.globOK = true ∧ (∀ k < 367, r45dd.colOK k = true) ∧
    ∀ i < 367, r45dd.rowOK i = true :=
  ⟨r45glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r45col0) r45col1) r45col2) r45col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r45row0) r45row1) r45row2) r45row3) r45row4) r45row5) r45row6) r45row7) r45row8) r45row9) r45row10) r45row11) r45row12) r45row13) r45row14) r45row15)⟩

/-- The column tiles of row `low_t-0.4624-0.49_a-0.12-0.16.json` agree with the stored matrix. -/
theorem r45tiles_ok :
    FastEng.tileOK 92 r45offS 0 3 r45cv r45PZ r45SC r45E r45Ml = true ∧
    FastEng.tileOK 92 r45offS 3 6 r45cv r45PZ r45SC r45E r45Ml = true ∧
    FastEng.tileOK 92 r45offS 6 9 r45cv r45PZ r45SC r45E r45Ml = true ∧
    FastEng.tileOK 92 r45offS 9 12 r45cv r45PZ r45SC r45E r45Ml = true ∧
    FastEng.tileOK 92 r45offS 12 16 r45cv r45PZ r45SC r45E r45Ml = true ∧
    FastEng.tileOK 92 r45offS 16 24 r45cv r45PZ r45SC r45E r45Ml = true :=
  ⟨r45tile0, r45tile1, r45tile2, r45tile3, r45tile4, r45tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
