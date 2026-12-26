/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r51Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r51DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r51DD1

/-! Class A row `low_ladder_rho-0.3.json` (sha256 `895ef69bd38cab90bd9174859f2c4e77dee921ce552078ca5da5bdbec6801662`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_ladder_rho-0.3.json` pass on the stored matrix. -/
theorem r51dd_ok : r51dd.globOK = true ∧ (∀ k < 367, r51dd.colOK k = true) ∧
    ∀ i < 367, r51dd.rowOK i = true :=
  ⟨r51glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r51col0) r51col1) r51col2) r51col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r51row0) r51row1) r51row2) r51row3) r51row4) r51row5) r51row6) r51row7) r51row8) r51row9) r51row10) r51row11) r51row12) r51row13) r51row14) r51row15)⟩

/-- The column tiles of row `low_ladder_rho-0.3.json` agree with the stored matrix. -/
theorem r51tiles_ok :
    FastEng.tileOK 83 r51offS 0 3 r51cv r51PZ r51SC r51E r51Ml = true ∧
    FastEng.tileOK 83 r51offS 3 6 r51cv r51PZ r51SC r51E r51Ml = true ∧
    FastEng.tileOK 83 r51offS 6 9 r51cv r51PZ r51SC r51E r51Ml = true ∧
    FastEng.tileOK 83 r51offS 9 12 r51cv r51PZ r51SC r51E r51Ml = true ∧
    FastEng.tileOK 83 r51offS 12 16 r51cv r51PZ r51SC r51E r51Ml = true ∧
    FastEng.tileOK 83 r51offS 16 24 r51cv r51PZ r51SC r51E r51Ml = true :=
  ⟨r51tile0, r51tile1, r51tile2, r51tile3, r51tile4, r51tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
