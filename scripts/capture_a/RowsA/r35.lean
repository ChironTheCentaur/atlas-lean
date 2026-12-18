/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r35Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r35DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r35DD1

/-! Class A row `low_t-0.4624-0.49_a-0.04-0.05.json` (sha256 `1a04f3560c2d34496bdd455683d6c31337830c20d179b430ab427e54002d9342`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.4624-0.49_a-0.04-0.05.json` pass on the stored matrix. -/
theorem r35dd_ok : r35dd.globOK = true ∧ (∀ k < 367, r35dd.colOK k = true) ∧
    ∀ i < 367, r35dd.rowOK i = true :=
  ⟨r35glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r35col0) r35col1) r35col2) r35col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r35row0) r35row1) r35row2) r35row3) r35row4) r35row5) r35row6) r35row7) r35row8) r35row9) r35row10) r35row11) r35row12) r35row13) r35row14) r35row15)⟩

/-- The column tiles of row `low_t-0.4624-0.49_a-0.04-0.05.json` agree with the stored matrix. -/
theorem r35tiles_ok :
    FastEng.tileOK 93 r35offS 0 3 r35cv r35PZ r35SC r35E r35Ml = true ∧
    FastEng.tileOK 93 r35offS 3 6 r35cv r35PZ r35SC r35E r35Ml = true ∧
    FastEng.tileOK 93 r35offS 6 9 r35cv r35PZ r35SC r35E r35Ml = true ∧
    FastEng.tileOK 93 r35offS 9 12 r35cv r35PZ r35SC r35E r35Ml = true ∧
    FastEng.tileOK 93 r35offS 12 16 r35cv r35PZ r35SC r35E r35Ml = true ∧
    FastEng.tileOK 93 r35offS 16 24 r35cv r35PZ r35SC r35E r35Ml = true :=
  ⟨r35tile0, r35tile1, r35tile2, r35tile3, r35tile4, r35tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
