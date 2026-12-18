/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r24Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r24DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r24DD1

/-! Class A row `low_t-0.4096-0.4624_a-0.09-0.1.json` (sha256 `0ca0f49cd7108341c3a58bf2237d2fac6ee3ba1c2ca3e2188ea23552d97693c7`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.4096-0.4624_a-0.09-0.1.json` pass on the stored matrix. -/
theorem r24dd_ok : r24dd.globOK = true ∧ (∀ k < 367, r24dd.colOK k = true) ∧
    ∀ i < 367, r24dd.rowOK i = true :=
  ⟨r24glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r24col0) r24col1) r24col2) r24col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r24row0) r24row1) r24row2) r24row3) r24row4) r24row5) r24row6) r24row7) r24row8) r24row9) r24row10) r24row11) r24row12) r24row13) r24row14) r24row15)⟩

/-- The column tiles of row `low_t-0.4096-0.4624_a-0.09-0.1.json` agree with the stored matrix. -/
theorem r24tiles_ok :
    FastEng.tileOK 94 r24offS 0 3 r24cv r24PZ r24SC r24E r24Ml = true ∧
    FastEng.tileOK 94 r24offS 3 6 r24cv r24PZ r24SC r24E r24Ml = true ∧
    FastEng.tileOK 94 r24offS 6 9 r24cv r24PZ r24SC r24E r24Ml = true ∧
    FastEng.tileOK 94 r24offS 9 12 r24cv r24PZ r24SC r24E r24Ml = true ∧
    FastEng.tileOK 94 r24offS 12 16 r24cv r24PZ r24SC r24E r24Ml = true ∧
    FastEng.tileOK 94 r24offS 16 24 r24cv r24PZ r24SC r24E r24Ml = true :=
  ⟨r24tile0, r24tile1, r24tile2, r24tile3, r24tile4, r24tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
