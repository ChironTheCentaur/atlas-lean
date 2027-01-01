/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r17Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r17DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r17DD1

/-! Class A row `low_t-0.4096-0.4356_a-0.075-0.08.json` (sha256 `c75a482ca33655ffcbe6e60e8a493dbaaf657df518faab82e68b091780c0143e`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.4096-0.4356_a-0.075-0.08.json` pass on the stored matrix. -/
theorem r17dd_ok : r17dd.globOK = true ∧ (∀ k < 367, r17dd.colOK k = true) ∧
    ∀ i < 367, r17dd.rowOK i = true :=
  ⟨r17glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r17col0) r17col1) r17col2) r17col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r17row0) r17row1) r17row2) r17row3) r17row4) r17row5) r17row6) r17row7) r17row8) r17row9) r17row10) r17row11) r17row12) r17row13) r17row14) r17row15)⟩

/-- The column tiles of row `low_t-0.4096-0.4356_a-0.075-0.08.json` agree with the stored matrix. -/
theorem r17tiles_ok :
    FastEng.tileOK 92 r17offS 0 3 r17cv r17PZ r17SC r17E r17Ml = true ∧
    FastEng.tileOK 92 r17offS 3 6 r17cv r17PZ r17SC r17E r17Ml = true ∧
    FastEng.tileOK 92 r17offS 6 9 r17cv r17PZ r17SC r17E r17Ml = true ∧
    FastEng.tileOK 92 r17offS 9 12 r17cv r17PZ r17SC r17E r17Ml = true ∧
    FastEng.tileOK 92 r17offS 12 16 r17cv r17PZ r17SC r17E r17Ml = true ∧
    FastEng.tileOK 92 r17offS 16 24 r17cv r17PZ r17SC r17E r17Ml = true :=
  ⟨r17tile0, r17tile1, r17tile2, r17tile3, r17tile4, r17tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
