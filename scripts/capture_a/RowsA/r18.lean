/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r18Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r18DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r18DD1

/-! Class A row `low_t-0.4096-0.4624_a-0.017-0.04.json` (sha256 `05402f6a48c5955a5782ed9ca023d1d11e03d0945cac5186655180c29042448c`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.4096-0.4624_a-0.017-0.04.json` pass on the stored matrix. -/
theorem r18dd_ok : r18dd.globOK = true ∧ (∀ k < 367, r18dd.colOK k = true) ∧
    ∀ i < 367, r18dd.rowOK i = true :=
  ⟨r18glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r18col0) r18col1) r18col2) r18col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r18row0) r18row1) r18row2) r18row3) r18row4) r18row5) r18row6) r18row7) r18row8) r18row9) r18row10) r18row11) r18row12) r18row13) r18row14) r18row15)⟩

/-- The column tiles of row `low_t-0.4096-0.4624_a-0.017-0.04.json` agree with the stored matrix. -/
theorem r18tiles_ok :
    FastEng.tileOK 92 r18offS 0 3 r18cv r18PZ r18SC r18E r18Ml = true ∧
    FastEng.tileOK 92 r18offS 3 6 r18cv r18PZ r18SC r18E r18Ml = true ∧
    FastEng.tileOK 92 r18offS 6 9 r18cv r18PZ r18SC r18E r18Ml = true ∧
    FastEng.tileOK 92 r18offS 9 12 r18cv r18PZ r18SC r18E r18Ml = true ∧
    FastEng.tileOK 92 r18offS 12 16 r18cv r18PZ r18SC r18E r18Ml = true ∧
    FastEng.tileOK 92 r18offS 16 24 r18cv r18PZ r18SC r18E r18Ml = true :=
  ⟨r18tile0, r18tile1, r18tile2, r18tile3, r18tile4, r18tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
