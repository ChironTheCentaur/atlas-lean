/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r41Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r41DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r41DD1

/-! Class A row `low_t-0.4624-0.49_a-0.08-0.085.json` (sha256 `3d1bf4ca71d67dd2ccc1b58416909ccc9f375014bd9be45817aa5f0a20478395`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.4624-0.49_a-0.08-0.085.json` pass on the stored matrix. -/
theorem r41dd_ok : r41dd.globOK = true ∧ (∀ k < 367, r41dd.colOK k = true) ∧
    ∀ i < 367, r41dd.rowOK i = true :=
  ⟨r41glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r41col0) r41col1) r41col2) r41col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r41row0) r41row1) r41row2) r41row3) r41row4) r41row5) r41row6) r41row7) r41row8) r41row9) r41row10) r41row11) r41row12) r41row13) r41row14) r41row15)⟩

/-- The column tiles of row `low_t-0.4624-0.49_a-0.08-0.085.json` agree with the stored matrix. -/
theorem r41tiles_ok :
    FastEng.tileOK 90 r41offS 0 3 r41cv r41PZ r41SC r41E r41Ml = true ∧
    FastEng.tileOK 90 r41offS 3 6 r41cv r41PZ r41SC r41E r41Ml = true ∧
    FastEng.tileOK 90 r41offS 6 9 r41cv r41PZ r41SC r41E r41Ml = true ∧
    FastEng.tileOK 90 r41offS 9 12 r41cv r41PZ r41SC r41E r41Ml = true ∧
    FastEng.tileOK 90 r41offS 12 16 r41cv r41PZ r41SC r41E r41Ml = true ∧
    FastEng.tileOK 90 r41offS 16 24 r41cv r41PZ r41SC r41E r41Ml = true :=
  ⟨r41tile0, r41tile1, r41tile2, r41tile3, r41tile4, r41tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
