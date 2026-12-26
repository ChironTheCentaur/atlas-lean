/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r31Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r31DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r31DD1

/-! Class A row `low_t-0.4356-0.4489_a-0.0775-0.08.json` (sha256 `3a38c55e8e72db3a5f4333c499c92c587dbd328ba832bba409bab739b975aaf6`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.4356-0.4489_a-0.0775-0.08.json` pass on the stored matrix. -/
theorem r31dd_ok : r31dd.globOK = true ∧ (∀ k < 367, r31dd.colOK k = true) ∧
    ∀ i < 367, r31dd.rowOK i = true :=
  ⟨r31glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r31col0) r31col1) r31col2) r31col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r31row0) r31row1) r31row2) r31row3) r31row4) r31row5) r31row6) r31row7) r31row8) r31row9) r31row10) r31row11) r31row12) r31row13) r31row14) r31row15)⟩

/-- The column tiles of row `low_t-0.4356-0.4489_a-0.0775-0.08.json` agree with the stored matrix. -/
theorem r31tiles_ok :
    FastEng.tileOK 97 r31offS 0 3 r31cv r31PZ r31SC r31E r31Ml = true ∧
    FastEng.tileOK 97 r31offS 3 6 r31cv r31PZ r31SC r31E r31Ml = true ∧
    FastEng.tileOK 97 r31offS 6 9 r31cv r31PZ r31SC r31E r31Ml = true ∧
    FastEng.tileOK 97 r31offS 9 12 r31cv r31PZ r31SC r31E r31Ml = true ∧
    FastEng.tileOK 97 r31offS 12 16 r31cv r31PZ r31SC r31E r31Ml = true ∧
    FastEng.tileOK 97 r31offS 16 24 r31cv r31PZ r31SC r31E r31Ml = true :=
  ⟨r31tile0, r31tile1, r31tile2, r31tile3, r31tile4, r31tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
