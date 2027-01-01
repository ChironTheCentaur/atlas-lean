/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r19Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r19DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r19DD1

/-! Class A row `low_t-0.4096-0.4624_a-0.04-0.05.json` (sha256 `ed4eb4a008f6cb36a88bb293bec91a6cd25362cee83f464aeebcc10b68ccd1f2`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.4096-0.4624_a-0.04-0.05.json` pass on the stored matrix. -/
theorem r19dd_ok : r19dd.globOK = true ∧ (∀ k < 367, r19dd.colOK k = true) ∧
    ∀ i < 367, r19dd.rowOK i = true :=
  ⟨r19glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r19col0) r19col1) r19col2) r19col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r19row0) r19row1) r19row2) r19row3) r19row4) r19row5) r19row6) r19row7) r19row8) r19row9) r19row10) r19row11) r19row12) r19row13) r19row14) r19row15)⟩

/-- The column tiles of row `low_t-0.4096-0.4624_a-0.04-0.05.json` agree with the stored matrix. -/
theorem r19tiles_ok :
    FastEng.tileOK 93 r19offS 0 3 r19cv r19PZ r19SC r19E r19Ml = true ∧
    FastEng.tileOK 93 r19offS 3 6 r19cv r19PZ r19SC r19E r19Ml = true ∧
    FastEng.tileOK 93 r19offS 6 9 r19cv r19PZ r19SC r19E r19Ml = true ∧
    FastEng.tileOK 93 r19offS 9 12 r19cv r19PZ r19SC r19E r19Ml = true ∧
    FastEng.tileOK 93 r19offS 12 16 r19cv r19PZ r19SC r19E r19Ml = true ∧
    FastEng.tileOK 93 r19offS 16 24 r19cv r19PZ r19SC r19E r19Ml = true :=
  ⟨r19tile0, r19tile1, r19tile2, r19tile3, r19tile4, r19tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
