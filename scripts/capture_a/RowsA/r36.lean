/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r36Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r36DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r36DD1

/-! Class A row `low_t-0.4624-0.49_a-0.05-0.06.json` (sha256 `e2b8dbb359090c24994274fed5c845c9d39e84f5da7cce2d1c202b41c82a04d7`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.4624-0.49_a-0.05-0.06.json` pass on the stored matrix. -/
theorem r36dd_ok : r36dd.globOK = true ∧ (∀ k < 367, r36dd.colOK k = true) ∧
    ∀ i < 367, r36dd.rowOK i = true :=
  ⟨r36glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r36col0) r36col1) r36col2) r36col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r36row0) r36row1) r36row2) r36row3) r36row4) r36row5) r36row6) r36row7) r36row8) r36row9) r36row10) r36row11) r36row12) r36row13) r36row14) r36row15)⟩

/-- The column tiles of row `low_t-0.4624-0.49_a-0.05-0.06.json` agree with the stored matrix. -/
theorem r36tiles_ok :
    FastEng.tileOK 93 r36offS 0 3 r36cv r36PZ r36SC r36E r36Ml = true ∧
    FastEng.tileOK 93 r36offS 3 6 r36cv r36PZ r36SC r36E r36Ml = true ∧
    FastEng.tileOK 93 r36offS 6 9 r36cv r36PZ r36SC r36E r36Ml = true ∧
    FastEng.tileOK 93 r36offS 9 12 r36cv r36PZ r36SC r36E r36Ml = true ∧
    FastEng.tileOK 93 r36offS 12 16 r36cv r36PZ r36SC r36E r36Ml = true ∧
    FastEng.tileOK 93 r36offS 16 24 r36cv r36PZ r36SC r36E r36Ml = true :=
  ⟨r36tile0, r36tile1, r36tile2, r36tile3, r36tile4, r36tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
