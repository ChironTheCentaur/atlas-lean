/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r28Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r28DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r28DD1

/-! Class A row `low_t-0.4096-0.4624_a-0.2-0.3.json` (sha256 `16e9ace0c662856d44a96de47ef30bb53afc86a8a343d005b28060130d6516a5`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.4096-0.4624_a-0.2-0.3.json` pass on the stored matrix. -/
theorem r28dd_ok : r28dd.globOK = true ∧ (∀ k < 367, r28dd.colOK k = true) ∧
    ∀ i < 367, r28dd.rowOK i = true :=
  ⟨r28glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r28col0) r28col1) r28col2) r28col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r28row0) r28row1) r28row2) r28row3) r28row4) r28row5) r28row6) r28row7) r28row8) r28row9) r28row10) r28row11) r28row12) r28row13) r28row14) r28row15)⟩

/-- The column tiles of row `low_t-0.4096-0.4624_a-0.2-0.3.json` agree with the stored matrix. -/
theorem r28tiles_ok :
    FastEng.tileOK 90 r28offS 0 3 r28cv r28PZ r28SC r28E r28Ml = true ∧
    FastEng.tileOK 90 r28offS 3 6 r28cv r28PZ r28SC r28E r28Ml = true ∧
    FastEng.tileOK 90 r28offS 6 9 r28cv r28PZ r28SC r28E r28Ml = true ∧
    FastEng.tileOK 90 r28offS 9 12 r28cv r28PZ r28SC r28E r28Ml = true ∧
    FastEng.tileOK 90 r28offS 12 16 r28cv r28PZ r28SC r28E r28Ml = true ∧
    FastEng.tileOK 90 r28offS 16 24 r28cv r28PZ r28SC r28E r28Ml = true :=
  ⟨r28tile0, r28tile1, r28tile2, r28tile3, r28tile4, r28tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
