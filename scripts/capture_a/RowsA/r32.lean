/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r32Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r32DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r32DD1

/-! Class A row `low_t-0.4356-0.4624_a-0.05-0.06.json` (sha256 `1014a1ec7c1bf1b20f02bf1aa45bdaaac70ce4739ea096654883c3fa52db259b`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.4356-0.4624_a-0.05-0.06.json` pass on the stored matrix. -/
theorem r32dd_ok : r32dd.globOK = true ∧ (∀ k < 367, r32dd.colOK k = true) ∧
    ∀ i < 367, r32dd.rowOK i = true :=
  ⟨r32glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r32col0) r32col1) r32col2) r32col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r32row0) r32row1) r32row2) r32row3) r32row4) r32row5) r32row6) r32row7) r32row8) r32row9) r32row10) r32row11) r32row12) r32row13) r32row14) r32row15)⟩

/-- The column tiles of row `low_t-0.4356-0.4624_a-0.05-0.06.json` agree with the stored matrix. -/
theorem r32tiles_ok :
    FastEng.tileOK 93 r32offS 0 3 r32cv r32PZ r32SC r32E r32Ml = true ∧
    FastEng.tileOK 93 r32offS 3 6 r32cv r32PZ r32SC r32E r32Ml = true ∧
    FastEng.tileOK 93 r32offS 6 9 r32cv r32PZ r32SC r32E r32Ml = true ∧
    FastEng.tileOK 93 r32offS 9 12 r32cv r32PZ r32SC r32E r32Ml = true ∧
    FastEng.tileOK 93 r32offS 12 16 r32cv r32PZ r32SC r32E r32Ml = true ∧
    FastEng.tileOK 93 r32offS 16 24 r32cv r32PZ r32SC r32E r32Ml = true :=
  ⟨r32tile0, r32tile1, r32tile2, r32tile3, r32tile4, r32tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
