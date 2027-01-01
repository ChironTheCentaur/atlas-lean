/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r22Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r22DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r22DD1

/-! Class A row `low_t-0.4096-0.4624_a-0.07-0.075.json` (sha256 `85737fad364505fe52f0ee3de336954e4f6ec63b2e2f0c812388e81aba94c1fc`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.4096-0.4624_a-0.07-0.075.json` pass on the stored matrix. -/
theorem r22dd_ok : r22dd.globOK = true ∧ (∀ k < 367, r22dd.colOK k = true) ∧
    ∀ i < 367, r22dd.rowOK i = true :=
  ⟨r22glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r22col0) r22col1) r22col2) r22col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r22row0) r22row1) r22row2) r22row3) r22row4) r22row5) r22row6) r22row7) r22row8) r22row9) r22row10) r22row11) r22row12) r22row13) r22row14) r22row15)⟩

/-- The column tiles of row `low_t-0.4096-0.4624_a-0.07-0.075.json` agree with the stored matrix. -/
theorem r22tiles_ok :
    FastEng.tileOK 95 r22offS 0 3 r22cv r22PZ r22SC r22E r22Ml = true ∧
    FastEng.tileOK 95 r22offS 3 6 r22cv r22PZ r22SC r22E r22Ml = true ∧
    FastEng.tileOK 95 r22offS 6 9 r22cv r22PZ r22SC r22E r22Ml = true ∧
    FastEng.tileOK 95 r22offS 9 12 r22cv r22PZ r22SC r22E r22Ml = true ∧
    FastEng.tileOK 95 r22offS 12 16 r22cv r22PZ r22SC r22E r22Ml = true ∧
    FastEng.tileOK 95 r22offS 16 24 r22cv r22PZ r22SC r22E r22Ml = true :=
  ⟨r22tile0, r22tile1, r22tile2, r22tile3, r22tile4, r22tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
