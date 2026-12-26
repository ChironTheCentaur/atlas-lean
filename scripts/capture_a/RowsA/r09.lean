/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r09Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r09DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r09DD1

/-! Class A row `low_t-0.36-0.4096_a-0.09-0.1.json` (sha256 `e523fe8694f03d59bea15333c87ebbc252d5b56eb82afb8cadd94e407ec18c4a`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.36-0.4096_a-0.09-0.1.json` pass on the stored matrix. -/
theorem r09dd_ok : r09dd.globOK = true ∧ (∀ k < 367, r09dd.colOK k = true) ∧
    ∀ i < 367, r09dd.rowOK i = true :=
  ⟨r09glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r09col0) r09col1) r09col2) r09col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r09row0) r09row1) r09row2) r09row3) r09row4) r09row5) r09row6) r09row7) r09row8) r09row9) r09row10) r09row11) r09row12) r09row13) r09row14) r09row15)⟩

/-- The column tiles of row `low_t-0.36-0.4096_a-0.09-0.1.json` agree with the stored matrix. -/
theorem r09tiles_ok :
    FastEng.tileOK 92 r09offS 0 3 r09cv r09PZ r09SC r09E r09Ml = true ∧
    FastEng.tileOK 92 r09offS 3 6 r09cv r09PZ r09SC r09E r09Ml = true ∧
    FastEng.tileOK 92 r09offS 6 9 r09cv r09PZ r09SC r09E r09Ml = true ∧
    FastEng.tileOK 92 r09offS 9 12 r09cv r09PZ r09SC r09E r09Ml = true ∧
    FastEng.tileOK 92 r09offS 12 16 r09cv r09PZ r09SC r09E r09Ml = true ∧
    FastEng.tileOK 92 r09offS 16 24 r09cv r09PZ r09SC r09E r09Ml = true :=
  ⟨r09tile0, r09tile1, r09tile2, r09tile3, r09tile4, r09tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
