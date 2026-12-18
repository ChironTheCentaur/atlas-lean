/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r42Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r42DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r42DD1

/-! Class A row `low_t-0.4624-0.49_a-0.085-0.09.json` (sha256 `2658be9166c0730dcb01ee62915d7f2e8ed11188259ffb42be7a5222edf697c5`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.4624-0.49_a-0.085-0.09.json` pass on the stored matrix. -/
theorem r42dd_ok : r42dd.globOK = true ∧ (∀ k < 367, r42dd.colOK k = true) ∧
    ∀ i < 367, r42dd.rowOK i = true :=
  ⟨r42glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r42col0) r42col1) r42col2) r42col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r42row0) r42row1) r42row2) r42row3) r42row4) r42row5) r42row6) r42row7) r42row8) r42row9) r42row10) r42row11) r42row12) r42row13) r42row14) r42row15)⟩

/-- The column tiles of row `low_t-0.4624-0.49_a-0.085-0.09.json` agree with the stored matrix. -/
theorem r42tiles_ok :
    FastEng.tileOK 90 r42offS 0 3 r42cv r42PZ r42SC r42E r42Ml = true ∧
    FastEng.tileOK 90 r42offS 3 6 r42cv r42PZ r42SC r42E r42Ml = true ∧
    FastEng.tileOK 90 r42offS 6 9 r42cv r42PZ r42SC r42E r42Ml = true ∧
    FastEng.tileOK 90 r42offS 9 12 r42cv r42PZ r42SC r42E r42Ml = true ∧
    FastEng.tileOK 90 r42offS 12 16 r42cv r42PZ r42SC r42E r42Ml = true ∧
    FastEng.tileOK 90 r42offS 16 24 r42cv r42PZ r42SC r42E r42Ml = true :=
  ⟨r42tile0, r42tile1, r42tile2, r42tile3, r42tile4, r42tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
