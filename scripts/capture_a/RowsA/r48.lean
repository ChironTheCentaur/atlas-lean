/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r48Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r48DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r48DD1

/-! Class A row `low_t-0.4624-0.49_a-0.3-0.49.json` (sha256 `f9cb95be6a0782ff3b3da84ac500ff6137e242306f31de5a652f3ea682daaf65`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.4624-0.49_a-0.3-0.49.json` pass on the stored matrix. -/
theorem r48dd_ok : r48dd.globOK = true ∧ (∀ k < 367, r48dd.colOK k = true) ∧
    ∀ i < 367, r48dd.rowOK i = true :=
  ⟨r48glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r48col0) r48col1) r48col2) r48col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r48row0) r48row1) r48row2) r48row3) r48row4) r48row5) r48row6) r48row7) r48row8) r48row9) r48row10) r48row11) r48row12) r48row13) r48row14) r48row15)⟩

/-- The column tiles of row `low_t-0.4624-0.49_a-0.3-0.49.json` agree with the stored matrix. -/
theorem r48tiles_ok :
    FastEng.tileOK 88 r48offS 0 3 r48cv r48PZ r48SC r48E r48Ml = true ∧
    FastEng.tileOK 88 r48offS 3 6 r48cv r48PZ r48SC r48E r48Ml = true ∧
    FastEng.tileOK 88 r48offS 6 9 r48cv r48PZ r48SC r48E r48Ml = true ∧
    FastEng.tileOK 88 r48offS 9 12 r48cv r48PZ r48SC r48E r48Ml = true ∧
    FastEng.tileOK 88 r48offS 12 16 r48cv r48PZ r48SC r48E r48Ml = true ∧
    FastEng.tileOK 88 r48offS 16 24 r48cv r48PZ r48SC r48E r48Ml = true :=
  ⟨r48tile0, r48tile1, r48tile2, r48tile3, r48tile4, r48tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
