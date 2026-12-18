/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r23Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r23DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r23DD1

/-! Class A row `low_t-0.4096-0.4624_a-0.08-0.09.json` (sha256 `922e22836b8fee1f97291de88b74a55ca2a8908c0fff6aeab764d0062ed90206`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.4096-0.4624_a-0.08-0.09.json` pass on the stored matrix. -/
theorem r23dd_ok : r23dd.globOK = true ∧ (∀ k < 367, r23dd.colOK k = true) ∧
    ∀ i < 367, r23dd.rowOK i = true :=
  ⟨r23glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r23col0) r23col1) r23col2) r23col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r23row0) r23row1) r23row2) r23row3) r23row4) r23row5) r23row6) r23row7) r23row8) r23row9) r23row10) r23row11) r23row12) r23row13) r23row14) r23row15)⟩

/-- The column tiles of row `low_t-0.4096-0.4624_a-0.08-0.09.json` agree with the stored matrix. -/
theorem r23tiles_ok :
    FastEng.tileOK 95 r23offS 0 3 r23cv r23PZ r23SC r23E r23Ml = true ∧
    FastEng.tileOK 95 r23offS 3 6 r23cv r23PZ r23SC r23E r23Ml = true ∧
    FastEng.tileOK 95 r23offS 6 9 r23cv r23PZ r23SC r23E r23Ml = true ∧
    FastEng.tileOK 95 r23offS 9 12 r23cv r23PZ r23SC r23E r23Ml = true ∧
    FastEng.tileOK 95 r23offS 12 16 r23cv r23PZ r23SC r23E r23Ml = true ∧
    FastEng.tileOK 95 r23offS 16 24 r23cv r23PZ r23SC r23E r23Ml = true :=
  ⟨r23tile0, r23tile1, r23tile2, r23tile3, r23tile4, r23tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
