/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r08Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r08DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r08DD1

/-! Class A row `low_t-0.36-0.4096_a-0.08-0.09.json` (sha256 `1a996d8404f13682457d3bf6586fdc767b430103485a8346c79d6659c0852351`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.36-0.4096_a-0.08-0.09.json` pass on the stored matrix. -/
theorem r08dd_ok : r08dd.globOK = true ∧ (∀ k < 367, r08dd.colOK k = true) ∧
    ∀ i < 367, r08dd.rowOK i = true :=
  ⟨r08glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r08col0) r08col1) r08col2) r08col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r08row0) r08row1) r08row2) r08row3) r08row4) r08row5) r08row6) r08row7) r08row8) r08row9) r08row10) r08row11) r08row12) r08row13) r08row14) r08row15)⟩

/-- The column tiles of row `low_t-0.36-0.4096_a-0.08-0.09.json` agree with the stored matrix. -/
theorem r08tiles_ok :
    FastEng.tileOK 92 r08offS 0 3 r08cv r08PZ r08SC r08E r08Ml = true ∧
    FastEng.tileOK 92 r08offS 3 6 r08cv r08PZ r08SC r08E r08Ml = true ∧
    FastEng.tileOK 92 r08offS 6 9 r08cv r08PZ r08SC r08E r08Ml = true ∧
    FastEng.tileOK 92 r08offS 9 12 r08cv r08PZ r08SC r08E r08Ml = true ∧
    FastEng.tileOK 92 r08offS 12 16 r08cv r08PZ r08SC r08E r08Ml = true ∧
    FastEng.tileOK 92 r08offS 16 24 r08cv r08PZ r08SC r08E r08Ml = true :=
  ⟨r08tile0, r08tile1, r08tile2, r08tile3, r08tile4, r08tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
