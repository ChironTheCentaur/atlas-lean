/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r13Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r13DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r13DD1

/-! Class A row `low_t-0.36-0.4096_a-0.2-0.3.json` (sha256 `83f830aa864f54331fbb0d9c40e526b1095e5d35243a31742e2f7d489e9affb9`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.36-0.4096_a-0.2-0.3.json` pass on the stored matrix. -/
theorem r13dd_ok : r13dd.globOK = true ∧ (∀ k < 367, r13dd.colOK k = true) ∧
    ∀ i < 367, r13dd.rowOK i = true :=
  ⟨r13glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r13col0) r13col1) r13col2) r13col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r13row0) r13row1) r13row2) r13row3) r13row4) r13row5) r13row6) r13row7) r13row8) r13row9) r13row10) r13row11) r13row12) r13row13) r13row14) r13row15)⟩

/-- The column tiles of row `low_t-0.36-0.4096_a-0.2-0.3.json` agree with the stored matrix. -/
theorem r13tiles_ok :
    FastEng.tileOK 89 r13offS 0 3 r13cv r13PZ r13SC r13E r13Ml = true ∧
    FastEng.tileOK 89 r13offS 3 6 r13cv r13PZ r13SC r13E r13Ml = true ∧
    FastEng.tileOK 89 r13offS 6 9 r13cv r13PZ r13SC r13E r13Ml = true ∧
    FastEng.tileOK 89 r13offS 9 12 r13cv r13PZ r13SC r13E r13Ml = true ∧
    FastEng.tileOK 89 r13offS 12 16 r13cv r13PZ r13SC r13E r13Ml = true ∧
    FastEng.tileOK 89 r13offS 16 24 r13cv r13PZ r13SC r13E r13Ml = true :=
  ⟨r13tile0, r13tile1, r13tile2, r13tile3, r13tile4, r13tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
