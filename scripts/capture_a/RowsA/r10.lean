/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r10Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r10DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r10DD1

/-! Class A row `low_t-0.36-0.4096_a-0.1-0.12.json` (sha256 `e8ef33debd33f10f8e54c3f9dd1d51d359b3db936057e663f8ead76b32a8cbf7`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.36-0.4096_a-0.1-0.12.json` pass on the stored matrix. -/
theorem r10dd_ok : r10dd.globOK = true ∧ (∀ k < 367, r10dd.colOK k = true) ∧
    ∀ i < 367, r10dd.rowOK i = true :=
  ⟨r10glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r10col0) r10col1) r10col2) r10col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r10row0) r10row1) r10row2) r10row3) r10row4) r10row5) r10row6) r10row7) r10row8) r10row9) r10row10) r10row11) r10row12) r10row13) r10row14) r10row15)⟩

/-- The column tiles of row `low_t-0.36-0.4096_a-0.1-0.12.json` agree with the stored matrix. -/
theorem r10tiles_ok :
    FastEng.tileOK 91 r10offS 0 3 r10cv r10PZ r10SC r10E r10Ml = true ∧
    FastEng.tileOK 91 r10offS 3 6 r10cv r10PZ r10SC r10E r10Ml = true ∧
    FastEng.tileOK 91 r10offS 6 9 r10cv r10PZ r10SC r10E r10Ml = true ∧
    FastEng.tileOK 91 r10offS 9 12 r10cv r10PZ r10SC r10E r10Ml = true ∧
    FastEng.tileOK 91 r10offS 12 16 r10cv r10PZ r10SC r10E r10Ml = true ∧
    FastEng.tileOK 91 r10offS 16 24 r10cv r10PZ r10SC r10E r10Ml = true :=
  ⟨r10tile0, r10tile1, r10tile2, r10tile3, r10tile4, r10tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
