/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r47Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r47DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r47DD1

/-! Class A row `low_t-0.4624-0.49_a-0.2-0.3.json` (sha256 `e1ef098d6786178d06b8fc4fa27ed50cfff045afb2130876d618d3d0476e978d`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.4624-0.49_a-0.2-0.3.json` pass on the stored matrix. -/
theorem r47dd_ok : r47dd.globOK = true ∧ (∀ k < 367, r47dd.colOK k = true) ∧
    ∀ i < 367, r47dd.rowOK i = true :=
  ⟨r47glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r47col0) r47col1) r47col2) r47col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r47row0) r47row1) r47row2) r47row3) r47row4) r47row5) r47row6) r47row7) r47row8) r47row9) r47row10) r47row11) r47row12) r47row13) r47row14) r47row15)⟩

/-- The column tiles of row `low_t-0.4624-0.49_a-0.2-0.3.json` agree with the stored matrix. -/
theorem r47tiles_ok :
    FastEng.tileOK 91 r47offS 0 3 r47cv r47PZ r47SC r47E r47Ml = true ∧
    FastEng.tileOK 91 r47offS 3 6 r47cv r47PZ r47SC r47E r47Ml = true ∧
    FastEng.tileOK 91 r47offS 6 9 r47cv r47PZ r47SC r47E r47Ml = true ∧
    FastEng.tileOK 91 r47offS 9 12 r47cv r47PZ r47SC r47E r47Ml = true ∧
    FastEng.tileOK 91 r47offS 12 16 r47cv r47PZ r47SC r47E r47Ml = true ∧
    FastEng.tileOK 91 r47offS 16 24 r47cv r47PZ r47SC r47E r47Ml = true :=
  ⟨r47tile0, r47tile1, r47tile2, r47tile3, r47tile4, r47tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
