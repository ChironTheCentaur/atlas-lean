/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r38Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r38DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r38DD1

/-! Class A row `low_t-0.4624-0.49_a-0.065-0.07.json` (sha256 `ab33fcf324b268f4ea7348e05ff1d5a46edc376df0809335cfc0e54b43c06c20`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.4624-0.49_a-0.065-0.07.json` pass on the stored matrix. -/
theorem r38dd_ok : r38dd.globOK = true ∧ (∀ k < 367, r38dd.colOK k = true) ∧
    ∀ i < 367, r38dd.rowOK i = true :=
  ⟨r38glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r38col0) r38col1) r38col2) r38col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r38row0) r38row1) r38row2) r38row3) r38row4) r38row5) r38row6) r38row7) r38row8) r38row9) r38row10) r38row11) r38row12) r38row13) r38row14) r38row15)⟩

/-- The column tiles of row `low_t-0.4624-0.49_a-0.065-0.07.json` agree with the stored matrix. -/
theorem r38tiles_ok :
    FastEng.tileOK 91 r38offS 0 3 r38cv r38PZ r38SC r38E r38Ml = true ∧
    FastEng.tileOK 91 r38offS 3 6 r38cv r38PZ r38SC r38E r38Ml = true ∧
    FastEng.tileOK 91 r38offS 6 9 r38cv r38PZ r38SC r38E r38Ml = true ∧
    FastEng.tileOK 91 r38offS 9 12 r38cv r38PZ r38SC r38E r38Ml = true ∧
    FastEng.tileOK 91 r38offS 12 16 r38cv r38PZ r38SC r38E r38Ml = true ∧
    FastEng.tileOK 91 r38offS 16 24 r38cv r38PZ r38SC r38E r38Ml = true :=
  ⟨r38tile0, r38tile1, r38tile2, r38tile3, r38tile4, r38tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
