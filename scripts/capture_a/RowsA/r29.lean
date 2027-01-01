/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r29Tiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r29DD0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r29DD1

/-! Class A row `low_t-0.4096-0.4624_a-0.3-0.4624.json` (sha256 `8e736c142b2aaa61432b408135164dd019e2d8fb8e3acd862316b6771ae574cb`): all checks of this rung. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

/-- The dominance checks of row `low_t-0.4096-0.4624_a-0.3-0.4624.json` pass on the stored matrix. -/
theorem r29dd_ok : r29dd.globOK = true ∧ (∀ k < 367, r29dd.colOK k = true) ∧
    ∀ i < 367, r29dd.rowOK i = true :=
  ⟨r29glob, FastEng.all_of_upto (m := 4) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r29col0) r29col1) r29col2) r29col3),
    FastEng.all_of_upto (m := 16) (by norm_num) (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_succ (FastEng.upto_zero _ _ _) r29row0) r29row1) r29row2) r29row3) r29row4) r29row5) r29row6) r29row7) r29row8) r29row9) r29row10) r29row11) r29row12) r29row13) r29row14) r29row15)⟩

/-- The column tiles of row `low_t-0.4096-0.4624_a-0.3-0.4624.json` agree with the stored matrix. -/
theorem r29tiles_ok :
    FastEng.tileOK 88 r29offS 0 3 r29cv r29PZ r29SC r29E r29Ml = true ∧
    FastEng.tileOK 88 r29offS 3 6 r29cv r29PZ r29SC r29E r29Ml = true ∧
    FastEng.tileOK 88 r29offS 6 9 r29cv r29PZ r29SC r29E r29Ml = true ∧
    FastEng.tileOK 88 r29offS 9 12 r29cv r29PZ r29SC r29E r29Ml = true ∧
    FastEng.tileOK 88 r29offS 12 16 r29cv r29PZ r29SC r29E r29Ml = true ∧
    FastEng.tileOK 88 r29offS 16 24 r29cv r29PZ r29SC r29E r29Ml = true :=
  ⟨r29tile0, r29tile1, r29tile2, r29tile3, r29tile4, r29tile5⟩

end SpherePackingDimensionFour.Capture.RowsA
