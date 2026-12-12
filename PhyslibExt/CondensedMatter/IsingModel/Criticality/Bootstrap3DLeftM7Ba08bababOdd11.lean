/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08bababCore

/-!
# Mixed Odd Chunk 11 for `[0.512,0.512375]x[1.334375,1.335]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [12..15]` for `m7ba_08babab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_08babab_od12_0 :
    m7ba_08babab_odBoxOk 12
      ⟨104, 105, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_1 :
    m7ba_08babab_odBoxOk 12
      ⟨105, 106, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_2 :
    m7ba_08babab_odBoxOk 12
      ⟨53, 54, 4, 35, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_3 :
    m7ba_08babab_odBoxOk 12
      ⟨54, 55, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_4 :
    m7ba_08babab_odBoxOk 12
      ⟨55, 56, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_5 :
    m7ba_08babab_odBoxOk 12
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_6 :
    m7ba_08babab_odBoxOk 12
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_7 :
    m7ba_08babab_odBoxOk 12
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_8 :
    m7ba_08babab_odBoxOk 12
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_9 :
    m7ba_08babab_odBoxOk 12
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_10 :
    m7ba_08babab_odBoxOk 12
      ⟨61, 62, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_11 :
    m7ba_08babab_odBoxOk 12
      ⟨62, 63, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_12 :
    m7ba_08babab_odBoxOk 12
      ⟨63, 64, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_13 :
    m7ba_08babab_odBoxOk 12
      ⟨64, 65, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_14 :
    m7ba_08babab_odBoxOk 12
      ⟨65, 66, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_15 :
    m7ba_08babab_odBoxOk 12
      ⟨33, 34, 2, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_16 :
    m7ba_08babab_odBoxOk 12
      ⟨34, 35, 2, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_17 :
    m7ba_08babab_odBoxOk 12
      ⟨35, 36, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_18 :
    m7ba_08babab_odBoxOk 12
      ⟨36, 37, 2, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_19 :
    m7ba_08babab_odBoxOk 12
      ⟨37, 38, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_20 :
    m7ba_08babab_odBoxOk 12
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_21 :
    m7ba_08babab_odBoxOk 12
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_22 :
    m7ba_08babab_odBoxOk 12
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_23 :
    m7ba_08babab_odBoxOk 12
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_24 :
    m7ba_08babab_odBoxOk 12
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_25 :
    m7ba_08babab_odBoxOk 12
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_26 :
    m7ba_08babab_odBoxOk 12
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_27 :
    m7ba_08babab_odBoxOk 12
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_28 :
    m7ba_08babab_odBoxOk 12
      ⟨23, 24, 1, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_29 :
    m7ba_08babab_odBoxOk 12
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_30 :
    m7ba_08babab_odBoxOk 12
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_31 :
    m7ba_08babab_odBoxOk 12
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_32 :
    m7ba_08babab_odBoxOk 12
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_33 :
    m7ba_08babab_odBoxOk 12
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_34 :
    m7ba_08babab_odBoxOk 12
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_35 :
    m7ba_08babab_odBoxOk 12
      ⟨30, 31, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_36 :
    m7ba_08babab_odBoxOk 12
      ⟨31, 32, 1, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_37 :
    m7ba_08babab_odBoxOk 12
      ⟨32, 33, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_38 :
    m7ba_08babab_odBoxOk 12
      ⟨33, 35, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_39 :
    m7ba_08babab_odBoxOk 12
      ⟨35, 37, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_40 :
    m7ba_08babab_odBoxOk 12
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_41 :
    m7ba_08babab_odBoxOk 12
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_42 :
    m7ba_08babab_odBoxOk 12
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_43 :
    m7ba_08babab_odBoxOk 12
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od12_44 :
    m7ba_08babab_odBoxOk 12
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_08babab_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babab_pPos m7ba_08babab_pNeg m7ba_08babab_pPosCol m7ba_08babab_pNegCol
      4096 4099 10675 10680 8000 12
      48 1 13 1 m7ba_08babab_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od12_44 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_08babab_od13_0 :
    m7ba_08babab_odBoxOk 13
      ⟨56, 57, 4, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_1 :
    m7ba_08babab_odBoxOk 13
      ⟨57, 58, 4, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_2 :
    m7ba_08babab_odBoxOk 13
      ⟨58, 59, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_3 :
    m7ba_08babab_odBoxOk 13
      ⟨59, 60, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_4 :
    m7ba_08babab_odBoxOk 13
      ⟨60, 61, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_5 :
    m7ba_08babab_odBoxOk 13
      ⟨61, 62, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_6 :
    m7ba_08babab_odBoxOk 13
      ⟨62, 63, 4, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_7 :
    m7ba_08babab_odBoxOk 13
      ⟨63, 64, 4, 33, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_8 :
    m7ba_08babab_odBoxOk 13
      ⟨64, 65, 4, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_9 :
    m7ba_08babab_odBoxOk 13
      ⟨65, 66, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_10 :
    m7ba_08babab_odBoxOk 13
      ⟨66, 67, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_11 :
    m7ba_08babab_odBoxOk 13
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_12 :
    m7ba_08babab_odBoxOk 13
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_13 :
    m7ba_08babab_odBoxOk 13
      ⟨69, 70, 4, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_14 :
    m7ba_08babab_odBoxOk 13
      ⟨70, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_15 :
    m7ba_08babab_odBoxOk 13
      ⟨71, 72, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_16 :
    m7ba_08babab_odBoxOk 13
      ⟨72, 73, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_17 :
    m7ba_08babab_odBoxOk 13
      ⟨73, 74, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_18 :
    m7ba_08babab_odBoxOk 13
      ⟨37, 38, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_19 :
    m7ba_08babab_odBoxOk 13
      ⟨38, 39, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_20 :
    m7ba_08babab_odBoxOk 13
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_21 :
    m7ba_08babab_odBoxOk 13
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_22 :
    m7ba_08babab_odBoxOk 13
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_23 :
    m7ba_08babab_odBoxOk 13
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_24 :
    m7ba_08babab_odBoxOk 13
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_25 :
    m7ba_08babab_odBoxOk 13
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_26 :
    m7ba_08babab_odBoxOk 13
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_27 :
    m7ba_08babab_odBoxOk 13
      ⟨46, 47, 2, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_28 :
    m7ba_08babab_odBoxOk 13
      ⟨47, 49, 2, 25, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_29 :
    m7ba_08babab_odBoxOk 13
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_30 :
    m7ba_08babab_odBoxOk 13
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_31 :
    m7ba_08babab_odBoxOk 13
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_32 :
    m7ba_08babab_odBoxOk 13
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_33 :
    m7ba_08babab_odBoxOk 13
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_34 :
    m7ba_08babab_odBoxOk 13
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_35 :
    m7ba_08babab_odBoxOk 13
      ⟨61, 63, 2, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_36 :
    m7ba_08babab_odBoxOk 13
      ⟨63, 65, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_37 :
    m7ba_08babab_odBoxOk 13
      ⟨65, 67, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_38 :
    m7ba_08babab_odBoxOk 13
      ⟨67, 69, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_39 :
    m7ba_08babab_odBoxOk 13
      ⟨69, 71, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_40 :
    m7ba_08babab_odBoxOk 13
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_41 :
    m7ba_08babab_odBoxOk 13
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_42 :
    m7ba_08babab_odBoxOk 13
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_43 :
    m7ba_08babab_odBoxOk 13
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_44 :
    m7ba_08babab_odBoxOk 13
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od13_45 :
    m7ba_08babab_odBoxOk 13
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_08babab_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babab_pPos m7ba_08babab_pNeg m7ba_08babab_pPosCol m7ba_08babab_pNegCol
      4096 4099 10675 10680 8000 13
      48 1 14 1 m7ba_08babab_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od13_45 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_08babab_od14_0 :
    m7ba_08babab_odBoxOk 14
      ⟨60, 61, 4, 33, 9, 4, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od14_1 :
    m7ba_08babab_odBoxOk 14
      ⟨61, 62, 4, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od14_2 :
    m7ba_08babab_odBoxOk 14
      ⟨62, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od14_3 :
    m7ba_08babab_odBoxOk 14
      ⟨63, 64, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od14_4 :
    m7ba_08babab_odBoxOk 14
      ⟨64, 65, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od14_5 :
    m7ba_08babab_odBoxOk 14
      ⟨65, 67, 4, 32, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od14_6 :
    m7ba_08babab_odBoxOk 14
      ⟨67, 69, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od14_7 :
    m7ba_08babab_odBoxOk 14
      ⟨69, 71, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od14_8 :
    m7ba_08babab_odBoxOk 14
      ⟨71, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od14_9 :
    m7ba_08babab_odBoxOk 14
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od14_10 :
    m7ba_08babab_odBoxOk 14
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od14_11 :
    m7ba_08babab_odBoxOk 14
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od14_12 :
    m7ba_08babab_odBoxOk 14
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od14_13 :
    m7ba_08babab_odBoxOk 14
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od14_14 :
    m7ba_08babab_odBoxOk 14
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od14_15 :
    m7ba_08babab_odBoxOk 14
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od14_16 :
    m7ba_08babab_odBoxOk 14
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od14_17 :
    m7ba_08babab_odBoxOk 14
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od14_18 :
    m7ba_08babab_odBoxOk 14
      ⟨91, 95, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od14_19 :
    m7ba_08babab_odBoxOk 14
      ⟨95, 99, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od14_20 :
    m7ba_08babab_odBoxOk 14
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od14_21 :
    m7ba_08babab_odBoxOk 14
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od14_22 :
    m7ba_08babab_odBoxOk 14
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od14_23 :
    m7ba_08babab_odBoxOk 14
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od14_24 :
    m7ba_08babab_odBoxOk 14
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od14_25 :
    m7ba_08babab_odBoxOk 14
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od14_26 :
    m7ba_08babab_odBoxOk 14
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od14_27 :
    m7ba_08babab_odBoxOk 14
      ⟨127, 131, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od14_28 :
    m7ba_08babab_odBoxOk 14
      ⟨131, 135, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od14_29 :
    m7ba_08babab_odBoxOk 14
      ⟨135, 143, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od14_30 :
    m7ba_08babab_odBoxOk 14
      ⟨143, 151, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od14_31 :
    m7ba_08babab_odBoxOk 14
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od14_32 :
    m7ba_08babab_odBoxOk 14
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od14_33 :
    m7ba_08babab_odBoxOk 14
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od14_34 :
    m7ba_08babab_odBoxOk 14
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od14_35 :
    m7ba_08babab_odBoxOk 14
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_08babab_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babab_pPos m7ba_08babab_pNeg m7ba_08babab_pPosCol m7ba_08babab_pNegCol
      4096 4099 10675 10680 8000 14
      48 1 15 1 m7ba_08babab_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od14_35 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_08babab_od15_0 :
    m7ba_08babab_odBoxOk 15
      ⟨64, 65, 4, 32, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_1 :
    m7ba_08babab_odBoxOk 15
      ⟨65, 66, 4, 32, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_2 :
    m7ba_08babab_odBoxOk 15
      ⟨66, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_3 :
    m7ba_08babab_odBoxOk 15
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_4 :
    m7ba_08babab_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_5 :
    m7ba_08babab_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_6 :
    m7ba_08babab_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_7 :
    m7ba_08babab_odBoxOk 15
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_8 :
    m7ba_08babab_odBoxOk 15
      ⟨72, 73, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_9 :
    m7ba_08babab_odBoxOk 15
      ⟨73, 74, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_10 :
    m7ba_08babab_odBoxOk 15
      ⟨74, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_11 :
    m7ba_08babab_odBoxOk 15
      ⟨75, 76, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_12 :
    m7ba_08babab_odBoxOk 15
      ⟨76, 77, 4, 29, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_13 :
    m7ba_08babab_odBoxOk 15
      ⟨77, 78, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_14 :
    m7ba_08babab_odBoxOk 15
      ⟨78, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_15 :
    m7ba_08babab_odBoxOk 15
      ⟨79, 80, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_16 :
    m7ba_08babab_odBoxOk 15
      ⟨80, 81, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_17 :
    m7ba_08babab_odBoxOk 15
      ⟨81, 83, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_18 :
    m7ba_08babab_odBoxOk 15
      ⟨83, 85, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_19 :
    m7ba_08babab_odBoxOk 15
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_20 :
    m7ba_08babab_odBoxOk 15
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_21 :
    m7ba_08babab_odBoxOk 15
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_22 :
    m7ba_08babab_odBoxOk 15
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_23 :
    m7ba_08babab_odBoxOk 15
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_24 :
    m7ba_08babab_odBoxOk 15
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_25 :
    m7ba_08babab_odBoxOk 15
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_26 :
    m7ba_08babab_odBoxOk 15
      ⟨99, 103, 4, 24, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_27 :
    m7ba_08babab_odBoxOk 15
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_28 :
    m7ba_08babab_odBoxOk 15
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_29 :
    m7ba_08babab_odBoxOk 15
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_30 :
    m7ba_08babab_odBoxOk 15
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_31 :
    m7ba_08babab_odBoxOk 15
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_32 :
    m7ba_08babab_odBoxOk 15
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_33 :
    m7ba_08babab_odBoxOk 15
      ⟨127, 131, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_34 :
    m7ba_08babab_odBoxOk 15
      ⟨131, 135, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_35 :
    m7ba_08babab_odBoxOk 15
      ⟨135, 139, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_36 :
    m7ba_08babab_odBoxOk 15
      ⟨139, 143, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_37 :
    m7ba_08babab_odBoxOk 15
      ⟨143, 151, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_38 :
    m7ba_08babab_odBoxOk 15
      ⟨151, 159, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_39 :
    m7ba_08babab_odBoxOk 15
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_40 :
    m7ba_08babab_odBoxOk 15
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_41 :
    m7ba_08babab_odBoxOk 15
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od15_42 :
    m7ba_08babab_odBoxOk 15
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_08babab_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babab_pPos m7ba_08babab_pNeg m7ba_08babab_pPosCol m7ba_08babab_pNegCol
      4096 4099 10675 10680 8000 15
      48 1 16 1 m7ba_08babab_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od15_42 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
