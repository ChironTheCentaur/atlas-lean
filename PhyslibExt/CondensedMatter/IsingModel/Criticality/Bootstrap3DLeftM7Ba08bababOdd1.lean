/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08bababCore

/-!
# Mixed Odd Chunk 1 for `[0.512,0.512375]x[1.334375,1.335]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m7ba_08babab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_08babab_od1_0 :
    m7ba_08babab_odBoxOk 1
      ⟨32, 33, 16, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_1 :
    m7ba_08babab_odBoxOk 1
      ⟨33, 35, 16, 46, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_2 :
    m7ba_08babab_odBoxOk 1
      ⟨35, 37, 16, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_3 :
    m7ba_08babab_odBoxOk 1
      ⟨37, 39, 16, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_4 :
    m7ba_08babab_odBoxOk 1
      ⟨39, 41, 16, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_5 :
    m7ba_08babab_odBoxOk 1
      ⟨41, 42, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_6 :
    m7ba_08babab_odBoxOk 1
      ⟨42, 43, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_7 :
    m7ba_08babab_odBoxOk 1
      ⟨43, 44, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_8 :
    m7ba_08babab_odBoxOk 1
      ⟨22, 23, 8, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_9 :
    m7ba_08babab_odBoxOk 1
      ⟨23, 24, 8, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_10 :
    m7ba_08babab_odBoxOk 1
      ⟨24, 25, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_11 :
    m7ba_08babab_odBoxOk 1
      ⟨25, 26, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_12 :
    m7ba_08babab_odBoxOk 1
      ⟨26, 27, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_13 :
    m7ba_08babab_odBoxOk 1
      ⟨27, 28, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_14 :
    m7ba_08babab_odBoxOk 1
      ⟨28, 29, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_15 :
    m7ba_08babab_odBoxOk 1
      ⟨29, 30, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_16 :
    m7ba_08babab_odBoxOk 1
      ⟨30, 31, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_17 :
    m7ba_08babab_odBoxOk 1
      ⟨31, 32, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_18 :
    m7ba_08babab_odBoxOk 1
      ⟨32, 33, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_19 :
    m7ba_08babab_odBoxOk 1
      ⟨33, 34, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_20 :
    m7ba_08babab_odBoxOk 1
      ⟨34, 35, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_21 :
    m7ba_08babab_odBoxOk 1
      ⟨35, 36, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_22 :
    m7ba_08babab_odBoxOk 1
      ⟨36, 37, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_23 :
    m7ba_08babab_odBoxOk 1
      ⟨37, 38, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_24 :
    m7ba_08babab_odBoxOk 1
      ⟨38, 39, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_25 :
    m7ba_08babab_odBoxOk 1
      ⟨39, 40, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_26 :
    m7ba_08babab_odBoxOk 1
      ⟨40, 41, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_27 :
    m7ba_08babab_odBoxOk 1
      ⟨41, 42, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_28 :
    m7ba_08babab_odBoxOk 1
      ⟨42, 43, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_29 :
    m7ba_08babab_odBoxOk 1
      ⟨43, 44, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_30 :
    m7ba_08babab_odBoxOk 1
      ⟨44, 45, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_31 :
    m7ba_08babab_odBoxOk 1
      ⟨45, 47, 8, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_32 :
    m7ba_08babab_odBoxOk 1
      ⟨47, 49, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_33 :
    m7ba_08babab_odBoxOk 1
      ⟨49, 51, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_34 :
    m7ba_08babab_odBoxOk 1
      ⟨51, 53, 8, 42, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_35 :
    m7ba_08babab_odBoxOk 1
      ⟨53, 55, 8, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_36 :
    m7ba_08babab_odBoxOk 1
      ⟨55, 57, 8, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_37 :
    m7ba_08babab_odBoxOk 1
      ⟨57, 59, 8, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_38 :
    m7ba_08babab_odBoxOk 1
      ⟨59, 61, 8, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_39 :
    m7ba_08babab_odBoxOk 1
      ⟨61, 63, 8, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_40 :
    m7ba_08babab_odBoxOk 1
      ⟨63, 65, 8, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_41 :
    m7ba_08babab_odBoxOk 1
      ⟨65, 67, 8, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_42 :
    m7ba_08babab_odBoxOk 1
      ⟨67, 69, 8, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_43 :
    m7ba_08babab_odBoxOk 1
      ⟨69, 71, 8, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_44 :
    m7ba_08babab_odBoxOk 1
      ⟨71, 75, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_45 :
    m7ba_08babab_odBoxOk 1
      ⟨75, 79, 8, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_46 :
    m7ba_08babab_odBoxOk 1
      ⟨79, 83, 8, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_47 :
    m7ba_08babab_odBoxOk 1
      ⟨83, 87, 8, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_48 :
    m7ba_08babab_odBoxOk 1
      ⟨87, 91, 8, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_49 :
    m7ba_08babab_odBoxOk 1
      ⟨91, 95, 8, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_50 :
    m7ba_08babab_odBoxOk 1
      ⟨95, 99, 8, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_51 :
    m7ba_08babab_odBoxOk 1
      ⟨99, 103, 8, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_52 :
    m7ba_08babab_odBoxOk 1
      ⟨103, 107, 8, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_53 :
    m7ba_08babab_odBoxOk 1
      ⟨107, 111, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_54 :
    m7ba_08babab_odBoxOk 1
      ⟨111, 115, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_55 :
    m7ba_08babab_odBoxOk 1
      ⟨115, 119, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_56 :
    m7ba_08babab_odBoxOk 1
      ⟨119, 123, 8, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_57 :
    m7ba_08babab_odBoxOk 1
      ⟨123, 127, 8, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_58 :
    m7ba_08babab_odBoxOk 1
      ⟨127, 131, 8, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_59 :
    m7ba_08babab_odBoxOk 1
      ⟨131, 135, 8, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_60 :
    m7ba_08babab_odBoxOk 1
      ⟨135, 139, 8, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_61 :
    m7ba_08babab_odBoxOk 1
      ⟨139, 143, 8, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_62 :
    m7ba_08babab_odBoxOk 1
      ⟨143, 147, 8, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_63 :
    m7ba_08babab_odBoxOk 1
      ⟨147, 155, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_64 :
    m7ba_08babab_odBoxOk 1
      ⟨155, 163, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_65 :
    m7ba_08babab_odBoxOk 1
      ⟨163, 171, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_66 :
    m7ba_08babab_odBoxOk 1
      ⟨171, 179, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_67 :
    m7ba_08babab_odBoxOk 1
      ⟨179, 187, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_68 :
    m7ba_08babab_odBoxOk 1
      ⟨187, 195, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_69 :
    m7ba_08babab_odBoxOk 1
      ⟨195, 203, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_70 :
    m7ba_08babab_odBoxOk 1
      ⟨203, 211, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_71 :
    m7ba_08babab_odBoxOk 1
      ⟨211, 219, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_72 :
    m7ba_08babab_odBoxOk 1
      ⟨219, 227, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_73 :
    m7ba_08babab_odBoxOk 1
      ⟨227, 235, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_74 :
    m7ba_08babab_odBoxOk 1
      ⟨235, 243, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_75 :
    m7ba_08babab_odBoxOk 1
      ⟨243, 251, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_76 :
    m7ba_08babab_odBoxOk 1
      ⟨251, 267, 8, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_77 :
    m7ba_08babab_odBoxOk 1
      ⟨267, 283, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_78 :
    m7ba_08babab_odBoxOk 1
      ⟨283, 299, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_79 :
    m7ba_08babab_odBoxOk 1
      ⟨299, 315, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_80 :
    m7ba_08babab_odBoxOk 1
      ⟨315, 331, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_81 :
    m7ba_08babab_odBoxOk 1
      ⟨331, 347, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_82 :
    m7ba_08babab_odBoxOk 1
      ⟨347, 363, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_83 :
    m7ba_08babab_odBoxOk 1
      ⟨363, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babab_pPos m7ba_08babab_pNeg m7ba_08babab_pPosCol m7ba_08babab_pNegCol
      4096 4099 10675 10680 8000 1
      48 1
      135 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babab_pPos m7ba_08babab_pNeg m7ba_08babab_pPosCol m7ba_08babab_pNegCol
      4096 4099 10675 10680 8000 1
      48 1
      2 1 (m7ba_08babab_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_59 <|
  hr
private theorem m7ba_08babab_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babab_pPos m7ba_08babab_pNeg m7ba_08babab_pPosCol m7ba_08babab_pNegCol
      4096 4099 10675 10680 8000 1
      48 1
      135 8 m7ba_08babab_od1_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od1_83 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7ba_08babab_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babab_pPos m7ba_08babab_pNeg m7ba_08babab_pPosCol m7ba_08babab_pNegCol
      4096 4099 10675 10680 8000 1
      48 1
      2 1 m7ba_08babab_od1_boxes = true :=
  m7ba_08babab_od1_ok_s0 <|
  m7ba_08babab_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
