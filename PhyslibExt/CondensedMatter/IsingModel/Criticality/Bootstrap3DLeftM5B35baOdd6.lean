/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35baCore

/-!
# Mixed Odd Chunk 6 for `[0.5105,0.51125]x[1.3275,1.33]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m5b_35ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_35ba_od6_0 :
    m5b_35ba_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_1 :
    m5b_35ba_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_2 :
    m5b_35ba_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_3 :
    m5b_35ba_odBoxOk 6
      ⟨115, 116, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_4 :
    m5b_35ba_odBoxOk 6
      ⟨116, 117, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_5 :
    m5b_35ba_odBoxOk 6
      ⟨234, 235, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_6 :
    m5b_35ba_odBoxOk 6
      ⟨235, 236, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_7 :
    m5b_35ba_odBoxOk 6
      ⟨236, 237, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_8 :
    m5b_35ba_odBoxOk 6
      ⟨237, 238, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_9 :
    m5b_35ba_odBoxOk 6
      ⟨238, 239, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_10 :
    m5b_35ba_odBoxOk 6
      ⟨239, 240, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_11 :
    m5b_35ba_odBoxOk 6
      ⟨480, 481, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_12 :
    m5b_35ba_odBoxOk 6
      ⟨481, 482, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_13 :
    m5b_35ba_odBoxOk 6
      ⟨482, 483, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_14 :
    m5b_35ba_odBoxOk 6
      ⟨483, 484, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_15 :
    m5b_35ba_odBoxOk 6
      ⟨242, 243, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_16 :
    m5b_35ba_odBoxOk 6
      ⟨243, 244, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_17 :
    m5b_35ba_odBoxOk 6
      ⟨244, 245, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_18 :
    m5b_35ba_odBoxOk 6
      ⟨245, 246, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_19 :
    m5b_35ba_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_20 :
    m5b_35ba_odBoxOk 6
      ⟨247, 248, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_21 :
    m5b_35ba_odBoxOk 6
      ⟨124, 125, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_22 :
    m5b_35ba_odBoxOk 6
      ⟨125, 126, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_23 :
    m5b_35ba_odBoxOk 6
      ⟨126, 127, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_24 :
    m5b_35ba_odBoxOk 6
      ⟨127, 128, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_25 :
    m5b_35ba_odBoxOk 6
      ⟨128, 129, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_26 :
    m5b_35ba_odBoxOk 6
      ⟨129, 130, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_27 :
    m5b_35ba_odBoxOk 6
      ⟨65, 66, 8, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_28 :
    m5b_35ba_odBoxOk 6
      ⟨66, 67, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_29 :
    m5b_35ba_odBoxOk 6
      ⟨67, 68, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_30 :
    m5b_35ba_odBoxOk 6
      ⟨68, 69, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_31 :
    m5b_35ba_odBoxOk 6
      ⟨69, 70, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_32 :
    m5b_35ba_odBoxOk 6
      ⟨70, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_33 :
    m5b_35ba_odBoxOk 6
      ⟨71, 72, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_34 :
    m5b_35ba_odBoxOk 6
      ⟨72, 73, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_35 :
    m5b_35ba_odBoxOk 6
      ⟨73, 74, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_36 :
    m5b_35ba_odBoxOk 6
      ⟨74, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_37 :
    m5b_35ba_odBoxOk 6
      ⟨75, 76, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_38 :
    m5b_35ba_odBoxOk 6
      ⟨76, 77, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_39 :
    m5b_35ba_odBoxOk 6
      ⟨77, 78, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_40 :
    m5b_35ba_odBoxOk 6
      ⟨78, 79, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_41 :
    m5b_35ba_odBoxOk 6
      ⟨79, 80, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_42 :
    m5b_35ba_odBoxOk 6
      ⟨40, 41, 4, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_43 :
    m5b_35ba_odBoxOk 6
      ⟨41, 42, 4, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_44 :
    m5b_35ba_odBoxOk 6
      ⟨42, 43, 4, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_45 :
    m5b_35ba_odBoxOk 6
      ⟨43, 44, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_46 :
    m5b_35ba_odBoxOk 6
      ⟨44, 45, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_47 :
    m5b_35ba_odBoxOk 6
      ⟨45, 46, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_48 :
    m5b_35ba_odBoxOk 6
      ⟨46, 47, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_49 :
    m5b_35ba_odBoxOk 6
      ⟨47, 48, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_50 :
    m5b_35ba_odBoxOk 6
      ⟨48, 49, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_51 :
    m5b_35ba_odBoxOk 6
      ⟨49, 50, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_52 :
    m5b_35ba_odBoxOk 6
      ⟨50, 51, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_53 :
    m5b_35ba_odBoxOk 6
      ⟨51, 52, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_54 :
    m5b_35ba_odBoxOk 6
      ⟨52, 53, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_55 :
    m5b_35ba_odBoxOk 6
      ⟨53, 54, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_56 :
    m5b_35ba_odBoxOk 6
      ⟨54, 55, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_57 :
    m5b_35ba_odBoxOk 6
      ⟨55, 56, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_58 :
    m5b_35ba_odBoxOk 6
      ⟨56, 57, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_59 :
    m5b_35ba_odBoxOk 6
      ⟨57, 58, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_60 :
    m5b_35ba_odBoxOk 6
      ⟨29, 30, 2, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_61 :
    m5b_35ba_odBoxOk 6
      ⟨30, 31, 2, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_62 :
    m5b_35ba_odBoxOk 6
      ⟨31, 32, 2, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_63 :
    m5b_35ba_odBoxOk 6
      ⟨32, 33, 2, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_64 :
    m5b_35ba_odBoxOk 6
      ⟨33, 34, 2, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_65 :
    m5b_35ba_odBoxOk 6
      ⟨34, 35, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_66 :
    m5b_35ba_odBoxOk 6
      ⟨35, 36, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_67 :
    m5b_35ba_odBoxOk 6
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_68 :
    m5b_35ba_odBoxOk 6
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_69 :
    m5b_35ba_odBoxOk 6
      ⟨19, 20, 1, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_70 :
    m5b_35ba_odBoxOk 6
      ⟨20, 21, 1, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_71 :
    m5b_35ba_odBoxOk 6
      ⟨21, 22, 1, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_72 :
    m5b_35ba_odBoxOk 6
      ⟨22, 23, 1, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_73 :
    m5b_35ba_odBoxOk 6
      ⟨23, 24, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_74 :
    m5b_35ba_odBoxOk 6
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_75 :
    m5b_35ba_odBoxOk 6
      ⟨25, 26, 1, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_76 :
    m5b_35ba_odBoxOk 6
      ⟨26, 27, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_77 :
    m5b_35ba_odBoxOk 6
      ⟨27, 28, 1, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_78 :
    m5b_35ba_odBoxOk 6
      ⟨28, 30, 1, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_79 :
    m5b_35ba_odBoxOk 6
      ⟨30, 32, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_80 :
    m5b_35ba_odBoxOk 6
      ⟨32, 34, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_81 :
    m5b_35ba_odBoxOk 6
      ⟨34, 36, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_82 :
    m5b_35ba_odBoxOk 6
      ⟨36, 38, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_83 :
    m5b_35ba_odBoxOk 6
      ⟨38, 40, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_84 :
    m5b_35ba_odBoxOk 6
      ⟨40, 42, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_85 :
    m5b_35ba_odBoxOk 6
      ⟨42, 44, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_86 :
    m5b_35ba_odBoxOk 6
      ⟨44, 46, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_87 :
    m5b_35ba_odBoxOk 6
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35ba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35ba_pPos m5b_35ba_pNeg m5b_35ba_pPosCol m5b_35ba_pNegCol
      2042 2045 5310 5320 4000 6
      48 1
      58 4 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35ba_pPos m5b_35ba_pNeg m5b_35ba_pPosCol m5b_35ba_pNegCol
      2042 2045 5310 5320 4000 6
      48 1
      7 1 (m5b_35ba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_59 <|
  hr
private theorem m5b_35ba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35ba_pPos m5b_35ba_pNeg m5b_35ba_pPosCol m5b_35ba_pNegCol
      2042 2045 5310 5320 4000 6
      48 1
      58 4 m5b_35ba_od6_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35ba_od6_87 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m5b_35ba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35ba_pPos m5b_35ba_pNeg m5b_35ba_pPosCol m5b_35ba_pNegCol
      2042 2045 5310 5320 4000 6
      48 1
      7 1 m5b_35ba_od6_boxes = true :=
  m5b_35ba_od6_ok_s0 <|
  m5b_35ba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
