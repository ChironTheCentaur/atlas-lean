/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA06bbbCore

/-!
# Mixed Odd Chunk 9 for `[0.51675,0.517]x[1.376406,1.377188]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9aba_06bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aba_06bbb_od9_0 :
    m9aba_06bbb_odBoxOk 9
      ⟨160, 161, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_1 :
    m9aba_06bbb_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_2 :
    m9aba_06bbb_odBoxOk 9
      ⟨162, 163, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_3 :
    m9aba_06bbb_odBoxOk 9
      ⟨163, 164, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_4 :
    m9aba_06bbb_odBoxOk 9
      ⟨164, 165, 16, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_5 :
    m9aba_06bbb_odBoxOk 9
      ⟨330, 331, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_6 :
    m9aba_06bbb_odBoxOk 9
      ⟨331, 332, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_7 :
    m9aba_06bbb_odBoxOk 9
      ⟨332, 333, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_8 :
    m9aba_06bbb_odBoxOk 9
      ⟨333, 334, 32, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_9 :
    m9aba_06bbb_odBoxOk 9
      ⟨668, 669, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_10 :
    m9aba_06bbb_odBoxOk 9
      ⟨669, 670, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_11 :
    m9aba_06bbb_odBoxOk 9
      ⟨670, 671, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_12 :
    m9aba_06bbb_odBoxOk 9
      ⟨671, 672, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_13 :
    m9aba_06bbb_odBoxOk 9
      ⟨672, 673, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_14 :
    m9aba_06bbb_odBoxOk 9
      ⟨673, 674, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_15 :
    m9aba_06bbb_odBoxOk 9
      ⟨674, 675, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_16 :
    m9aba_06bbb_odBoxOk 9
      ⟨675, 676, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_17 :
    m9aba_06bbb_odBoxOk 9
      ⟨338, 339, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_18 :
    m9aba_06bbb_odBoxOk 9
      ⟨339, 340, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_19 :
    m9aba_06bbb_odBoxOk 9
      ⟨340, 341, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_20 :
    m9aba_06bbb_odBoxOk 9
      ⟨341, 342, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_21 :
    m9aba_06bbb_odBoxOk 9
      ⟨171, 172, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_22 :
    m9aba_06bbb_odBoxOk 9
      ⟨172, 173, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_23 :
    m9aba_06bbb_odBoxOk 9
      ⟨173, 174, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_24 :
    m9aba_06bbb_odBoxOk 9
      ⟨174, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_25 :
    m9aba_06bbb_odBoxOk 9
      ⟨175, 176, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_26 :
    m9aba_06bbb_odBoxOk 9
      ⟨88, 89, 8, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_27 :
    m9aba_06bbb_odBoxOk 9
      ⟨89, 90, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_28 :
    m9aba_06bbb_odBoxOk 9
      ⟨90, 91, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_29 :
    m9aba_06bbb_odBoxOk 9
      ⟨91, 92, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_30 :
    m9aba_06bbb_odBoxOk 9
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_31 :
    m9aba_06bbb_odBoxOk 9
      ⟨93, 94, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_32 :
    m9aba_06bbb_odBoxOk 9
      ⟨94, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_33 :
    m9aba_06bbb_odBoxOk 9
      ⟨95, 96, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_34 :
    m9aba_06bbb_odBoxOk 9
      ⟨48, 49, 4, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_35 :
    m9aba_06bbb_odBoxOk 9
      ⟨49, 50, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_36 :
    m9aba_06bbb_odBoxOk 9
      ⟨50, 51, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_37 :
    m9aba_06bbb_odBoxOk 9
      ⟨51, 52, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_38 :
    m9aba_06bbb_odBoxOk 9
      ⟨52, 53, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_39 :
    m9aba_06bbb_odBoxOk 9
      ⟨53, 54, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_40 :
    m9aba_06bbb_odBoxOk 9
      ⟨54, 55, 4, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_41 :
    m9aba_06bbb_odBoxOk 9
      ⟨55, 56, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_42 :
    m9aba_06bbb_odBoxOk 9
      ⟨56, 57, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_43 :
    m9aba_06bbb_odBoxOk 9
      ⟨57, 58, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_44 :
    m9aba_06bbb_odBoxOk 9
      ⟨58, 59, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_45 :
    m9aba_06bbb_odBoxOk 9
      ⟨59, 60, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_46 :
    m9aba_06bbb_odBoxOk 9
      ⟨30, 31, 2, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_47 :
    m9aba_06bbb_odBoxOk 9
      ⟨31, 32, 2, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_48 :
    m9aba_06bbb_odBoxOk 9
      ⟨32, 33, 2, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_49 :
    m9aba_06bbb_odBoxOk 9
      ⟨33, 34, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_50 :
    m9aba_06bbb_odBoxOk 9
      ⟨34, 35, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_51 :
    m9aba_06bbb_odBoxOk 9
      ⟨35, 36, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_52 :
    m9aba_06bbb_odBoxOk 9
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_53 :
    m9aba_06bbb_odBoxOk 9
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_54 :
    m9aba_06bbb_odBoxOk 9
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_55 :
    m9aba_06bbb_odBoxOk 9
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_56 :
    m9aba_06bbb_odBoxOk 9
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_57 :
    m9aba_06bbb_odBoxOk 9
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_58 :
    m9aba_06bbb_odBoxOk 9
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_59 :
    m9aba_06bbb_odBoxOk 9
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_60 :
    m9aba_06bbb_odBoxOk 9
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_61 :
    m9aba_06bbb_odBoxOk 9
      ⟨45, 46, 2, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_62 :
    m9aba_06bbb_odBoxOk 9
      ⟨46, 47, 2, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_63 :
    m9aba_06bbb_odBoxOk 9
      ⟨47, 49, 2, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_64 :
    m9aba_06bbb_odBoxOk 9
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_65 :
    m9aba_06bbb_odBoxOk 9
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_66 :
    m9aba_06bbb_odBoxOk 9
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_67 :
    m9aba_06bbb_odBoxOk 9
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_68 :
    m9aba_06bbb_odBoxOk 9
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_69 :
    m9aba_06bbb_odBoxOk 9
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_70 :
    m9aba_06bbb_odBoxOk 9
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_71 :
    m9aba_06bbb_odBoxOk 9
      ⟨63, 65, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_72 :
    m9aba_06bbb_odBoxOk 9
      ⟨65, 67, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_73 :
    m9aba_06bbb_odBoxOk 9
      ⟨67, 69, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_74 :
    m9aba_06bbb_odBoxOk 9
      ⟨69, 71, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_75 :
    m9aba_06bbb_odBoxOk 9
      ⟨71, 75, 2, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_76 :
    m9aba_06bbb_odBoxOk 9
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_77 :
    m9aba_06bbb_odBoxOk 9
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_78 :
    m9aba_06bbb_odBoxOk 9
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_79 :
    m9aba_06bbb_odBoxOk 9
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_80 :
    m9aba_06bbb_odBoxOk 9
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od9_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bbb_pPos m9aba_06bbb_pNeg m9aba_06bbb_pPosCol m9aba_06bbb_pNegCol
      16536 16544 44045 44070 32000 9
      48 1
      44 2 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bbb_pPos m9aba_06bbb_pNeg m9aba_06bbb_pPosCol m9aba_06bbb_pNegCol
      16536 16544 44045 44070 32000 9
      48 1
      10 1 (m9aba_06bbb_od9_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_59 <|
  hr
private theorem m9aba_06bbb_od9_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bbb_pPos m9aba_06bbb_pNeg m9aba_06bbb_pPosCol m9aba_06bbb_pNegCol
      16536 16544 44045 44070 32000 9
      48 1
      44 2 m9aba_06bbb_od9_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od9_80 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aba_06bbb_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bbb_pPos m9aba_06bbb_pNeg m9aba_06bbb_pPosCol m9aba_06bbb_pNegCol
      16536 16544 44045 44070 32000 9
      48 1
      10 1 m9aba_06bbb_od9_boxes = true :=
  m9aba_06bbb_od9_ok_s0 <|
  m9aba_06bbb_od9_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
