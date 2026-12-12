/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABB05baCore

/-!
# Mixed Odd Chunk 8 for `[0.5165,0.517]x[1.380313,1.381094]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9abb_05ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9abb_05ba_od8_0 :
    m9abb_05ba_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_1 :
    m9abb_05ba_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_2 :
    m9abb_05ba_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_3 :
    m9abb_05ba_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_4 :
    m9abb_05ba_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_5 :
    m9abb_05ba_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_6 :
    m9abb_05ba_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_7 :
    m9abb_05ba_odBoxOk 8
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_8 :
    m9abb_05ba_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_9 :
    m9abb_05ba_odBoxOk 8
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_10 :
    m9abb_05ba_odBoxOk 8
      ⟨158, 159, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_11 :
    m9abb_05ba_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_12 :
    m9abb_05ba_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_13 :
    m9abb_05ba_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_14 :
    m9abb_05ba_odBoxOk 8
      ⟨321, 322, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_15 :
    m9abb_05ba_odBoxOk 8
      ⟨322, 323, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_16 :
    m9abb_05ba_odBoxOk 8
      ⟨646, 647, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_17 :
    m9abb_05ba_odBoxOk 8
      ⟨647, 648, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_18 :
    m9abb_05ba_odBoxOk 8
      ⟨648, 649, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_19 :
    m9abb_05ba_odBoxOk 8
      ⟨649, 650, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_20 :
    m9abb_05ba_odBoxOk 8
      ⟨650, 651, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_21 :
    m9abb_05ba_odBoxOk 8
      ⟨651, 652, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_22 :
    m9abb_05ba_odBoxOk 8
      ⟨652, 653, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_23 :
    m9abb_05ba_odBoxOk 8
      ⟨653, 654, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_24 :
    m9abb_05ba_odBoxOk 8
      ⟨654, 655, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_25 :
    m9abb_05ba_odBoxOk 8
      ⟨655, 656, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_26 :
    m9abb_05ba_odBoxOk 8
      ⟨328, 329, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_27 :
    m9abb_05ba_odBoxOk 8
      ⟨329, 330, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_28 :
    m9abb_05ba_odBoxOk 8
      ⟨330, 331, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_29 :
    m9abb_05ba_odBoxOk 8
      ⟨331, 332, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_30 :
    m9abb_05ba_odBoxOk 8
      ⟨332, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_31 :
    m9abb_05ba_odBoxOk 8
      ⟨333, 334, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_32 :
    m9abb_05ba_odBoxOk 8
      ⟨167, 168, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_33 :
    m9abb_05ba_odBoxOk 8
      ⟨168, 169, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_34 :
    m9abb_05ba_odBoxOk 8
      ⟨169, 170, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_35 :
    m9abb_05ba_odBoxOk 8
      ⟨170, 171, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_36 :
    m9abb_05ba_odBoxOk 8
      ⟨171, 172, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_37 :
    m9abb_05ba_odBoxOk 8
      ⟨172, 173, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_38 :
    m9abb_05ba_odBoxOk 8
      ⟨173, 174, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_39 :
    m9abb_05ba_odBoxOk 8
      ⟨174, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_40 :
    m9abb_05ba_odBoxOk 8
      ⟨175, 176, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_41 :
    m9abb_05ba_odBoxOk 8
      ⟨88, 89, 8, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_42 :
    m9abb_05ba_odBoxOk 8
      ⟨89, 90, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_43 :
    m9abb_05ba_odBoxOk 8
      ⟨90, 91, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_44 :
    m9abb_05ba_odBoxOk 8
      ⟨91, 92, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_45 :
    m9abb_05ba_odBoxOk 8
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_46 :
    m9abb_05ba_odBoxOk 8
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_47 :
    m9abb_05ba_odBoxOk 8
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_48 :
    m9abb_05ba_odBoxOk 8
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_49 :
    m9abb_05ba_odBoxOk 8
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_50 :
    m9abb_05ba_odBoxOk 8
      ⟨97, 98, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_51 :
    m9abb_05ba_odBoxOk 8
      ⟨98, 99, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_52 :
    m9abb_05ba_odBoxOk 8
      ⟨99, 100, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_53 :
    m9abb_05ba_odBoxOk 8
      ⟨100, 101, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_54 :
    m9abb_05ba_odBoxOk 8
      ⟨101, 102, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_55 :
    m9abb_05ba_odBoxOk 8
      ⟨102, 103, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_56 :
    m9abb_05ba_odBoxOk 8
      ⟨103, 104, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_57 :
    m9abb_05ba_odBoxOk 8
      ⟨52, 53, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_58 :
    m9abb_05ba_odBoxOk 8
      ⟨53, 54, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_59 :
    m9abb_05ba_odBoxOk 8
      ⟨54, 55, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_60 :
    m9abb_05ba_odBoxOk 8
      ⟨55, 56, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_61 :
    m9abb_05ba_odBoxOk 8
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_62 :
    m9abb_05ba_odBoxOk 8
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_63 :
    m9abb_05ba_odBoxOk 8
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_64 :
    m9abb_05ba_odBoxOk 8
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_65 :
    m9abb_05ba_odBoxOk 8
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_66 :
    m9abb_05ba_odBoxOk 8
      ⟨61, 62, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_67 :
    m9abb_05ba_odBoxOk 8
      ⟨62, 63, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_68 :
    m9abb_05ba_odBoxOk 8
      ⟨63, 64, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_69 :
    m9abb_05ba_odBoxOk 8
      ⟨64, 65, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_70 :
    m9abb_05ba_odBoxOk 8
      ⟨65, 66, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_71 :
    m9abb_05ba_odBoxOk 8
      ⟨33, 34, 2, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_72 :
    m9abb_05ba_odBoxOk 8
      ⟨34, 35, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_73 :
    m9abb_05ba_odBoxOk 8
      ⟨35, 36, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_74 :
    m9abb_05ba_odBoxOk 8
      ⟨36, 37, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_75 :
    m9abb_05ba_odBoxOk 8
      ⟨37, 38, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_76 :
    m9abb_05ba_odBoxOk 8
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_77 :
    m9abb_05ba_odBoxOk 8
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_78 :
    m9abb_05ba_odBoxOk 8
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_79 :
    m9abb_05ba_odBoxOk 8
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_80 :
    m9abb_05ba_odBoxOk 8
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_81 :
    m9abb_05ba_odBoxOk 8
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_82 :
    m9abb_05ba_odBoxOk 8
      ⟨44, 45, 2, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_83 :
    m9abb_05ba_odBoxOk 8
      ⟨45, 47, 2, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_84 :
    m9abb_05ba_odBoxOk 8
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_85 :
    m9abb_05ba_odBoxOk 8
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_86 :
    m9abb_05ba_odBoxOk 8
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_87 :
    m9abb_05ba_odBoxOk 8
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_88 :
    m9abb_05ba_odBoxOk 8
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_89 :
    m9abb_05ba_odBoxOk 8
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_90 :
    m9abb_05ba_odBoxOk 8
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_91 :
    m9abb_05ba_odBoxOk 8
      ⟨61, 63, 2, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_92 :
    m9abb_05ba_odBoxOk 8
      ⟨63, 65, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_93 :
    m9abb_05ba_odBoxOk 8
      ⟨65, 67, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_94 :
    m9abb_05ba_odBoxOk 8
      ⟨67, 69, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_95 :
    m9abb_05ba_odBoxOk 8
      ⟨69, 71, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_96 :
    m9abb_05ba_odBoxOk 8
      ⟨71, 75, 2, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_97 :
    m9abb_05ba_odBoxOk 8
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_98 :
    m9abb_05ba_odBoxOk 8
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_99 :
    m9abb_05ba_odBoxOk 8
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_100 :
    m9abb_05ba_odBoxOk 8
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_101 :
    m9abb_05ba_odBoxOk 8
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05ba_pPos m9abb_05ba_pNeg m9abb_05ba_pPosCol m9abb_05ba_pNegCol
      16528 16544 44170 44195 32000 8
      48 1
      55 4 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05ba_pPos m9abb_05ba_pNeg m9abb_05ba_pPosCol m9abb_05ba_pNegCol
      16528 16544 44170 44195 32000 8
      48 1
      9 1 (m9abb_05ba_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_59 <|
  hr
private theorem m9abb_05ba_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05ba_pPos m9abb_05ba_pNeg m9abb_05ba_pPosCol m9abb_05ba_pNegCol
      16528 16544 44170 44195 32000 8
      48 1
      55 4 m9abb_05ba_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od8_101 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9abb_05ba_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05ba_pPos m9abb_05ba_pNeg m9abb_05ba_pPosCol m9abb_05ba_pNegCol
      16528 16544 44170 44195 32000 8
      48 1
      9 1 m9abb_05ba_od8_boxes = true :=
  m9abb_05ba_od8_ok_s0 <|
  m9abb_05ba_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
