/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAB05baaCore

/-!
# Mixed Odd Chunk 1 for `[0.5165,0.51675]x[1.367813,1.368594]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m9aab_05baa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aab_05baa_od1_0 :
    m9aab_05baa_odBoxOk 1
      ⟨16, 17, 8, 46, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_1 :
    m9aab_05baa_odBoxOk 1
      ⟨17, 18, 8, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_2 :
    m9aab_05baa_odBoxOk 1
      ⟨18, 19, 8, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_3 :
    m9aab_05baa_odBoxOk 1
      ⟨19, 20, 8, 46, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_4 :
    m9aab_05baa_odBoxOk 1
      ⟨20, 21, 8, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_5 :
    m9aab_05baa_odBoxOk 1
      ⟨21, 22, 8, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_6 :
    m9aab_05baa_odBoxOk 1
      ⟨22, 23, 8, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_7 :
    m9aab_05baa_odBoxOk 1
      ⟨23, 24, 8, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_8 :
    m9aab_05baa_odBoxOk 1
      ⟨24, 25, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_9 :
    m9aab_05baa_odBoxOk 1
      ⟨25, 26, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_10 :
    m9aab_05baa_odBoxOk 1
      ⟨26, 27, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_11 :
    m9aab_05baa_odBoxOk 1
      ⟨27, 28, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_12 :
    m9aab_05baa_odBoxOk 1
      ⟨28, 29, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_13 :
    m9aab_05baa_odBoxOk 1
      ⟨29, 30, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_14 :
    m9aab_05baa_odBoxOk 1
      ⟨30, 31, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_15 :
    m9aab_05baa_odBoxOk 1
      ⟨31, 32, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_16 :
    m9aab_05baa_odBoxOk 1
      ⟨32, 33, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_17 :
    m9aab_05baa_odBoxOk 1
      ⟨33, 34, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_18 :
    m9aab_05baa_odBoxOk 1
      ⟨34, 35, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_19 :
    m9aab_05baa_odBoxOk 1
      ⟨35, 36, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_20 :
    m9aab_05baa_odBoxOk 1
      ⟨36, 37, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_21 :
    m9aab_05baa_odBoxOk 1
      ⟨37, 38, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_22 :
    m9aab_05baa_odBoxOk 1
      ⟨38, 39, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_23 :
    m9aab_05baa_odBoxOk 1
      ⟨39, 40, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_24 :
    m9aab_05baa_odBoxOk 1
      ⟨40, 41, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_25 :
    m9aab_05baa_odBoxOk 1
      ⟨41, 42, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_26 :
    m9aab_05baa_odBoxOk 1
      ⟨42, 43, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_27 :
    m9aab_05baa_odBoxOk 1
      ⟨43, 44, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_28 :
    m9aab_05baa_odBoxOk 1
      ⟨44, 45, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_29 :
    m9aab_05baa_odBoxOk 1
      ⟨45, 46, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_30 :
    m9aab_05baa_odBoxOk 1
      ⟨46, 47, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_31 :
    m9aab_05baa_odBoxOk 1
      ⟨47, 48, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_32 :
    m9aab_05baa_odBoxOk 1
      ⟨48, 49, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_33 :
    m9aab_05baa_odBoxOk 1
      ⟨49, 50, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_34 :
    m9aab_05baa_odBoxOk 1
      ⟨50, 51, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_35 :
    m9aab_05baa_odBoxOk 1
      ⟨51, 52, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_36 :
    m9aab_05baa_odBoxOk 1
      ⟨52, 53, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_37 :
    m9aab_05baa_odBoxOk 1
      ⟨53, 54, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_38 :
    m9aab_05baa_odBoxOk 1
      ⟨27, 28, 4, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_39 :
    m9aab_05baa_odBoxOk 1
      ⟨28, 29, 4, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_40 :
    m9aab_05baa_odBoxOk 1
      ⟨29, 30, 4, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_41 :
    m9aab_05baa_odBoxOk 1
      ⟨30, 31, 4, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_42 :
    m9aab_05baa_odBoxOk 1
      ⟨31, 32, 4, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_43 :
    m9aab_05baa_odBoxOk 1
      ⟨32, 33, 4, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_44 :
    m9aab_05baa_odBoxOk 1
      ⟨33, 34, 4, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_45 :
    m9aab_05baa_odBoxOk 1
      ⟨34, 35, 4, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_46 :
    m9aab_05baa_odBoxOk 1
      ⟨35, 36, 4, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_47 :
    m9aab_05baa_odBoxOk 1
      ⟨36, 37, 4, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_48 :
    m9aab_05baa_odBoxOk 1
      ⟨37, 38, 4, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_49 :
    m9aab_05baa_odBoxOk 1
      ⟨38, 39, 4, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_50 :
    m9aab_05baa_odBoxOk 1
      ⟨39, 40, 4, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_51 :
    m9aab_05baa_odBoxOk 1
      ⟨40, 41, 4, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_52 :
    m9aab_05baa_odBoxOk 1
      ⟨41, 42, 4, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_53 :
    m9aab_05baa_odBoxOk 1
      ⟨42, 43, 4, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_54 :
    m9aab_05baa_odBoxOk 1
      ⟨43, 44, 4, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_55 :
    m9aab_05baa_odBoxOk 1
      ⟨44, 45, 4, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_56 :
    m9aab_05baa_odBoxOk 1
      ⟨45, 46, 4, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_57 :
    m9aab_05baa_odBoxOk 1
      ⟨46, 47, 4, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_58 :
    m9aab_05baa_odBoxOk 1
      ⟨47, 48, 4, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_59 :
    m9aab_05baa_odBoxOk 1
      ⟨48, 49, 4, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_60 :
    m9aab_05baa_odBoxOk 1
      ⟨49, 50, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_61 :
    m9aab_05baa_odBoxOk 1
      ⟨50, 51, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_62 :
    m9aab_05baa_odBoxOk 1
      ⟨51, 52, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_63 :
    m9aab_05baa_odBoxOk 1
      ⟨52, 53, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_64 :
    m9aab_05baa_odBoxOk 1
      ⟨53, 54, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_65 :
    m9aab_05baa_odBoxOk 1
      ⟨54, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_66 :
    m9aab_05baa_odBoxOk 1
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_67 :
    m9aab_05baa_odBoxOk 1
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_68 :
    m9aab_05baa_odBoxOk 1
      ⟨57, 58, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_69 :
    m9aab_05baa_odBoxOk 1
      ⟨58, 59, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_70 :
    m9aab_05baa_odBoxOk 1
      ⟨59, 60, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_71 :
    m9aab_05baa_odBoxOk 1
      ⟨60, 61, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_72 :
    m9aab_05baa_odBoxOk 1
      ⟨61, 62, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_73 :
    m9aab_05baa_odBoxOk 1
      ⟨31, 32, 2, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_74 :
    m9aab_05baa_odBoxOk 1
      ⟨32, 33, 2, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_75 :
    m9aab_05baa_odBoxOk 1
      ⟨33, 34, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_76 :
    m9aab_05baa_odBoxOk 1
      ⟨34, 35, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_77 :
    m9aab_05baa_odBoxOk 1
      ⟨35, 36, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_78 :
    m9aab_05baa_odBoxOk 1
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_79 :
    m9aab_05baa_odBoxOk 1
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_80 :
    m9aab_05baa_odBoxOk 1
      ⟨38, 39, 2, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_81 :
    m9aab_05baa_odBoxOk 1
      ⟨39, 40, 2, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_82 :
    m9aab_05baa_odBoxOk 1
      ⟨40, 41, 2, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_83 :
    m9aab_05baa_odBoxOk 1
      ⟨41, 43, 2, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_84 :
    m9aab_05baa_odBoxOk 1
      ⟨43, 45, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_85 :
    m9aab_05baa_odBoxOk 1
      ⟨45, 47, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_86 :
    m9aab_05baa_odBoxOk 1
      ⟨47, 49, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_87 :
    m9aab_05baa_odBoxOk 1
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_88 :
    m9aab_05baa_odBoxOk 1
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_89 :
    m9aab_05baa_odBoxOk 1
      ⟨53, 55, 2, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_90 :
    m9aab_05baa_odBoxOk 1
      ⟨55, 57, 2, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_91 :
    m9aab_05baa_odBoxOk 1
      ⟨57, 59, 2, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_92 :
    m9aab_05baa_odBoxOk 1
      ⟨59, 61, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_93 :
    m9aab_05baa_odBoxOk 1
      ⟨61, 65, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_94 :
    m9aab_05baa_odBoxOk 1
      ⟨65, 69, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_95 :
    m9aab_05baa_odBoxOk 1
      ⟨69, 73, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_96 :
    m9aab_05baa_odBoxOk 1
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_97 :
    m9aab_05baa_odBoxOk 1
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_98 :
    m9aab_05baa_odBoxOk 1
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_99 :
    m9aab_05baa_odBoxOk 1
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_100 :
    m9aab_05baa_odBoxOk 1
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_101 :
    m9aab_05baa_odBoxOk 1
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05baa_pPos m9aab_05baa_pNeg m9aab_05baa_pPosCol m9aab_05baa_pNegCol
      16528 16536 43770 43795 32000 1
      48 1
      49 4 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05baa_pPos m9aab_05baa_pNeg m9aab_05baa_pPosCol m9aab_05baa_pNegCol
      16528 16536 43770 43795 32000 1
      48 1
      2 1 (m9aab_05baa_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_59 <|
  hr
private theorem m9aab_05baa_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05baa_pPos m9aab_05baa_pNeg m9aab_05baa_pPosCol m9aab_05baa_pNegCol
      16528 16536 43770 43795 32000 1
      48 1
      49 4 m9aab_05baa_od1_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od1_101 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aab_05baa_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05baa_pPos m9aab_05baa_pNeg m9aab_05baa_pPosCol m9aab_05baa_pNegCol
      16528 16536 43770 43795 32000 1
      48 1
      2 1 m9aab_05baa_od1_boxes = true :=
  m9aab_05baa_od1_ok_s0 <|
  m9aab_05baa_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
