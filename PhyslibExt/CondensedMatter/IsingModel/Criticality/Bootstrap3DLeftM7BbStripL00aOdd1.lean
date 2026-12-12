/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbStripL00aCore

/-!
# Mixed Odd Chunk 1 for `[0.512,0.5135]x[1.35375,1.355625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m7bbsl_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbsl_00a_od1_0 :
    m7bbsl_00a_odBoxOk 1
      ⟨16, 17, 8, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_1 :
    m7bbsl_00a_odBoxOk 1
      ⟨17, 18, 8, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_2 :
    m7bbsl_00a_odBoxOk 1
      ⟨18, 19, 8, 46, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_3 :
    m7bbsl_00a_odBoxOk 1
      ⟨19, 20, 8, 46, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_4 :
    m7bbsl_00a_odBoxOk 1
      ⟨20, 21, 8, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_5 :
    m7bbsl_00a_odBoxOk 1
      ⟨21, 22, 8, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_6 :
    m7bbsl_00a_odBoxOk 1
      ⟨22, 23, 8, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_7 :
    m7bbsl_00a_odBoxOk 1
      ⟨23, 24, 8, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_8 :
    m7bbsl_00a_odBoxOk 1
      ⟨24, 25, 8, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_9 :
    m7bbsl_00a_odBoxOk 1
      ⟨25, 26, 8, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_10 :
    m7bbsl_00a_odBoxOk 1
      ⟨26, 27, 8, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_11 :
    m7bbsl_00a_odBoxOk 1
      ⟨27, 28, 8, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_12 :
    m7bbsl_00a_odBoxOk 1
      ⟨28, 29, 8, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_13 :
    m7bbsl_00a_odBoxOk 1
      ⟨29, 30, 8, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_14 :
    m7bbsl_00a_odBoxOk 1
      ⟨30, 31, 8, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_15 :
    m7bbsl_00a_odBoxOk 1
      ⟨31, 32, 8, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_16 :
    m7bbsl_00a_odBoxOk 1
      ⟨32, 33, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_17 :
    m7bbsl_00a_odBoxOk 1
      ⟨33, 34, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_18 :
    m7bbsl_00a_odBoxOk 1
      ⟨34, 35, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_19 :
    m7bbsl_00a_odBoxOk 1
      ⟨35, 36, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_20 :
    m7bbsl_00a_odBoxOk 1
      ⟨36, 37, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_21 :
    m7bbsl_00a_odBoxOk 1
      ⟨37, 38, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_22 :
    m7bbsl_00a_odBoxOk 1
      ⟨38, 39, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_23 :
    m7bbsl_00a_odBoxOk 1
      ⟨39, 40, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_24 :
    m7bbsl_00a_odBoxOk 1
      ⟨40, 41, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_25 :
    m7bbsl_00a_odBoxOk 1
      ⟨41, 42, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_26 :
    m7bbsl_00a_odBoxOk 1
      ⟨42, 43, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_27 :
    m7bbsl_00a_odBoxOk 1
      ⟨43, 44, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_28 :
    m7bbsl_00a_odBoxOk 1
      ⟨44, 45, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_29 :
    m7bbsl_00a_odBoxOk 1
      ⟨45, 46, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_30 :
    m7bbsl_00a_odBoxOk 1
      ⟨23, 24, 4, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_31 :
    m7bbsl_00a_odBoxOk 1
      ⟨24, 25, 4, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_32 :
    m7bbsl_00a_odBoxOk 1
      ⟨25, 26, 4, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_33 :
    m7bbsl_00a_odBoxOk 1
      ⟨26, 27, 4, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_34 :
    m7bbsl_00a_odBoxOk 1
      ⟨27, 28, 4, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_35 :
    m7bbsl_00a_odBoxOk 1
      ⟨28, 29, 4, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_36 :
    m7bbsl_00a_odBoxOk 1
      ⟨29, 30, 4, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_37 :
    m7bbsl_00a_odBoxOk 1
      ⟨30, 31, 4, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_38 :
    m7bbsl_00a_odBoxOk 1
      ⟨31, 32, 4, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_39 :
    m7bbsl_00a_odBoxOk 1
      ⟨32, 33, 4, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_40 :
    m7bbsl_00a_odBoxOk 1
      ⟨33, 34, 4, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_41 :
    m7bbsl_00a_odBoxOk 1
      ⟨34, 35, 4, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_42 :
    m7bbsl_00a_odBoxOk 1
      ⟨35, 36, 4, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_43 :
    m7bbsl_00a_odBoxOk 1
      ⟨36, 37, 4, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_44 :
    m7bbsl_00a_odBoxOk 1
      ⟨37, 38, 4, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_45 :
    m7bbsl_00a_odBoxOk 1
      ⟨38, 39, 4, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_46 :
    m7bbsl_00a_odBoxOk 1
      ⟨39, 40, 4, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_47 :
    m7bbsl_00a_odBoxOk 1
      ⟨40, 41, 4, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_48 :
    m7bbsl_00a_odBoxOk 1
      ⟨41, 42, 4, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_49 :
    m7bbsl_00a_odBoxOk 1
      ⟨42, 43, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_50 :
    m7bbsl_00a_odBoxOk 1
      ⟨43, 44, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_51 :
    m7bbsl_00a_odBoxOk 1
      ⟨44, 45, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_52 :
    m7bbsl_00a_odBoxOk 1
      ⟨45, 46, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_53 :
    m7bbsl_00a_odBoxOk 1
      ⟨46, 47, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_54 :
    m7bbsl_00a_odBoxOk 1
      ⟨47, 48, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_55 :
    m7bbsl_00a_odBoxOk 1
      ⟨48, 49, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_56 :
    m7bbsl_00a_odBoxOk 1
      ⟨49, 50, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_57 :
    m7bbsl_00a_odBoxOk 1
      ⟨50, 51, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_58 :
    m7bbsl_00a_odBoxOk 1
      ⟨51, 52, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_59 :
    m7bbsl_00a_odBoxOk 1
      ⟨52, 53, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_60 :
    m7bbsl_00a_odBoxOk 1
      ⟨53, 54, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_61 :
    m7bbsl_00a_odBoxOk 1
      ⟨54, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_62 :
    m7bbsl_00a_odBoxOk 1
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_63 :
    m7bbsl_00a_odBoxOk 1
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_64 :
    m7bbsl_00a_odBoxOk 1
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_65 :
    m7bbsl_00a_odBoxOk 1
      ⟨58, 59, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_66 :
    m7bbsl_00a_odBoxOk 1
      ⟨59, 60, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_67 :
    m7bbsl_00a_odBoxOk 1
      ⟨60, 61, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_68 :
    m7bbsl_00a_odBoxOk 1
      ⟨61, 62, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_69 :
    m7bbsl_00a_odBoxOk 1
      ⟨31, 32, 2, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_70 :
    m7bbsl_00a_odBoxOk 1
      ⟨32, 33, 2, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_71 :
    m7bbsl_00a_odBoxOk 1
      ⟨33, 34, 2, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_72 :
    m7bbsl_00a_odBoxOk 1
      ⟨34, 35, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_73 :
    m7bbsl_00a_odBoxOk 1
      ⟨35, 36, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_74 :
    m7bbsl_00a_odBoxOk 1
      ⟨36, 37, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_75 :
    m7bbsl_00a_odBoxOk 1
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_76 :
    m7bbsl_00a_odBoxOk 1
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_77 :
    m7bbsl_00a_odBoxOk 1
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_78 :
    m7bbsl_00a_odBoxOk 1
      ⟨40, 41, 2, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_79 :
    m7bbsl_00a_odBoxOk 1
      ⟨41, 43, 2, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_80 :
    m7bbsl_00a_odBoxOk 1
      ⟨43, 45, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_81 :
    m7bbsl_00a_odBoxOk 1
      ⟨45, 47, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_82 :
    m7bbsl_00a_odBoxOk 1
      ⟨47, 49, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_83 :
    m7bbsl_00a_odBoxOk 1
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_84 :
    m7bbsl_00a_odBoxOk 1
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_85 :
    m7bbsl_00a_odBoxOk 1
      ⟨53, 55, 2, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_86 :
    m7bbsl_00a_odBoxOk 1
      ⟨55, 57, 2, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_87 :
    m7bbsl_00a_odBoxOk 1
      ⟨57, 59, 2, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_88 :
    m7bbsl_00a_odBoxOk 1
      ⟨59, 61, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_89 :
    m7bbsl_00a_odBoxOk 1
      ⟨61, 65, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_90 :
    m7bbsl_00a_odBoxOk 1
      ⟨65, 69, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_91 :
    m7bbsl_00a_odBoxOk 1
      ⟨69, 73, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_92 :
    m7bbsl_00a_odBoxOk 1
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_93 :
    m7bbsl_00a_odBoxOk 1
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_94 :
    m7bbsl_00a_odBoxOk 1
      ⟨81, 85, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_95 :
    m7bbsl_00a_odBoxOk 1
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_96 :
    m7bbsl_00a_odBoxOk 1
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_97 :
    m7bbsl_00a_odBoxOk 1
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_pPos m7bbsl_00a_pNeg m7bbsl_00a_pPosCol m7bbsl_00a_pNegCol
      4096 4108 10830 10845 8000 1
      48 1
      53 4 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_pPos m7bbsl_00a_pNeg m7bbsl_00a_pPosCol m7bbsl_00a_pNegCol
      4096 4108 10830 10845 8000 1
      48 1
      2 1 (m7bbsl_00a_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_59 <|
  hr
private theorem m7bbsl_00a_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_pPos m7bbsl_00a_pNeg m7bbsl_00a_pPosCol m7bbsl_00a_pNegCol
      4096 4108 10830 10845 8000 1
      48 1
      53 4 m7bbsl_00a_od1_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od1_97 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbsl_00a_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_pPos m7bbsl_00a_pNeg m7bbsl_00a_pPosCol m7bbsl_00a_pNegCol
      4096 4108 10830 10845 8000 1
      48 1
      2 1 m7bbsl_00a_od1_boxes = true :=
  m7bbsl_00a_od1_ok_s0 <|
  m7bbsl_00a_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
