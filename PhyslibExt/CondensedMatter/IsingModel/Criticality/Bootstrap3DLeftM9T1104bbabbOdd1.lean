/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1104bbabbCore

/-!
# Mixed Odd Chunk 1 for `[0.516875,0.517]x[1.404125,1.40425]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m9t11_04bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t11_04bbabb_od1_0 :
    m9t11_04bbabb_odBoxOk 1
      ⟨16, 17, 8, 46, 9, 0, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_1 :
    m9t11_04bbabb_odBoxOk 1
      ⟨17, 18, 8, 46, 10, 0, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_2 :
    m9t11_04bbabb_odBoxOk 1
      ⟨18, 19, 8, 46, 12, 0, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_3 :
    m9t11_04bbabb_odBoxOk 1
      ⟨19, 20, 8, 46, 10, 3, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_4 :
    m9t11_04bbabb_odBoxOk 1
      ⟨40, 41, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_5 :
    m9t11_04bbabb_odBoxOk 1
      ⟨41, 42, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_6 :
    m9t11_04bbabb_odBoxOk 1
      ⟨42, 43, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_7 :
    m9t11_04bbabb_odBoxOk 1
      ⟨43, 44, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_8 :
    m9t11_04bbabb_odBoxOk 1
      ⟨44, 45, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_9 :
    m9t11_04bbabb_odBoxOk 1
      ⟨45, 46, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_10 :
    m9t11_04bbabb_odBoxOk 1
      ⟨46, 47, 16, 46, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_11 :
    m9t11_04bbabb_odBoxOk 1
      ⟨94, 95, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_12 :
    m9t11_04bbabb_odBoxOk 1
      ⟨95, 96, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_13 :
    m9t11_04bbabb_odBoxOk 1
      ⟨96, 97, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_14 :
    m9t11_04bbabb_odBoxOk 1
      ⟨97, 98, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_15 :
    m9t11_04bbabb_odBoxOk 1
      ⟨98, 99, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_16 :
    m9t11_04bbabb_odBoxOk 1
      ⟨99, 100, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_17 :
    m9t11_04bbabb_odBoxOk 1
      ⟨100, 101, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_18 :
    m9t11_04bbabb_odBoxOk 1
      ⟨101, 102, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_19 :
    m9t11_04bbabb_odBoxOk 1
      ⟨102, 103, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_20 :
    m9t11_04bbabb_odBoxOk 1
      ⟨206, 207, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_21 :
    m9t11_04bbabb_odBoxOk 1
      ⟨207, 208, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_22 :
    m9t11_04bbabb_odBoxOk 1
      ⟨208, 209, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_23 :
    m9t11_04bbabb_odBoxOk 1
      ⟨209, 210, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_24 :
    m9t11_04bbabb_odBoxOk 1
      ⟨210, 211, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_25 :
    m9t11_04bbabb_odBoxOk 1
      ⟨211, 212, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_26 :
    m9t11_04bbabb_odBoxOk 1
      ⟨212, 213, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_27 :
    m9t11_04bbabb_odBoxOk 1
      ⟨213, 214, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_28 :
    m9t11_04bbabb_odBoxOk 1
      ⟨214, 215, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_29 :
    m9t11_04bbabb_odBoxOk 1
      ⟨215, 216, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_30 :
    m9t11_04bbabb_odBoxOk 1
      ⟨108, 109, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_31 :
    m9t11_04bbabb_odBoxOk 1
      ⟨109, 110, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_32 :
    m9t11_04bbabb_odBoxOk 1
      ⟨110, 111, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_33 :
    m9t11_04bbabb_odBoxOk 1
      ⟨111, 112, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_34 :
    m9t11_04bbabb_odBoxOk 1
      ⟨112, 113, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_35 :
    m9t11_04bbabb_odBoxOk 1
      ⟨113, 114, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_36 :
    m9t11_04bbabb_odBoxOk 1
      ⟨57, 58, 16, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_37 :
    m9t11_04bbabb_odBoxOk 1
      ⟨58, 59, 16, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_38 :
    m9t11_04bbabb_odBoxOk 1
      ⟨59, 60, 16, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_39 :
    m9t11_04bbabb_odBoxOk 1
      ⟨60, 61, 16, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_40 :
    m9t11_04bbabb_odBoxOk 1
      ⟨61, 62, 16, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_41 :
    m9t11_04bbabb_odBoxOk 1
      ⟨62, 63, 16, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_42 :
    m9t11_04bbabb_odBoxOk 1
      ⟨63, 64, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_43 :
    m9t11_04bbabb_odBoxOk 1
      ⟨32, 33, 8, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_44 :
    m9t11_04bbabb_odBoxOk 1
      ⟨33, 34, 8, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_45 :
    m9t11_04bbabb_odBoxOk 1
      ⟨34, 35, 8, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_46 :
    m9t11_04bbabb_odBoxOk 1
      ⟨35, 36, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_47 :
    m9t11_04bbabb_odBoxOk 1
      ⟨36, 37, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_48 :
    m9t11_04bbabb_odBoxOk 1
      ⟨37, 38, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_49 :
    m9t11_04bbabb_odBoxOk 1
      ⟨38, 39, 8, 44, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_50 :
    m9t11_04bbabb_odBoxOk 1
      ⟨39, 40, 8, 44, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_51 :
    m9t11_04bbabb_odBoxOk 1
      ⟨40, 41, 8, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_52 :
    m9t11_04bbabb_odBoxOk 1
      ⟨41, 43, 8, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_53 :
    m9t11_04bbabb_odBoxOk 1
      ⟨43, 45, 8, 43, 11, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_54 :
    m9t11_04bbabb_odBoxOk 1
      ⟨45, 47, 8, 43, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_55 :
    m9t11_04bbabb_odBoxOk 1
      ⟨47, 49, 8, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_56 :
    m9t11_04bbabb_odBoxOk 1
      ⟨49, 51, 8, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_57 :
    m9t11_04bbabb_odBoxOk 1
      ⟨51, 53, 8, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_58 :
    m9t11_04bbabb_odBoxOk 1
      ⟨53, 55, 8, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_59 :
    m9t11_04bbabb_odBoxOk 1
      ⟨55, 57, 8, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_60 :
    m9t11_04bbabb_odBoxOk 1
      ⟨57, 59, 8, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_61 :
    m9t11_04bbabb_odBoxOk 1
      ⟨59, 61, 8, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_62 :
    m9t11_04bbabb_odBoxOk 1
      ⟨61, 63, 8, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_63 :
    m9t11_04bbabb_odBoxOk 1
      ⟨63, 65, 8, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_64 :
    m9t11_04bbabb_odBoxOk 1
      ⟨65, 67, 8, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_65 :
    m9t11_04bbabb_odBoxOk 1
      ⟨67, 69, 8, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_66 :
    m9t11_04bbabb_odBoxOk 1
      ⟨69, 73, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_67 :
    m9t11_04bbabb_odBoxOk 1
      ⟨73, 77, 8, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_68 :
    m9t11_04bbabb_odBoxOk 1
      ⟨77, 81, 8, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_69 :
    m9t11_04bbabb_odBoxOk 1
      ⟨81, 85, 8, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_70 :
    m9t11_04bbabb_odBoxOk 1
      ⟨85, 89, 8, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_71 :
    m9t11_04bbabb_odBoxOk 1
      ⟨89, 93, 8, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_72 :
    m9t11_04bbabb_odBoxOk 1
      ⟨93, 97, 8, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_73 :
    m9t11_04bbabb_odBoxOk 1
      ⟨97, 101, 8, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_74 :
    m9t11_04bbabb_odBoxOk 1
      ⟨101, 105, 8, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_75 :
    m9t11_04bbabb_odBoxOk 1
      ⟨105, 109, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_76 :
    m9t11_04bbabb_odBoxOk 1
      ⟨109, 113, 8, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_77 :
    m9t11_04bbabb_odBoxOk 1
      ⟨113, 121, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_78 :
    m9t11_04bbabb_odBoxOk 1
      ⟨121, 129, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_79 :
    m9t11_04bbabb_odBoxOk 1
      ⟨129, 137, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_80 :
    m9t11_04bbabb_odBoxOk 1
      ⟨137, 145, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_81 :
    m9t11_04bbabb_odBoxOk 1
      ⟨145, 153, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_82 :
    m9t11_04bbabb_odBoxOk 1
      ⟨153, 161, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_83 :
    m9t11_04bbabb_odBoxOk 1
      ⟨161, 169, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_84 :
    m9t11_04bbabb_odBoxOk 1
      ⟨169, 177, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_85 :
    m9t11_04bbabb_odBoxOk 1
      ⟨177, 193, 8, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_86 :
    m9t11_04bbabb_odBoxOk 1
      ⟨193, 209, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_87 :
    m9t11_04bbabb_odBoxOk 1
      ⟨209, 225, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_88 :
    m9t11_04bbabb_odBoxOk 1
      ⟨225, 241, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_89 :
    m9t11_04bbabb_odBoxOk 1
      ⟨241, 257, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_90 :
    m9t11_04bbabb_odBoxOk 1
      ⟨257, 273, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_91 :
    m9t11_04bbabb_odBoxOk 1
      ⟨273, 289, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_92 :
    m9t11_04bbabb_odBoxOk 1
      ⟨289, 305, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_93 :
    m9t11_04bbabb_odBoxOk 1
      ⟨305, 337, 8, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_94 :
    m9t11_04bbabb_odBoxOk 1
      ⟨337, 369, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_95 :
    m9t11_04bbabb_odBoxOk 1
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04bbabb_pPos m9t11_04bbabb_pNeg m9t11_04bbabb_pPosCol m9t11_04bbabb_pNegCol
      4135 4136 11233 11234 8000 1
      48 1
      57 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04bbabb_pPos m9t11_04bbabb_pNeg m9t11_04bbabb_pPosCol m9t11_04bbabb_pNegCol
      4135 4136 11233 11234 8000 1
      48 1
      2 1 (m9t11_04bbabb_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_59 <|
  hr
private theorem m9t11_04bbabb_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04bbabb_pPos m9t11_04bbabb_pNeg m9t11_04bbabb_pPosCol m9t11_04bbabb_pNegCol
      4135 4136 11233 11234 8000 1
      48 1
      57 8 m9t11_04bbabb_od1_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od1_95 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t11_04bbabb_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04bbabb_pPos m9t11_04bbabb_pNeg m9t11_04bbabb_pPosCol m9t11_04bbabb_pNegCol
      4135 4136 11233 11234 8000 1
      48 1
      2 1 m9t11_04bbabb_od1_boxes = true :=
  m9t11_04bbabb_od1_ok_s0 <|
  m9t11_04bbabb_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
