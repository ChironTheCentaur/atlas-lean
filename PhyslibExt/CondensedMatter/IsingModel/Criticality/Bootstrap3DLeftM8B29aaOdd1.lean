/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B29aaCore

/-!
# Mixed Odd Chunk 1 for `[0.516,0.517]x[1.345,1.34625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m8b_29aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_29aa_od1_0 :
    m8b_29aa_odBoxOk 1
      ⟨32, 33, 16, 46, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_1 :
    m8b_29aa_odBoxOk 1
      ⟨33, 35, 16, 46, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_2 :
    m8b_29aa_odBoxOk 1
      ⟨35, 37, 16, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_3 :
    m8b_29aa_odBoxOk 1
      ⟨37, 39, 16, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_4 :
    m8b_29aa_odBoxOk 1
      ⟨39, 41, 16, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_5 :
    m8b_29aa_odBoxOk 1
      ⟨41, 43, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_6 :
    m8b_29aa_odBoxOk 1
      ⟨43, 45, 16, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_7 :
    m8b_29aa_odBoxOk 1
      ⟨45, 47, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_8 :
    m8b_29aa_odBoxOk 1
      ⟨47, 49, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_9 :
    m8b_29aa_odBoxOk 1
      ⟨49, 51, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_10 :
    m8b_29aa_odBoxOk 1
      ⟨51, 53, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_11 :
    m8b_29aa_odBoxOk 1
      ⟨53, 55, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_12 :
    m8b_29aa_odBoxOk 1
      ⟨55, 57, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_13 :
    m8b_29aa_odBoxOk 1
      ⟨57, 59, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_14 :
    m8b_29aa_odBoxOk 1
      ⟨59, 61, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_15 :
    m8b_29aa_odBoxOk 1
      ⟨61, 63, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_16 :
    m8b_29aa_odBoxOk 1
      ⟨63, 65, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_17 :
    m8b_29aa_odBoxOk 1
      ⟨65, 67, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_18 :
    m8b_29aa_odBoxOk 1
      ⟨67, 69, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_19 :
    m8b_29aa_odBoxOk 1
      ⟨69, 71, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_20 :
    m8b_29aa_odBoxOk 1
      ⟨71, 73, 16, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_21 :
    m8b_29aa_odBoxOk 1
      ⟨73, 75, 16, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_22 :
    m8b_29aa_odBoxOk 1
      ⟨75, 77, 16, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_23 :
    m8b_29aa_odBoxOk 1
      ⟨77, 79, 16, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_24 :
    m8b_29aa_odBoxOk 1
      ⟨79, 81, 16, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_25 :
    m8b_29aa_odBoxOk 1
      ⟨81, 82, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_26 :
    m8b_29aa_odBoxOk 1
      ⟨82, 83, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_27 :
    m8b_29aa_odBoxOk 1
      ⟨83, 84, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_28 :
    m8b_29aa_odBoxOk 1
      ⟨84, 85, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_29 :
    m8b_29aa_odBoxOk 1
      ⟨85, 86, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_30 :
    m8b_29aa_odBoxOk 1
      ⟨86, 87, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_31 :
    m8b_29aa_odBoxOk 1
      ⟨87, 89, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_32 :
    m8b_29aa_odBoxOk 1
      ⟨89, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_33 :
    m8b_29aa_odBoxOk 1
      ⟨91, 93, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_34 :
    m8b_29aa_odBoxOk 1
      ⟨93, 95, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_35 :
    m8b_29aa_odBoxOk 1
      ⟨95, 97, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_36 :
    m8b_29aa_odBoxOk 1
      ⟨97, 99, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_37 :
    m8b_29aa_odBoxOk 1
      ⟨99, 101, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_38 :
    m8b_29aa_odBoxOk 1
      ⟨101, 103, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_39 :
    m8b_29aa_odBoxOk 1
      ⟨103, 105, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_40 :
    m8b_29aa_odBoxOk 1
      ⟨105, 107, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_41 :
    m8b_29aa_odBoxOk 1
      ⟨107, 109, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_42 :
    m8b_29aa_odBoxOk 1
      ⟨109, 111, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_43 :
    m8b_29aa_odBoxOk 1
      ⟨111, 113, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_44 :
    m8b_29aa_odBoxOk 1
      ⟨113, 115, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_45 :
    m8b_29aa_odBoxOk 1
      ⟨115, 117, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_46 :
    m8b_29aa_odBoxOk 1
      ⟨117, 119, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_47 :
    m8b_29aa_odBoxOk 1
      ⟨119, 123, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_48 :
    m8b_29aa_odBoxOk 1
      ⟨123, 127, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_49 :
    m8b_29aa_odBoxOk 1
      ⟨127, 131, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_50 :
    m8b_29aa_odBoxOk 1
      ⟨131, 135, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_51 :
    m8b_29aa_odBoxOk 1
      ⟨135, 139, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_52 :
    m8b_29aa_odBoxOk 1
      ⟨139, 143, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_53 :
    m8b_29aa_odBoxOk 1
      ⟨143, 147, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_54 :
    m8b_29aa_odBoxOk 1
      ⟨147, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_55 :
    m8b_29aa_odBoxOk 1
      ⟨151, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_56 :
    m8b_29aa_odBoxOk 1
      ⟨155, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_57 :
    m8b_29aa_odBoxOk 1
      ⟨159, 163, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_58 :
    m8b_29aa_odBoxOk 1
      ⟨163, 167, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_59 :
    m8b_29aa_odBoxOk 1
      ⟨167, 171, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_60 :
    m8b_29aa_odBoxOk 1
      ⟨171, 175, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_61 :
    m8b_29aa_odBoxOk 1
      ⟨175, 179, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_62 :
    m8b_29aa_odBoxOk 1
      ⟨179, 183, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_63 :
    m8b_29aa_odBoxOk 1
      ⟨183, 187, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_64 :
    m8b_29aa_odBoxOk 1
      ⟨187, 191, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_65 :
    m8b_29aa_odBoxOk 1
      ⟨191, 195, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_66 :
    m8b_29aa_odBoxOk 1
      ⟨195, 199, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_67 :
    m8b_29aa_odBoxOk 1
      ⟨199, 203, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_68 :
    m8b_29aa_odBoxOk 1
      ⟨203, 211, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_69 :
    m8b_29aa_odBoxOk 1
      ⟨211, 219, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_70 :
    m8b_29aa_odBoxOk 1
      ⟨219, 227, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_71 :
    m8b_29aa_odBoxOk 1
      ⟨227, 235, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_72 :
    m8b_29aa_odBoxOk 1
      ⟨235, 243, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_73 :
    m8b_29aa_odBoxOk 1
      ⟨243, 251, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_74 :
    m8b_29aa_odBoxOk 1
      ⟨251, 259, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_75 :
    m8b_29aa_odBoxOk 1
      ⟨259, 267, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_76 :
    m8b_29aa_odBoxOk 1
      ⟨267, 275, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_77 :
    m8b_29aa_odBoxOk 1
      ⟨275, 283, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_78 :
    m8b_29aa_odBoxOk 1
      ⟨283, 291, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_79 :
    m8b_29aa_odBoxOk 1
      ⟨291, 307, 16, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_80 :
    m8b_29aa_odBoxOk 1
      ⟨307, 323, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_81 :
    m8b_29aa_odBoxOk 1
      ⟨323, 339, 16, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_82 :
    m8b_29aa_odBoxOk 1
      ⟨339, 355, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_83 :
    m8b_29aa_odBoxOk 1
      ⟨355, 371, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_84 :
    m8b_29aa_odBoxOk 1
      ⟨371, 387, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_85 :
    m8b_29aa_odBoxOk 1
      ⟨387, 403, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_86 :
    m8b_29aa_odBoxOk 1
      ⟨403, 419, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_87 :
    m8b_29aa_odBoxOk 1
      ⟨419, 435, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_88 :
    m8b_29aa_odBoxOk 1
      ⟨435, 451, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_89 :
    m8b_29aa_odBoxOk 1
      ⟨451, 483, 16, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_90 :
    m8b_29aa_odBoxOk 1
      ⟨483, 515, 16, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_91 :
    m8b_29aa_odBoxOk 1
      ⟨515, 547, 16, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_92 :
    m8b_29aa_odBoxOk 1
      ⟨547, 579, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_93 :
    m8b_29aa_odBoxOk 1
      ⟨579, 611, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_94 :
    m8b_29aa_odBoxOk 1
      ⟨611, 643, 16, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_95 :
    m8b_29aa_odBoxOk 1
      ⟨643, 675, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_96 :
    m8b_29aa_odBoxOk 1
      ⟨675, 707, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_97 :
    m8b_29aa_odBoxOk 1
      ⟨1414, 1475, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_98 :
    m8b_29aa_odBoxOk 1
      ⟨1475, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29aa_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_29aa_pPos m8b_29aa_pNeg m8b_29aa_pPosCol m8b_29aa_pNegCol
      2064 2068 5380 5385 4000 1
      48 1
      171 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_29aa_pPos m8b_29aa_pNeg m8b_29aa_pPosCol m8b_29aa_pNegCol
      2064 2068 5380 5385 4000 1
      48 1
      2 1 (m8b_29aa_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_59 <|
  hr
private theorem m8b_29aa_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_29aa_pPos m8b_29aa_pNeg m8b_29aa_pPosCol m8b_29aa_pNegCol
      2064 2068 5380 5385 4000 1
      48 1
      171 16 m8b_29aa_od1_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29aa_od1_98 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_29aa_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_29aa_pPos m8b_29aa_pNeg m8b_29aa_pPosCol m8b_29aa_pNegCol
      2064 2068 5380 5385 4000 1
      48 1
      2 1 m8b_29aa_od1_boxes = true :=
  m8b_29aa_od1_ok_s0 <|
  m8b_29aa_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
