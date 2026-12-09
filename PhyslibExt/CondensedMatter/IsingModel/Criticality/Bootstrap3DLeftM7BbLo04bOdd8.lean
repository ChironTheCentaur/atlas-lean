/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo04bCore

/-!
# Mixed Odd Chunk 8 for `[0.512,0.5135]x[1.351875,1.35375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m7bblo_04b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bblo_04b_od8_0 :
    m7bblo_04b_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_1 :
    m7bblo_04b_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_2 :
    m7bblo_04b_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_3 :
    m7bblo_04b_odBoxOk 8
      ⟨75, 76, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_4 :
    m7bblo_04b_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_5 :
    m7bblo_04b_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_6 :
    m7bblo_04b_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_7 :
    m7bblo_04b_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_8 :
    m7bblo_04b_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_9 :
    m7bblo_04b_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_10 :
    m7bblo_04b_odBoxOk 8
      ⟨158, 159, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_11 :
    m7bblo_04b_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_12 :
    m7bblo_04b_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_13 :
    m7bblo_04b_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_14 :
    m7bblo_04b_odBoxOk 8
      ⟨321, 322, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_15 :
    m7bblo_04b_odBoxOk 8
      ⟨322, 323, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_16 :
    m7bblo_04b_odBoxOk 8
      ⟨323, 324, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_17 :
    m7bblo_04b_odBoxOk 8
      ⟨324, 325, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_18 :
    m7bblo_04b_odBoxOk 8
      ⟨325, 326, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_19 :
    m7bblo_04b_odBoxOk 8
      ⟨326, 327, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_20 :
    m7bblo_04b_odBoxOk 8
      ⟨327, 328, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_21 :
    m7bblo_04b_odBoxOk 8
      ⟨328, 329, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_22 :
    m7bblo_04b_odBoxOk 8
      ⟨329, 330, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_23 :
    m7bblo_04b_odBoxOk 8
      ⟨330, 331, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_24 :
    m7bblo_04b_odBoxOk 8
      ⟨331, 332, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_25 :
    m7bblo_04b_odBoxOk 8
      ⟨166, 167, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_26 :
    m7bblo_04b_odBoxOk 8
      ⟨167, 168, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_27 :
    m7bblo_04b_odBoxOk 8
      ⟨168, 169, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_28 :
    m7bblo_04b_odBoxOk 8
      ⟨169, 170, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_29 :
    m7bblo_04b_odBoxOk 8
      ⟨170, 171, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_30 :
    m7bblo_04b_odBoxOk 8
      ⟨171, 172, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_31 :
    m7bblo_04b_odBoxOk 8
      ⟨172, 173, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_32 :
    m7bblo_04b_odBoxOk 8
      ⟨173, 174, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_33 :
    m7bblo_04b_odBoxOk 8
      ⟨174, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_34 :
    m7bblo_04b_odBoxOk 8
      ⟨175, 176, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_35 :
    m7bblo_04b_odBoxOk 8
      ⟨176, 177, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_36 :
    m7bblo_04b_odBoxOk 8
      ⟨177, 178, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_37 :
    m7bblo_04b_odBoxOk 8
      ⟨178, 179, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_38 :
    m7bblo_04b_odBoxOk 8
      ⟨179, 181, 16, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_39 :
    m7bblo_04b_odBoxOk 8
      ⟨181, 183, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_40 :
    m7bblo_04b_odBoxOk 8
      ⟨183, 185, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_41 :
    m7bblo_04b_odBoxOk 8
      ⟨185, 187, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_42 :
    m7bblo_04b_odBoxOk 8
      ⟨187, 189, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_43 :
    m7bblo_04b_odBoxOk 8
      ⟨189, 191, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_44 :
    m7bblo_04b_odBoxOk 8
      ⟨191, 193, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_45 :
    m7bblo_04b_odBoxOk 8
      ⟨193, 195, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_46 :
    m7bblo_04b_odBoxOk 8
      ⟨195, 197, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_47 :
    m7bblo_04b_odBoxOk 8
      ⟨197, 199, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_48 :
    m7bblo_04b_odBoxOk 8
      ⟨199, 201, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_49 :
    m7bblo_04b_odBoxOk 8
      ⟨201, 203, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_50 :
    m7bblo_04b_odBoxOk 8
      ⟨203, 205, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_51 :
    m7bblo_04b_odBoxOk 8
      ⟨205, 207, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_52 :
    m7bblo_04b_odBoxOk 8
      ⟨207, 209, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_53 :
    m7bblo_04b_odBoxOk 8
      ⟨209, 211, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_54 :
    m7bblo_04b_odBoxOk 8
      ⟨211, 213, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_55 :
    m7bblo_04b_odBoxOk 8
      ⟨213, 215, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_56 :
    m7bblo_04b_odBoxOk 8
      ⟨215, 217, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_57 :
    m7bblo_04b_odBoxOk 8
      ⟨217, 219, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_58 :
    m7bblo_04b_odBoxOk 8
      ⟨219, 221, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_59 :
    m7bblo_04b_odBoxOk 8
      ⟨221, 223, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_60 :
    m7bblo_04b_odBoxOk 8
      ⟨223, 225, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_61 :
    m7bblo_04b_odBoxOk 8
      ⟨225, 227, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_62 :
    m7bblo_04b_odBoxOk 8
      ⟨227, 229, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_63 :
    m7bblo_04b_odBoxOk 8
      ⟨229, 233, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_64 :
    m7bblo_04b_odBoxOk 8
      ⟨233, 237, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_65 :
    m7bblo_04b_odBoxOk 8
      ⟨237, 241, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_66 :
    m7bblo_04b_odBoxOk 8
      ⟨241, 245, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_67 :
    m7bblo_04b_odBoxOk 8
      ⟨245, 249, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_68 :
    m7bblo_04b_odBoxOk 8
      ⟨249, 253, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_69 :
    m7bblo_04b_odBoxOk 8
      ⟨253, 257, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_70 :
    m7bblo_04b_odBoxOk 8
      ⟨257, 261, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_71 :
    m7bblo_04b_odBoxOk 8
      ⟨261, 265, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_72 :
    m7bblo_04b_odBoxOk 8
      ⟨265, 269, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_73 :
    m7bblo_04b_odBoxOk 8
      ⟨269, 273, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_74 :
    m7bblo_04b_odBoxOk 8
      ⟨273, 277, 16, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_75 :
    m7bblo_04b_odBoxOk 8
      ⟨277, 285, 16, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_76 :
    m7bblo_04b_odBoxOk 8
      ⟨285, 293, 16, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_77 :
    m7bblo_04b_odBoxOk 8
      ⟨293, 301, 16, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_78 :
    m7bblo_04b_odBoxOk 8
      ⟨301, 309, 16, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_79 :
    m7bblo_04b_odBoxOk 8
      ⟨309, 317, 16, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_80 :
    m7bblo_04b_odBoxOk 8
      ⟨317, 325, 16, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_81 :
    m7bblo_04b_odBoxOk 8
      ⟨325, 333, 16, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_82 :
    m7bblo_04b_odBoxOk 8
      ⟨333, 341, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_83 :
    m7bblo_04b_odBoxOk 8
      ⟨341, 349, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_84 :
    m7bblo_04b_odBoxOk 8
      ⟨349, 357, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_85 :
    m7bblo_04b_odBoxOk 8
      ⟨357, 365, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_86 :
    m7bblo_04b_odBoxOk 8
      ⟨365, 381, 16, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_87 :
    m7bblo_04b_odBoxOk 8
      ⟨381, 397, 16, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_88 :
    m7bblo_04b_odBoxOk 8
      ⟨397, 413, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_89 :
    m7bblo_04b_odBoxOk 8
      ⟨413, 429, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_90 :
    m7bblo_04b_odBoxOk 8
      ⟨429, 445, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_91 :
    m7bblo_04b_odBoxOk 8
      ⟨445, 461, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_92 :
    m7bblo_04b_odBoxOk 8
      ⟨461, 477, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_93 :
    m7bblo_04b_odBoxOk 8
      ⟨477, 493, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_94 :
    m7bblo_04b_odBoxOk 8
      ⟨493, 509, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_95 :
    m7bblo_04b_odBoxOk 8
      ⟨509, 525, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_96 :
    m7bblo_04b_odBoxOk 8
      ⟨525, 541, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_97 :
    m7bblo_04b_odBoxOk 8
      ⟨541, 573, 16, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_98 :
    m7bblo_04b_odBoxOk 8
      ⟨573, 605, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_99 :
    m7bblo_04b_odBoxOk 8
      ⟨605, 637, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_100 :
    m7bblo_04b_odBoxOk 8
      ⟨637, 669, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_101 :
    m7bblo_04b_odBoxOk 8
      ⟨669, 701, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_102 :
    m7bblo_04b_odBoxOk 8
      ⟨701, 733, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_103 :
    m7bblo_04b_odBoxOk 8
      ⟨733, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_04b_pPos m7bblo_04b_pNeg m7bblo_04b_pPosCol m7bblo_04b_pNegCol
      4096 4108 10815 10830 8000 8
      48 1
      223 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_04b_pPos m7bblo_04b_pNeg m7bblo_04b_pPosCol m7bblo_04b_pNegCol
      4096 4108 10815 10830 8000 8
      48 1
      9 1 (m7bblo_04b_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_59 <|
  hr
private theorem m7bblo_04b_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_04b_pPos m7bblo_04b_pNeg m7bblo_04b_pPosCol m7bblo_04b_pNegCol
      4096 4108 10815 10830 8000 8
      48 1
      223 16 m7bblo_04b_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_04b_od8_103 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bblo_04b_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_04b_pPos m7bblo_04b_pNeg m7bblo_04b_pPosCol m7bblo_04b_pNegCol
      4096 4108 10815 10830 8000 8
      48 1
      9 1 m7bblo_04b_od8_boxes = true :=
  m7bblo_04b_od8_ok_s0 <|
  m7bblo_04b_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
