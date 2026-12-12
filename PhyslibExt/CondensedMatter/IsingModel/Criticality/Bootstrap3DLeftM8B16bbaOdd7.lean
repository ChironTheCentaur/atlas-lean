/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16bbaCore

/-!
# Mixed Odd Chunk 7 for `[0.516,0.5165]x[1.28375,1.285]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m8b_16bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_16bba_od7_0 :
    m8b_16bba_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_1 :
    m8b_16bba_odBoxOk 7
      ⟨129, 130, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_2 :
    m8b_16bba_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_3 :
    m8b_16bba_odBoxOk 7
      ⟨131, 132, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_4 :
    m8b_16bba_odBoxOk 7
      ⟨264, 265, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_5 :
    m8b_16bba_odBoxOk 7
      ⟨265, 266, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_6 :
    m8b_16bba_odBoxOk 7
      ⟨266, 267, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_7 :
    m8b_16bba_odBoxOk 7
      ⟨267, 268, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_8 :
    m8b_16bba_odBoxOk 7
      ⟨268, 269, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_9 :
    m8b_16bba_odBoxOk 7
      ⟨269, 270, 32, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_10 :
    m8b_16bba_odBoxOk 7
      ⟨270, 271, 32, 40, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_11 :
    m8b_16bba_odBoxOk 7
      ⟨542, 543, 64, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_12 :
    m8b_16bba_odBoxOk 7
      ⟨543, 544, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_13 :
    m8b_16bba_odBoxOk 7
      ⟨544, 545, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_14 :
    m8b_16bba_odBoxOk 7
      ⟨545, 546, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_15 :
    m8b_16bba_odBoxOk 7
      ⟨546, 547, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_16 :
    m8b_16bba_odBoxOk 7
      ⟨547, 548, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_17 :
    m8b_16bba_odBoxOk 7
      ⟨548, 549, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_18 :
    m8b_16bba_odBoxOk 7
      ⟨549, 550, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_19 :
    m8b_16bba_odBoxOk 7
      ⟨275, 276, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_20 :
    m8b_16bba_odBoxOk 7
      ⟨276, 277, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_21 :
    m8b_16bba_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_22 :
    m8b_16bba_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_23 :
    m8b_16bba_odBoxOk 7
      ⟨279, 280, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_24 :
    m8b_16bba_odBoxOk 7
      ⟨280, 281, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_25 :
    m8b_16bba_odBoxOk 7
      ⟨281, 282, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_26 :
    m8b_16bba_odBoxOk 7
      ⟨141, 142, 16, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_27 :
    m8b_16bba_odBoxOk 7
      ⟨142, 143, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_28 :
    m8b_16bba_odBoxOk 7
      ⟨143, 144, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_29 :
    m8b_16bba_odBoxOk 7
      ⟨144, 145, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_30 :
    m8b_16bba_odBoxOk 7
      ⟨145, 146, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_31 :
    m8b_16bba_odBoxOk 7
      ⟨146, 147, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_32 :
    m8b_16bba_odBoxOk 7
      ⟨147, 148, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_33 :
    m8b_16bba_odBoxOk 7
      ⟨148, 149, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_34 :
    m8b_16bba_odBoxOk 7
      ⟨149, 150, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_35 :
    m8b_16bba_odBoxOk 7
      ⟨150, 151, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_36 :
    m8b_16bba_odBoxOk 7
      ⟨151, 153, 16, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_37 :
    m8b_16bba_odBoxOk 7
      ⟨153, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_38 :
    m8b_16bba_odBoxOk 7
      ⟨155, 157, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_39 :
    m8b_16bba_odBoxOk 7
      ⟨157, 159, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_40 :
    m8b_16bba_odBoxOk 7
      ⟨159, 161, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_41 :
    m8b_16bba_odBoxOk 7
      ⟨161, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_42 :
    m8b_16bba_odBoxOk 7
      ⟨163, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_43 :
    m8b_16bba_odBoxOk 7
      ⟨165, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_44 :
    m8b_16bba_odBoxOk 7
      ⟨167, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_45 :
    m8b_16bba_odBoxOk 7
      ⟨169, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_46 :
    m8b_16bba_odBoxOk 7
      ⟨171, 173, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_47 :
    m8b_16bba_odBoxOk 7
      ⟨173, 175, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_48 :
    m8b_16bba_odBoxOk 7
      ⟨175, 177, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_49 :
    m8b_16bba_odBoxOk 7
      ⟨177, 179, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_50 :
    m8b_16bba_odBoxOk 7
      ⟨179, 181, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_51 :
    m8b_16bba_odBoxOk 7
      ⟨181, 185, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_52 :
    m8b_16bba_odBoxOk 7
      ⟨185, 189, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_53 :
    m8b_16bba_odBoxOk 7
      ⟨189, 193, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_54 :
    m8b_16bba_odBoxOk 7
      ⟨193, 197, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_55 :
    m8b_16bba_odBoxOk 7
      ⟨197, 201, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_56 :
    m8b_16bba_odBoxOk 7
      ⟨201, 205, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_57 :
    m8b_16bba_odBoxOk 7
      ⟨205, 209, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_58 :
    m8b_16bba_odBoxOk 7
      ⟨209, 213, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_59 :
    m8b_16bba_odBoxOk 7
      ⟨213, 217, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_60 :
    m8b_16bba_odBoxOk 7
      ⟨217, 221, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_61 :
    m8b_16bba_odBoxOk 7
      ⟨221, 225, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_62 :
    m8b_16bba_odBoxOk 7
      ⟨225, 229, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_63 :
    m8b_16bba_odBoxOk 7
      ⟨229, 233, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_64 :
    m8b_16bba_odBoxOk 7
      ⟨233, 241, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_65 :
    m8b_16bba_odBoxOk 7
      ⟨241, 249, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_66 :
    m8b_16bba_odBoxOk 7
      ⟨249, 257, 16, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_67 :
    m8b_16bba_odBoxOk 7
      ⟨257, 265, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_68 :
    m8b_16bba_odBoxOk 7
      ⟨265, 273, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_69 :
    m8b_16bba_odBoxOk 7
      ⟨273, 281, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_70 :
    m8b_16bba_odBoxOk 7
      ⟨281, 289, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_71 :
    m8b_16bba_odBoxOk 7
      ⟨289, 297, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_72 :
    m8b_16bba_odBoxOk 7
      ⟨297, 305, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_73 :
    m8b_16bba_odBoxOk 7
      ⟨305, 313, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_74 :
    m8b_16bba_odBoxOk 7
      ⟨313, 329, 16, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_75 :
    m8b_16bba_odBoxOk 7
      ⟨329, 345, 16, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_76 :
    m8b_16bba_odBoxOk 7
      ⟨345, 361, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_77 :
    m8b_16bba_odBoxOk 7
      ⟨361, 377, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_78 :
    m8b_16bba_odBoxOk 7
      ⟨377, 393, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_79 :
    m8b_16bba_odBoxOk 7
      ⟨393, 409, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_80 :
    m8b_16bba_odBoxOk 7
      ⟨409, 425, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_81 :
    m8b_16bba_odBoxOk 7
      ⟨425, 441, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_82 :
    m8b_16bba_odBoxOk 7
      ⟨441, 457, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_83 :
    m8b_16bba_odBoxOk 7
      ⟨457, 473, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_84 :
    m8b_16bba_odBoxOk 7
      ⟨473, 505, 16, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_85 :
    m8b_16bba_odBoxOk 7
      ⟨505, 537, 16, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_86 :
    m8b_16bba_odBoxOk 7
      ⟨537, 569, 16, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_87 :
    m8b_16bba_odBoxOk 7
      ⟨569, 601, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_88 :
    m8b_16bba_odBoxOk 7
      ⟨601, 633, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_89 :
    m8b_16bba_odBoxOk 7
      ⟨633, 665, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_90 :
    m8b_16bba_odBoxOk 7
      ⟨665, 697, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_91 :
    m8b_16bba_odBoxOk 7
      ⟨697, 729, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_92 :
    m8b_16bba_odBoxOk 7
      ⟨729, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bba_pPos m8b_16bba_pNeg m8b_16bba_pPosCol m8b_16bba_pNegCol
      2064 2066 5135 5140 4000 7
      48 1
      217 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bba_pPos m8b_16bba_pNeg m8b_16bba_pPosCol m8b_16bba_pNegCol
      2064 2066 5135 5140 4000 7
      48 1
      8 1 (m8b_16bba_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_59 <|
  hr
private theorem m8b_16bba_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bba_pPos m8b_16bba_pNeg m8b_16bba_pPosCol m8b_16bba_pNegCol
      2064 2066 5135 5140 4000 7
      48 1
      217 16 m8b_16bba_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od7_92 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_16bba_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bba_pPos m8b_16bba_pNeg m8b_16bba_pPosCol m8b_16bba_pNegCol
      2064 2066 5135 5140 4000 7
      48 1
      8 1 m8b_16bba_od7_boxes = true :=
  m8b_16bba_od7_ok_s0 <|
  m8b_16bba_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
