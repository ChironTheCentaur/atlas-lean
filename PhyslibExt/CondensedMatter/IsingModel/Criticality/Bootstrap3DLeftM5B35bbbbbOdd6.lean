/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbbCore

/-!
# Mixed Odd Chunk 6 for `[0.511625,0.512]x[1.329375,1.33]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m5b_35bbbbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_35bbbbb_od6_0 :
    m5b_35bbbbb_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_1 :
    m5b_35bbbbb_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_2 :
    m5b_35bbbbb_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_3 :
    m5b_35bbbbb_odBoxOk 6
      ⟨115, 116, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_4 :
    m5b_35bbbbb_odBoxOk 6
      ⟨116, 117, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_5 :
    m5b_35bbbbb_odBoxOk 6
      ⟨234, 235, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_6 :
    m5b_35bbbbb_odBoxOk 6
      ⟨235, 236, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_7 :
    m5b_35bbbbb_odBoxOk 6
      ⟨236, 237, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_8 :
    m5b_35bbbbb_odBoxOk 6
      ⟨237, 238, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_9 :
    m5b_35bbbbb_odBoxOk 6
      ⟨238, 239, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_10 :
    m5b_35bbbbb_odBoxOk 6
      ⟨478, 479, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_11 :
    m5b_35bbbbb_odBoxOk 6
      ⟨479, 480, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_12 :
    m5b_35bbbbb_odBoxOk 6
      ⟨480, 481, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_13 :
    m5b_35bbbbb_odBoxOk 6
      ⟨481, 482, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_14 :
    m5b_35bbbbb_odBoxOk 6
      ⟨482, 483, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_15 :
    m5b_35bbbbb_odBoxOk 6
      ⟨483, 484, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_16 :
    m5b_35bbbbb_odBoxOk 6
      ⟨484, 485, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_17 :
    m5b_35bbbbb_odBoxOk 6
      ⟨485, 486, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_18 :
    m5b_35bbbbb_odBoxOk 6
      ⟨243, 244, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_19 :
    m5b_35bbbbb_odBoxOk 6
      ⟨244, 245, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_20 :
    m5b_35bbbbb_odBoxOk 6
      ⟨245, 246, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_21 :
    m5b_35bbbbb_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_22 :
    m5b_35bbbbb_odBoxOk 6
      ⟨247, 248, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_23 :
    m5b_35bbbbb_odBoxOk 6
      ⟨124, 125, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_24 :
    m5b_35bbbbb_odBoxOk 6
      ⟨125, 126, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_25 :
    m5b_35bbbbb_odBoxOk 6
      ⟨126, 127, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_26 :
    m5b_35bbbbb_odBoxOk 6
      ⟨127, 128, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_27 :
    m5b_35bbbbb_odBoxOk 6
      ⟨128, 129, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_28 :
    m5b_35bbbbb_odBoxOk 6
      ⟨129, 130, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_29 :
    m5b_35bbbbb_odBoxOk 6
      ⟨130, 131, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_30 :
    m5b_35bbbbb_odBoxOk 6
      ⟨131, 133, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_31 :
    m5b_35bbbbb_odBoxOk 6
      ⟨133, 135, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_32 :
    m5b_35bbbbb_odBoxOk 6
      ⟨135, 137, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_33 :
    m5b_35bbbbb_odBoxOk 6
      ⟨137, 139, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_34 :
    m5b_35bbbbb_odBoxOk 6
      ⟨139, 141, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_35 :
    m5b_35bbbbb_odBoxOk 6
      ⟨141, 143, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_36 :
    m5b_35bbbbb_odBoxOk 6
      ⟨143, 145, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_37 :
    m5b_35bbbbb_odBoxOk 6
      ⟨145, 147, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_38 :
    m5b_35bbbbb_odBoxOk 6
      ⟨147, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_39 :
    m5b_35bbbbb_odBoxOk 6
      ⟨149, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_40 :
    m5b_35bbbbb_odBoxOk 6
      ⟨151, 153, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_41 :
    m5b_35bbbbb_odBoxOk 6
      ⟨153, 155, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_42 :
    m5b_35bbbbb_odBoxOk 6
      ⟨155, 157, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_43 :
    m5b_35bbbbb_odBoxOk 6
      ⟨157, 159, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_44 :
    m5b_35bbbbb_odBoxOk 6
      ⟨159, 161, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_45 :
    m5b_35bbbbb_odBoxOk 6
      ⟨161, 165, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_46 :
    m5b_35bbbbb_odBoxOk 6
      ⟨165, 169, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_47 :
    m5b_35bbbbb_odBoxOk 6
      ⟨169, 173, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_48 :
    m5b_35bbbbb_odBoxOk 6
      ⟨173, 177, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_49 :
    m5b_35bbbbb_odBoxOk 6
      ⟨177, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_50 :
    m5b_35bbbbb_odBoxOk 6
      ⟨181, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_51 :
    m5b_35bbbbb_odBoxOk 6
      ⟨185, 189, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_52 :
    m5b_35bbbbb_odBoxOk 6
      ⟨189, 193, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_53 :
    m5b_35bbbbb_odBoxOk 6
      ⟨193, 197, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_54 :
    m5b_35bbbbb_odBoxOk 6
      ⟨197, 201, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_55 :
    m5b_35bbbbb_odBoxOk 6
      ⟨201, 205, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_56 :
    m5b_35bbbbb_odBoxOk 6
      ⟨205, 209, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_57 :
    m5b_35bbbbb_odBoxOk 6
      ⟨209, 213, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_58 :
    m5b_35bbbbb_odBoxOk 6
      ⟨213, 217, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_59 :
    m5b_35bbbbb_odBoxOk 6
      ⟨217, 221, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_60 :
    m5b_35bbbbb_odBoxOk 6
      ⟨221, 225, 16, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_61 :
    m5b_35bbbbb_odBoxOk 6
      ⟨225, 229, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_62 :
    m5b_35bbbbb_odBoxOk 6
      ⟨229, 233, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_63 :
    m5b_35bbbbb_odBoxOk 6
      ⟨233, 241, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_64 :
    m5b_35bbbbb_odBoxOk 6
      ⟨241, 249, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_65 :
    m5b_35bbbbb_odBoxOk 6
      ⟨249, 257, 16, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_66 :
    m5b_35bbbbb_odBoxOk 6
      ⟨257, 265, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_67 :
    m5b_35bbbbb_odBoxOk 6
      ⟨265, 273, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_68 :
    m5b_35bbbbb_odBoxOk 6
      ⟨273, 281, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_69 :
    m5b_35bbbbb_odBoxOk 6
      ⟨281, 289, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_70 :
    m5b_35bbbbb_odBoxOk 6
      ⟨289, 297, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_71 :
    m5b_35bbbbb_odBoxOk 6
      ⟨297, 305, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_72 :
    m5b_35bbbbb_odBoxOk 6
      ⟨305, 321, 16, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_73 :
    m5b_35bbbbb_odBoxOk 6
      ⟨321, 337, 16, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_74 :
    m5b_35bbbbb_odBoxOk 6
      ⟨337, 353, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_75 :
    m5b_35bbbbb_odBoxOk 6
      ⟨353, 369, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_76 :
    m5b_35bbbbb_odBoxOk 6
      ⟨369, 385, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_77 :
    m5b_35bbbbb_odBoxOk 6
      ⟨385, 401, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_78 :
    m5b_35bbbbb_odBoxOk 6
      ⟨401, 417, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_79 :
    m5b_35bbbbb_odBoxOk 6
      ⟨417, 433, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_80 :
    m5b_35bbbbb_odBoxOk 6
      ⟨433, 449, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_81 :
    m5b_35bbbbb_odBoxOk 6
      ⟨449, 481, 16, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_82 :
    m5b_35bbbbb_odBoxOk 6
      ⟨481, 513, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_83 :
    m5b_35bbbbb_odBoxOk 6
      ⟨513, 545, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_84 :
    m5b_35bbbbb_odBoxOk 6
      ⟨545, 577, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_85 :
    m5b_35bbbbb_odBoxOk 6
      ⟨577, 609, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_86 :
    m5b_35bbbbb_odBoxOk 6
      ⟨609, 641, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_87 :
    m5b_35bbbbb_odBoxOk 6
      ⟨641, 673, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_88 :
    m5b_35bbbbb_odBoxOk 6
      ⟨673, 705, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_89 :
    m5b_35bbbbb_odBoxOk 6
      ⟨1410, 1473, 32, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_90 :
    m5b_35bbbbb_odBoxOk 6
      ⟨1473, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbbb_pPos m5b_35bbbbb_pNeg m5b_35bbbbb_pPosCol m5b_35bbbbb_pNegCol
      4093 4096 10635 10640 8000 6
      48 1
      221 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbbb_pPos m5b_35bbbbb_pNeg m5b_35bbbbb_pPosCol m5b_35bbbbb_pNegCol
      4093 4096 10635 10640 8000 6
      48 1
      7 1 (m5b_35bbbbb_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_59 <|
  hr
private theorem m5b_35bbbbb_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbbb_pPos m5b_35bbbbb_pNeg m5b_35bbbbb_pPosCol m5b_35bbbbb_pNegCol
      4093 4096 10635 10640 8000 6
      48 1
      221 16 m5b_35bbbbb_od6_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_od6_90 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m5b_35bbbbb_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbbb_pPos m5b_35bbbbb_pNeg m5b_35bbbbb_pPosCol m5b_35bbbbb_pNegCol
      4093 4096 10635 10640 8000 6
      48 1
      7 1 m5b_35bbbbb_od6_boxes = true :=
  m5b_35bbbbb_od6_ok_s0 <|
  m5b_35bbbbb_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
