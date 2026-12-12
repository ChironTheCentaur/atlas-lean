/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1304aCore

/-!
# Mixed Odd Chunk 6 for `[0.516,0.5165]x[1.408,1.4085]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9t13_04a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t13_04a_od6_0 :
    m9t13_04a_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_1 :
    m9t13_04a_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_2 :
    m9t13_04a_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_3 :
    m9t13_04a_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_4 :
    m9t13_04a_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_5 :
    m9t13_04a_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_6 :
    m9t13_04a_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_7 :
    m9t13_04a_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_8 :
    m9t13_04a_odBoxOk 6
      ⟨120, 121, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_9 :
    m9t13_04a_odBoxOk 6
      ⟨121, 122, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_10 :
    m9t13_04a_odBoxOk 6
      ⟨122, 123, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_11 :
    m9t13_04a_odBoxOk 6
      ⟨123, 124, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_12 :
    m9t13_04a_odBoxOk 6
      ⟨124, 125, 16, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_13 :
    m9t13_04a_odBoxOk 6
      ⟨250, 251, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_14 :
    m9t13_04a_odBoxOk 6
      ⟨251, 252, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_15 :
    m9t13_04a_odBoxOk 6
      ⟨252, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_16 :
    m9t13_04a_odBoxOk 6
      ⟨253, 254, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_17 :
    m9t13_04a_odBoxOk 6
      ⟨254, 255, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_18 :
    m9t13_04a_odBoxOk 6
      ⟨255, 256, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_19 :
    m9t13_04a_odBoxOk 6
      ⟨256, 257, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_20 :
    m9t13_04a_odBoxOk 6
      ⟨257, 258, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_21 :
    m9t13_04a_odBoxOk 6
      ⟨258, 259, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_22 :
    m9t13_04a_odBoxOk 6
      ⟨259, 260, 32, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_23 :
    m9t13_04a_odBoxOk 6
      ⟨520, 521, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_24 :
    m9t13_04a_odBoxOk 6
      ⟨521, 522, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_25 :
    m9t13_04a_odBoxOk 6
      ⟨522, 523, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_26 :
    m9t13_04a_odBoxOk 6
      ⟨523, 524, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_27 :
    m9t13_04a_odBoxOk 6
      ⟨524, 525, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_28 :
    m9t13_04a_odBoxOk 6
      ⟨525, 526, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_29 :
    m9t13_04a_odBoxOk 6
      ⟨526, 527, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_30 :
    m9t13_04a_odBoxOk 6
      ⟨527, 528, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_31 :
    m9t13_04a_odBoxOk 6
      ⟨528, 529, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_32 :
    m9t13_04a_odBoxOk 6
      ⟨529, 530, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_33 :
    m9t13_04a_odBoxOk 6
      ⟨530, 531, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_34 :
    m9t13_04a_odBoxOk 6
      ⟨531, 533, 64, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_35 :
    m9t13_04a_odBoxOk 6
      ⟨533, 535, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_36 :
    m9t13_04a_odBoxOk 6
      ⟨535, 537, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_37 :
    m9t13_04a_odBoxOk 6
      ⟨537, 539, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_38 :
    m9t13_04a_odBoxOk 6
      ⟨539, 541, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_39 :
    m9t13_04a_odBoxOk 6
      ⟨541, 543, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_40 :
    m9t13_04a_odBoxOk 6
      ⟨543, 545, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_41 :
    m9t13_04a_odBoxOk 6
      ⟨545, 549, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_42 :
    m9t13_04a_odBoxOk 6
      ⟨549, 553, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_43 :
    m9t13_04a_odBoxOk 6
      ⟨553, 557, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_44 :
    m9t13_04a_odBoxOk 6
      ⟨557, 561, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_45 :
    m9t13_04a_odBoxOk 6
      ⟨561, 565, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_46 :
    m9t13_04a_odBoxOk 6
      ⟨565, 569, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_47 :
    m9t13_04a_odBoxOk 6
      ⟨569, 573, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_48 :
    m9t13_04a_odBoxOk 6
      ⟨573, 577, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_49 :
    m9t13_04a_odBoxOk 6
      ⟨577, 585, 64, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_50 :
    m9t13_04a_odBoxOk 6
      ⟨585, 593, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_51 :
    m9t13_04a_odBoxOk 6
      ⟨593, 601, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_52 :
    m9t13_04a_odBoxOk 6
      ⟨601, 609, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_53 :
    m9t13_04a_odBoxOk 6
      ⟨609, 617, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_54 :
    m9t13_04a_odBoxOk 6
      ⟨617, 625, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_55 :
    m9t13_04a_odBoxOk 6
      ⟨625, 633, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_56 :
    m9t13_04a_odBoxOk 6
      ⟨633, 641, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_57 :
    m9t13_04a_odBoxOk 6
      ⟨641, 649, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_58 :
    m9t13_04a_odBoxOk 6
      ⟨649, 657, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_59 :
    m9t13_04a_odBoxOk 6
      ⟨657, 673, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_60 :
    m9t13_04a_odBoxOk 6
      ⟨673, 689, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_61 :
    m9t13_04a_odBoxOk 6
      ⟨689, 705, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_62 :
    m9t13_04a_odBoxOk 6
      ⟨705, 721, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_63 :
    m9t13_04a_odBoxOk 6
      ⟨721, 737, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_64 :
    m9t13_04a_odBoxOk 6
      ⟨737, 753, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_65 :
    m9t13_04a_odBoxOk 6
      ⟨753, 769, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_66 :
    m9t13_04a_odBoxOk 6
      ⟨769, 785, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_67 :
    m9t13_04a_odBoxOk 6
      ⟨785, 801, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_68 :
    m9t13_04a_odBoxOk 6
      ⟨801, 817, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_69 :
    m9t13_04a_odBoxOk 6
      ⟨817, 849, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_70 :
    m9t13_04a_odBoxOk 6
      ⟨849, 881, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_71 :
    m9t13_04a_odBoxOk 6
      ⟨881, 913, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_72 :
    m9t13_04a_odBoxOk 6
      ⟨913, 945, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_73 :
    m9t13_04a_odBoxOk 6
      ⟨945, 977, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_74 :
    m9t13_04a_odBoxOk 6
      ⟨977, 1009, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_75 :
    m9t13_04a_odBoxOk 6
      ⟨1009, 1041, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_76 :
    m9t13_04a_odBoxOk 6
      ⟨1041, 1073, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_77 :
    m9t13_04a_odBoxOk 6
      ⟨1073, 1105, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_78 :
    m9t13_04a_odBoxOk 6
      ⟨1105, 1169, 64, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_79 :
    m9t13_04a_odBoxOk 6
      ⟨1169, 1233, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_80 :
    m9t13_04a_odBoxOk 6
      ⟨1233, 1297, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_81 :
    m9t13_04a_odBoxOk 6
      ⟨1297, 1361, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_82 :
    m9t13_04a_odBoxOk 6
      ⟨1361, 1425, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_83 :
    m9t13_04a_odBoxOk 6
      ⟨1425, 1489, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_84 :
    m9t13_04a_odBoxOk 6
      ⟨1489, 1553, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_85 :
    m9t13_04a_odBoxOk 6
      ⟨1553, 1617, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_86 :
    m9t13_04a_odBoxOk 6
      ⟨1617, 1681, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_87 :
    m9t13_04a_odBoxOk 6
      ⟨1681, 1809, 64, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_88 :
    m9t13_04a_odBoxOk 6
      ⟨1809, 1937, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_89 :
    m9t13_04a_odBoxOk 6
      ⟨1937, 2065, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_90 :
    m9t13_04a_odBoxOk 6
      ⟨2065, 2193, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_91 :
    m9t13_04a_odBoxOk 6
      ⟨2193, 2321, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_92 :
    m9t13_04a_odBoxOk 6
      ⟨2321, 2449, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_93 :
    m9t13_04a_odBoxOk 6
      ⟨2449, 2577, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_94 :
    m9t13_04a_odBoxOk 6
      ⟨2577, 2705, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_95 :
    m9t13_04a_odBoxOk 6
      ⟨2705, 2961, 64, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_96 :
    m9t13_04a_odBoxOk 6
      ⟨2961, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04a_pPos m9t13_04a_pNeg m9t13_04a_pPosCol m9t13_04a_pNegCol
      1032 1033 2816 2817 2000 6
      48 1
      673 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04a_pPos m9t13_04a_pNeg m9t13_04a_pPosCol m9t13_04a_pNegCol
      1032 1033 2816 2817 2000 6
      48 1
      7 1 (m9t13_04a_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_59 <|
  hr
private theorem m9t13_04a_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04a_pPos m9t13_04a_pNeg m9t13_04a_pPosCol m9t13_04a_pNegCol
      1032 1033 2816 2817 2000 6
      48 1
      673 64 m9t13_04a_od6_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od6_96 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t13_04a_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04a_pPos m9t13_04a_pNeg m9t13_04a_pPosCol m9t13_04a_pNegCol
      1032 1033 2816 2817 2000 6
      48 1
      7 1 m9t13_04a_od6_boxes = true :=
  m9t13_04a_od6_ok_s0 <|
  m9t13_04a_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
