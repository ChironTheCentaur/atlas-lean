/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababbCore

/-!
# Mixed Odd Chunk 7 for `[0.51805,0.5184]x[1.320625,1.32125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b4_00ababb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_00ababb_od7_0 :
    b4_00ababb_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_1 :
    b4_00ababb_odBoxOk 7
      ⟨129, 130, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_2 :
    b4_00ababb_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_3 :
    b4_00ababb_odBoxOk 7
      ⟨131, 132, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_4 :
    b4_00ababb_odBoxOk 7
      ⟨264, 265, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_5 :
    b4_00ababb_odBoxOk 7
      ⟨265, 266, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_6 :
    b4_00ababb_odBoxOk 7
      ⟨266, 267, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_7 :
    b4_00ababb_odBoxOk 7
      ⟨267, 268, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_8 :
    b4_00ababb_odBoxOk 7
      ⟨268, 269, 32, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_9 :
    b4_00ababb_odBoxOk 7
      ⟨269, 270, 32, 40, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_10 :
    b4_00ababb_odBoxOk 7
      ⟨540, 541, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_11 :
    b4_00ababb_odBoxOk 7
      ⟨541, 542, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_12 :
    b4_00ababb_odBoxOk 7
      ⟨542, 543, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_13 :
    b4_00ababb_odBoxOk 7
      ⟨543, 544, 64, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_14 :
    b4_00ababb_odBoxOk 7
      ⟨544, 545, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_15 :
    b4_00ababb_odBoxOk 7
      ⟨545, 546, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_16 :
    b4_00ababb_odBoxOk 7
      ⟨546, 547, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_17 :
    b4_00ababb_odBoxOk 7
      ⟨547, 548, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_18 :
    b4_00ababb_odBoxOk 7
      ⟨548, 549, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_19 :
    b4_00ababb_odBoxOk 7
      ⟨549, 550, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_20 :
    b4_00ababb_odBoxOk 7
      ⟨550, 551, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_21 :
    b4_00ababb_odBoxOk 7
      ⟨551, 553, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_22 :
    b4_00ababb_odBoxOk 7
      ⟨553, 555, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_23 :
    b4_00ababb_odBoxOk 7
      ⟨555, 557, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_24 :
    b4_00ababb_odBoxOk 7
      ⟨557, 559, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_25 :
    b4_00ababb_odBoxOk 7
      ⟨559, 561, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_26 :
    b4_00ababb_odBoxOk 7
      ⟨561, 563, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_27 :
    b4_00ababb_odBoxOk 7
      ⟨563, 565, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_28 :
    b4_00ababb_odBoxOk 7
      ⟨565, 569, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_29 :
    b4_00ababb_odBoxOk 7
      ⟨569, 573, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_30 :
    b4_00ababb_odBoxOk 7
      ⟨573, 577, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_31 :
    b4_00ababb_odBoxOk 7
      ⟨577, 581, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_32 :
    b4_00ababb_odBoxOk 7
      ⟨581, 585, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_33 :
    b4_00ababb_odBoxOk 7
      ⟨585, 589, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_34 :
    b4_00ababb_odBoxOk 7
      ⟨589, 593, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_35 :
    b4_00ababb_odBoxOk 7
      ⟨593, 597, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_36 :
    b4_00ababb_odBoxOk 7
      ⟨597, 601, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_37 :
    b4_00ababb_odBoxOk 7
      ⟨601, 605, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_38 :
    b4_00ababb_odBoxOk 7
      ⟨605, 609, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_39 :
    b4_00ababb_odBoxOk 7
      ⟨609, 617, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_40 :
    b4_00ababb_odBoxOk 7
      ⟨617, 625, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_41 :
    b4_00ababb_odBoxOk 7
      ⟨625, 633, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_42 :
    b4_00ababb_odBoxOk 7
      ⟨633, 641, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_43 :
    b4_00ababb_odBoxOk 7
      ⟨641, 649, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_44 :
    b4_00ababb_odBoxOk 7
      ⟨649, 657, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_45 :
    b4_00ababb_odBoxOk 7
      ⟨657, 665, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_46 :
    b4_00ababb_odBoxOk 7
      ⟨665, 673, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_47 :
    b4_00ababb_odBoxOk 7
      ⟨673, 681, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_48 :
    b4_00ababb_odBoxOk 7
      ⟨681, 689, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_49 :
    b4_00ababb_odBoxOk 7
      ⟨689, 697, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_50 :
    b4_00ababb_odBoxOk 7
      ⟨697, 705, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_51 :
    b4_00ababb_odBoxOk 7
      ⟨705, 713, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_52 :
    b4_00ababb_odBoxOk 7
      ⟨713, 721, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_53 :
    b4_00ababb_odBoxOk 7
      ⟨721, 737, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_54 :
    b4_00ababb_odBoxOk 7
      ⟨737, 753, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_55 :
    b4_00ababb_odBoxOk 7
      ⟨753, 769, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_56 :
    b4_00ababb_odBoxOk 7
      ⟨769, 785, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_57 :
    b4_00ababb_odBoxOk 7
      ⟨785, 801, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_58 :
    b4_00ababb_odBoxOk 7
      ⟨801, 817, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_59 :
    b4_00ababb_odBoxOk 7
      ⟨817, 833, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_60 :
    b4_00ababb_odBoxOk 7
      ⟨833, 849, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_61 :
    b4_00ababb_odBoxOk 7
      ⟨849, 865, 64, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_62 :
    b4_00ababb_odBoxOk 7
      ⟨865, 881, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_63 :
    b4_00ababb_odBoxOk 7
      ⟨881, 897, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_64 :
    b4_00ababb_odBoxOk 7
      ⟨897, 913, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_65 :
    b4_00ababb_odBoxOk 7
      ⟨913, 945, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_66 :
    b4_00ababb_odBoxOk 7
      ⟨945, 977, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_67 :
    b4_00ababb_odBoxOk 7
      ⟨977, 1009, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_68 :
    b4_00ababb_odBoxOk 7
      ⟨1009, 1041, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_69 :
    b4_00ababb_odBoxOk 7
      ⟨1041, 1073, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_70 :
    b4_00ababb_odBoxOk 7
      ⟨1073, 1105, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_71 :
    b4_00ababb_odBoxOk 7
      ⟨1105, 1137, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_72 :
    b4_00ababb_odBoxOk 7
      ⟨1137, 1169, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_73 :
    b4_00ababb_odBoxOk 7
      ⟨1169, 1201, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_74 :
    b4_00ababb_odBoxOk 7
      ⟨1201, 1233, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_75 :
    b4_00ababb_odBoxOk 7
      ⟨1233, 1297, 64, 29, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_76 :
    b4_00ababb_odBoxOk 7
      ⟨1297, 1361, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_77 :
    b4_00ababb_odBoxOk 7
      ⟨1361, 1425, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_78 :
    b4_00ababb_odBoxOk 7
      ⟨1425, 1489, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_79 :
    b4_00ababb_odBoxOk 7
      ⟨1489, 1553, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_80 :
    b4_00ababb_odBoxOk 7
      ⟨1553, 1617, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_81 :
    b4_00ababb_odBoxOk 7
      ⟨1617, 1681, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_82 :
    b4_00ababb_odBoxOk 7
      ⟨1681, 1745, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_83 :
    b4_00ababb_odBoxOk 7
      ⟨1745, 1809, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_84 :
    b4_00ababb_odBoxOk 7
      ⟨1809, 1937, 64, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_85 :
    b4_00ababb_odBoxOk 7
      ⟨1937, 2065, 64, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_86 :
    b4_00ababb_odBoxOk 7
      ⟨2065, 2193, 64, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_87 :
    b4_00ababb_odBoxOk 7
      ⟨2193, 2321, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_88 :
    b4_00ababb_odBoxOk 7
      ⟨2321, 2449, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_89 :
    b4_00ababb_odBoxOk 7
      ⟨2449, 2577, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_90 :
    b4_00ababb_odBoxOk 7
      ⟨2577, 2705, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_91 :
    b4_00ababb_odBoxOk 7
      ⟨2705, 2833, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_92 :
    b4_00ababb_odBoxOk 7
      ⟨2833, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 7
      48 1
      833 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 7
      48 1
      8 1 (b4_00ababb_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_59 <|
  hr
private theorem b4_00ababb_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 7
      48 1
      833 64 b4_00ababb_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od7_92 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_00ababb_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 7
      48 1
      8 1 b4_00ababb_od7_boxes = true :=
  b4_00ababb_od7_ok_s0 <|
  b4_00ababb_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
