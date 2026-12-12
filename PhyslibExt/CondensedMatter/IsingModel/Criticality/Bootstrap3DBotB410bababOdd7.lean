/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bababCore

/-!
# Mixed Odd Chunk 7 for `[0.517,0.51735]x[1.374375,1.375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b4_10babab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_10babab_od7_0 :
    b4_10babab_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_1 :
    b4_10babab_odBoxOk 7
      ⟨129, 130, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_2 :
    b4_10babab_odBoxOk 7
      ⟨130, 131, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_3 :
    b4_10babab_odBoxOk 7
      ⟨131, 132, 16, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_4 :
    b4_10babab_odBoxOk 7
      ⟨264, 265, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_5 :
    b4_10babab_odBoxOk 7
      ⟨265, 266, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_6 :
    b4_10babab_odBoxOk 7
      ⟨266, 267, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_7 :
    b4_10babab_odBoxOk 7
      ⟨267, 268, 32, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_8 :
    b4_10babab_odBoxOk 7
      ⟨268, 269, 32, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_9 :
    b4_10babab_odBoxOk 7
      ⟨269, 270, 32, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_10 :
    b4_10babab_odBoxOk 7
      ⟨270, 271, 32, 40, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_11 :
    b4_10babab_odBoxOk 7
      ⟨542, 543, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_12 :
    b4_10babab_odBoxOk 7
      ⟨543, 544, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_13 :
    b4_10babab_odBoxOk 7
      ⟨544, 545, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_14 :
    b4_10babab_odBoxOk 7
      ⟨545, 546, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_15 :
    b4_10babab_odBoxOk 7
      ⟨546, 547, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_16 :
    b4_10babab_odBoxOk 7
      ⟨547, 548, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_17 :
    b4_10babab_odBoxOk 7
      ⟨548, 549, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_18 :
    b4_10babab_odBoxOk 7
      ⟨549, 550, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_19 :
    b4_10babab_odBoxOk 7
      ⟨550, 551, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_20 :
    b4_10babab_odBoxOk 7
      ⟨551, 552, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_21 :
    b4_10babab_odBoxOk 7
      ⟨552, 553, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_22 :
    b4_10babab_odBoxOk 7
      ⟨553, 555, 64, 40, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_23 :
    b4_10babab_odBoxOk 7
      ⟨555, 557, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_24 :
    b4_10babab_odBoxOk 7
      ⟨557, 559, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_25 :
    b4_10babab_odBoxOk 7
      ⟨559, 561, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_26 :
    b4_10babab_odBoxOk 7
      ⟨561, 563, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_27 :
    b4_10babab_odBoxOk 7
      ⟨563, 565, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_28 :
    b4_10babab_odBoxOk 7
      ⟨565, 567, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_29 :
    b4_10babab_odBoxOk 7
      ⟨567, 569, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_30 :
    b4_10babab_odBoxOk 7
      ⟨569, 571, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_31 :
    b4_10babab_odBoxOk 7
      ⟨571, 573, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_32 :
    b4_10babab_odBoxOk 7
      ⟨573, 575, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_33 :
    b4_10babab_odBoxOk 7
      ⟨575, 577, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_34 :
    b4_10babab_odBoxOk 7
      ⟨577, 579, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_35 :
    b4_10babab_odBoxOk 7
      ⟨579, 581, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_36 :
    b4_10babab_odBoxOk 7
      ⟨581, 583, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_37 :
    b4_10babab_odBoxOk 7
      ⟨583, 585, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_38 :
    b4_10babab_odBoxOk 7
      ⟨585, 589, 64, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_39 :
    b4_10babab_odBoxOk 7
      ⟨589, 593, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_40 :
    b4_10babab_odBoxOk 7
      ⟨593, 597, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_41 :
    b4_10babab_odBoxOk 7
      ⟨597, 601, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_42 :
    b4_10babab_odBoxOk 7
      ⟨601, 605, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_43 :
    b4_10babab_odBoxOk 7
      ⟨605, 609, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_44 :
    b4_10babab_odBoxOk 7
      ⟨609, 613, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_45 :
    b4_10babab_odBoxOk 7
      ⟨613, 617, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_46 :
    b4_10babab_odBoxOk 7
      ⟨617, 621, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_47 :
    b4_10babab_odBoxOk 7
      ⟨621, 625, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_48 :
    b4_10babab_odBoxOk 7
      ⟨625, 629, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_49 :
    b4_10babab_odBoxOk 7
      ⟨629, 633, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_50 :
    b4_10babab_odBoxOk 7
      ⟨633, 637, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_51 :
    b4_10babab_odBoxOk 7
      ⟨637, 641, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_52 :
    b4_10babab_odBoxOk 7
      ⟨641, 645, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_53 :
    b4_10babab_odBoxOk 7
      ⟨645, 653, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_54 :
    b4_10babab_odBoxOk 7
      ⟨653, 661, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_55 :
    b4_10babab_odBoxOk 7
      ⟨661, 669, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_56 :
    b4_10babab_odBoxOk 7
      ⟨669, 677, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_57 :
    b4_10babab_odBoxOk 7
      ⟨677, 685, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_58 :
    b4_10babab_odBoxOk 7
      ⟨685, 693, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_59 :
    b4_10babab_odBoxOk 7
      ⟨693, 701, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_60 :
    b4_10babab_odBoxOk 7
      ⟨701, 709, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_61 :
    b4_10babab_odBoxOk 7
      ⟨709, 717, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_62 :
    b4_10babab_odBoxOk 7
      ⟨717, 725, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_63 :
    b4_10babab_odBoxOk 7
      ⟨725, 733, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_64 :
    b4_10babab_odBoxOk 7
      ⟨733, 741, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_65 :
    b4_10babab_odBoxOk 7
      ⟨741, 757, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_66 :
    b4_10babab_odBoxOk 7
      ⟨757, 773, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_67 :
    b4_10babab_odBoxOk 7
      ⟨773, 789, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_68 :
    b4_10babab_odBoxOk 7
      ⟨789, 805, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_69 :
    b4_10babab_odBoxOk 7
      ⟨805, 821, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_70 :
    b4_10babab_odBoxOk 7
      ⟨821, 837, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_71 :
    b4_10babab_odBoxOk 7
      ⟨837, 853, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_72 :
    b4_10babab_odBoxOk 7
      ⟨853, 869, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_73 :
    b4_10babab_odBoxOk 7
      ⟨869, 885, 64, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_74 :
    b4_10babab_odBoxOk 7
      ⟨885, 901, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_75 :
    b4_10babab_odBoxOk 7
      ⟨901, 917, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_76 :
    b4_10babab_odBoxOk 7
      ⟨917, 933, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_77 :
    b4_10babab_odBoxOk 7
      ⟨933, 965, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_78 :
    b4_10babab_odBoxOk 7
      ⟨965, 997, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_79 :
    b4_10babab_odBoxOk 7
      ⟨997, 1029, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_80 :
    b4_10babab_odBoxOk 7
      ⟨1029, 1061, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_81 :
    b4_10babab_odBoxOk 7
      ⟨1061, 1093, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_82 :
    b4_10babab_odBoxOk 7
      ⟨1093, 1125, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_83 :
    b4_10babab_odBoxOk 7
      ⟨1125, 1157, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_84 :
    b4_10babab_odBoxOk 7
      ⟨1157, 1189, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_85 :
    b4_10babab_odBoxOk 7
      ⟨1189, 1221, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_86 :
    b4_10babab_odBoxOk 7
      ⟨1221, 1253, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_87 :
    b4_10babab_odBoxOk 7
      ⟨1253, 1285, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_88 :
    b4_10babab_odBoxOk 7
      ⟨1285, 1349, 64, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_89 :
    b4_10babab_odBoxOk 7
      ⟨1349, 1413, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_90 :
    b4_10babab_odBoxOk 7
      ⟨1413, 1477, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_91 :
    b4_10babab_odBoxOk 7
      ⟨1477, 1541, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_92 :
    b4_10babab_odBoxOk 7
      ⟨1541, 1605, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_93 :
    b4_10babab_odBoxOk 7
      ⟨1605, 1669, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_94 :
    b4_10babab_odBoxOk 7
      ⟨1669, 1733, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_95 :
    b4_10babab_odBoxOk 7
      ⟨1733, 1797, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_96 :
    b4_10babab_odBoxOk 7
      ⟨1797, 1861, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_97 :
    b4_10babab_odBoxOk 7
      ⟨1861, 1925, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_98 :
    b4_10babab_odBoxOk 7
      ⟨1925, 2053, 64, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_99 :
    b4_10babab_odBoxOk 7
      ⟨2053, 2181, 64, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_100 :
    b4_10babab_odBoxOk 7
      ⟨2181, 2309, 64, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_101 :
    b4_10babab_odBoxOk 7
      ⟨2309, 2437, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_102 :
    b4_10babab_odBoxOk 7
      ⟨2437, 2565, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_103 :
    b4_10babab_odBoxOk 7
      ⟨2565, 2693, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_104 :
    b4_10babab_odBoxOk 7
      ⟨2693, 2821, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_105 :
    b4_10babab_odBoxOk 7
      ⟨5642, 5893, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_106 :
    b4_10babab_odBoxOk 7
      ⟨5893, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babab_pPos b4_10babab_pNeg b4_10babab_pPosCol b4_10babab_pNegCol
      20680 20694 54975 55000 40000 7
      48 1
      701 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babab_pPos b4_10babab_pNeg b4_10babab_pPosCol b4_10babab_pNegCol
      20680 20694 54975 55000 40000 7
      48 1
      8 1 (b4_10babab_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_59 <|
  hr
private theorem b4_10babab_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babab_pPos b4_10babab_pNeg b4_10babab_pPosCol b4_10babab_pNegCol
      20680 20694 54975 55000 40000 7
      48 1
      701 64 b4_10babab_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od7_106 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_10babab_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babab_pPos b4_10babab_pNeg b4_10babab_pPosCol b4_10babab_pNegCol
      20680 20694 54975 55000 40000 7
      48 1
      8 1 b4_10babab_od7_boxes = true :=
  b4_10babab_od7_ok_s0 <|
  b4_10babab_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
