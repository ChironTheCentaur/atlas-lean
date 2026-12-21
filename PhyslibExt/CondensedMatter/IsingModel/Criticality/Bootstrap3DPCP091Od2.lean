/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP091Core

/-!
# Parent Odd Continuum Chunk 2 for `[517/1000,324/625]x[1281/1000,2571/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp091_od2_s0_0 :
    pcp091_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp091_od2_s0_1 :
    pcp091_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp091_od2_s0_2 :
    pcp091_odBoxOk 2
      ⟨50, 51, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp091_od2_s0_3 :
    pcp091_odBoxOk 2
      ⟨51, 52, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp091_od2_s0_4 :
    pcp091_odBoxOk 2
      ⟨104, 105, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp091_od2_s0_5 :
    pcp091_odBoxOk 2
      ⟨105, 106, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp091_od2_s0_6 :
    pcp091_odBoxOk 2
      ⟨106, 107, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp091_od2_s0_7 :
    pcp091_odBoxOk 2
      ⟨214, 215, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp091_od2_s0_8 :
    pcp091_odBoxOk 2
      ⟨215, 216, 64, 45, 17, 1, true⟩ = true := by
  decide +kernel
theorem pcp091_od2_s0_9 :
    pcp091_odBoxOk 2
      ⟨432, 433, 128, 45, 17, 4, true⟩ = true := by
  decide +kernel
def pcp091_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 10, 1, true⟩, ⟨49, 50, 16, 45, 11, 1, true⟩, ⟨50, 51, 16, 45, 12, 1, true⟩,
   ⟨51, 52, 16, 45, 13, 1, true⟩, ⟨104, 105, 32, 45, 12, 1, true⟩,
   ⟨105, 106, 32, 45, 12, 1, true⟩, ⟨106, 107, 32, 45, 14, 1, true⟩,
   ⟨214, 215, 64, 45, 13, 1, true⟩, ⟨215, 216, 64, 45, 17, 1, true⟩,
   ⟨432, 433, 128, 45, 17, 4, true⟩]
theorem pcp091_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp091_pPos pcp091_pNeg pcp091_pPosCol pcp091_pNegCol
      5170 5184 12810 12855 10000 2 48 1 433 128 48 16 pcp091_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp091_od2_s0 :
    OnRect 5170 5184 12810 12855 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp091_alpha 48 1 2
        48 16 433 128) :=
  pcp091_oddSeg 2 48 16 (by decide) 433 128 (by decide)
    pcp091_od2_s0_boxes rfl pcp091_od2_s0_ok

theorem pcp091_od2_s1_0 :
    pcp091_odBoxOk 2
      ⟨463, 464, 128, 45, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_1 :
    pcp091_odBoxOk 2
      ⟨464, 465, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_2 :
    pcp091_odBoxOk 2
      ⟨465, 467, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_3 :
    pcp091_odBoxOk 2
      ⟨467, 469, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_4 :
    pcp091_odBoxOk 2
      ⟨469, 471, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_5 :
    pcp091_odBoxOk 2
      ⟨471, 473, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_6 :
    pcp091_odBoxOk 2
      ⟨473, 475, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_7 :
    pcp091_odBoxOk 2
      ⟨475, 477, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_8 :
    pcp091_odBoxOk 2
      ⟨477, 481, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_9 :
    pcp091_odBoxOk 2
      ⟨481, 485, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_10 :
    pcp091_odBoxOk 2
      ⟨485, 489, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_11 :
    pcp091_odBoxOk 2
      ⟨489, 493, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_12 :
    pcp091_odBoxOk 2
      ⟨493, 497, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_13 :
    pcp091_odBoxOk 2
      ⟨497, 501, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_14 :
    pcp091_odBoxOk 2
      ⟨501, 505, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_15 :
    pcp091_odBoxOk 2
      ⟨505, 509, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_16 :
    pcp091_odBoxOk 2
      ⟨509, 513, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_17 :
    pcp091_odBoxOk 2
      ⟨513, 517, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_18 :
    pcp091_odBoxOk 2
      ⟨517, 521, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_19 :
    pcp091_odBoxOk 2
      ⟨521, 525, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_20 :
    pcp091_odBoxOk 2
      ⟨525, 529, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_21 :
    pcp091_odBoxOk 2
      ⟨529, 533, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_22 :
    pcp091_odBoxOk 2
      ⟨533, 537, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_23 :
    pcp091_odBoxOk 2
      ⟨537, 541, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_24 :
    pcp091_odBoxOk 2
      ⟨541, 545, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_25 :
    pcp091_odBoxOk 2
      ⟨545, 549, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_26 :
    pcp091_odBoxOk 2
      ⟨549, 553, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_27 :
    pcp091_odBoxOk 2
      ⟨553, 557, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_28 :
    pcp091_odBoxOk 2
      ⟨557, 561, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_29 :
    pcp091_odBoxOk 2
      ⟨561, 565, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_30 :
    pcp091_odBoxOk 2
      ⟨565, 569, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_31 :
    pcp091_odBoxOk 2
      ⟨569, 573, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_32 :
    pcp091_odBoxOk 2
      ⟨573, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_33 :
    pcp091_odBoxOk 2
      ⟨577, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_34 :
    pcp091_odBoxOk 2
      ⟨581, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_35 :
    pcp091_odBoxOk 2
      ⟨585, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_36 :
    pcp091_odBoxOk 2
      ⟨589, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_37 :
    pcp091_odBoxOk 2
      ⟨593, 597, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_38 :
    pcp091_odBoxOk 2
      ⟨597, 601, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_39 :
    pcp091_odBoxOk 2
      ⟨601, 605, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_40 :
    pcp091_odBoxOk 2
      ⟨605, 609, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_41 :
    pcp091_odBoxOk 2
      ⟨609, 613, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_42 :
    pcp091_odBoxOk 2
      ⟨613, 617, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_43 :
    pcp091_odBoxOk 2
      ⟨617, 621, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_44 :
    pcp091_odBoxOk 2
      ⟨621, 625, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_45 :
    pcp091_odBoxOk 2
      ⟨625, 629, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_46 :
    pcp091_odBoxOk 2
      ⟨629, 637, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_47 :
    pcp091_odBoxOk 2
      ⟨637, 645, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_48 :
    pcp091_odBoxOk 2
      ⟨645, 653, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_49 :
    pcp091_odBoxOk 2
      ⟨653, 661, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_50 :
    pcp091_odBoxOk 2
      ⟨661, 669, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_51 :
    pcp091_odBoxOk 2
      ⟨669, 677, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_52 :
    pcp091_odBoxOk 2
      ⟨677, 685, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_53 :
    pcp091_odBoxOk 2
      ⟨685, 693, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_54 :
    pcp091_odBoxOk 2
      ⟨693, 701, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_55 :
    pcp091_odBoxOk 2
      ⟨701, 717, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_56 :
    pcp091_odBoxOk 2
      ⟨717, 733, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_57 :
    pcp091_odBoxOk 2
      ⟨733, 749, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_58 :
    pcp091_odBoxOk 2
      ⟨749, 765, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_59 :
    pcp091_odBoxOk 2
      ⟨765, 781, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_60 :
    pcp091_odBoxOk 2
      ⟨781, 797, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_61 :
    pcp091_odBoxOk 2
      ⟨797, 813, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_62 :
    pcp091_odBoxOk 2
      ⟨813, 829, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_63 :
    pcp091_odBoxOk 2
      ⟨829, 845, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_64 :
    pcp091_odBoxOk 2
      ⟨845, 861, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_65 :
    pcp091_odBoxOk 2
      ⟨861, 893, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_66 :
    pcp091_odBoxOk 2
      ⟨893, 925, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_67 :
    pcp091_odBoxOk 2
      ⟨925, 957, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_68 :
    pcp091_odBoxOk 2
      ⟨957, 989, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_69 :
    pcp091_odBoxOk 2
      ⟨989, 1021, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_70 :
    pcp091_odBoxOk 2
      ⟨1021, 1053, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_71 :
    pcp091_odBoxOk 2
      ⟨1053, 1085, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_72 :
    pcp091_odBoxOk 2
      ⟨1085, 1117, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_73 :
    pcp091_odBoxOk 2
      ⟨1117, 1149, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_74 :
    pcp091_odBoxOk 2
      ⟨1149, 1181, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_75 :
    pcp091_odBoxOk 2
      ⟨1181, 1213, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_76 :
    pcp091_odBoxOk 2
      ⟨1213, 1245, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_77 :
    pcp091_odBoxOk 2
      ⟨1245, 1309, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_78 :
    pcp091_odBoxOk 2
      ⟨1309, 1373, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_79 :
    pcp091_odBoxOk 2
      ⟨1373, 1437, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_80 :
    pcp091_odBoxOk 2
      ⟨1437, 1501, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_81 :
    pcp091_odBoxOk 2
      ⟨1501, 1565, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_82 :
    pcp091_odBoxOk 2
      ⟨1565, 1629, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_83 :
    pcp091_odBoxOk 2
      ⟨1629, 1693, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_84 :
    pcp091_odBoxOk 2
      ⟨1693, 1757, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_85 :
    pcp091_odBoxOk 2
      ⟨1757, 1821, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_86 :
    pcp091_odBoxOk 2
      ⟨1821, 1885, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_87 :
    pcp091_odBoxOk 2
      ⟨1885, 1949, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_88 :
    pcp091_odBoxOk 2
      ⟨1949, 2077, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_89 :
    pcp091_odBoxOk 2
      ⟨2077, 2205, 128, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_90 :
    pcp091_odBoxOk 2
      ⟨2205, 2333, 128, 31, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_91 :
    pcp091_odBoxOk 2
      ⟨2333, 2461, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_92 :
    pcp091_odBoxOk 2
      ⟨2461, 2589, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_93 :
    pcp091_odBoxOk 2
      ⟨2589, 2717, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_94 :
    pcp091_odBoxOk 2
      ⟨2717, 2845, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_95 :
    pcp091_odBoxOk 2
      ⟨2845, 2973, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_96 :
    pcp091_odBoxOk 2
      ⟨2973, 3229, 128, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_97 :
    pcp091_odBoxOk 2
      ⟨3229, 3485, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_98 :
    pcp091_odBoxOk 2
      ⟨3485, 3741, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_99 :
    pcp091_odBoxOk 2
      ⟨3741, 3997, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_100 :
    pcp091_odBoxOk 2
      ⟨3997, 4253, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_101 :
    pcp091_odBoxOk 2
      ⟨4253, 4509, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_102 :
    pcp091_odBoxOk 2
      ⟨4509, 4765, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_103 :
    pcp091_odBoxOk 2
      ⟨4765, 5021, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_104 :
    pcp091_odBoxOk 2
      ⟨5021, 5533, 128, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_105 :
    pcp091_odBoxOk 2
      ⟨5533, 6045, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od2_s1_106 :
    pcp091_odBoxOk 2
      ⟨6045, 6144, 128, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp091_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨463, 464, 128, 45, 17, 1, false⟩, ⟨464, 465, 128, 45, 14, 1, false⟩,
   ⟨465, 467, 128, 45, 15, 1, false⟩, ⟨467, 469, 128, 45, 13, 1, false⟩,
   ⟨469, 471, 128, 45, 13, 1, false⟩, ⟨471, 473, 128, 45, 13, 1, false⟩,
   ⟨473, 475, 128, 45, 12, 1, false⟩, ⟨475, 477, 128, 45, 12, 1, false⟩,
   ⟨477, 481, 128, 45, 14, 1, false⟩, ⟨481, 485, 128, 45, 13, 1, false⟩,
   ⟨485, 489, 128, 45, 12, 1, false⟩, ⟨489, 493, 128, 45, 12, 1, false⟩,
   ⟨493, 497, 128, 45, 12, 1, false⟩, ⟨497, 501, 128, 45, 12, 1, false⟩,
   ⟨501, 505, 128, 45, 11, 1, false⟩, ⟨505, 509, 128, 45, 11, 1, false⟩,
   ⟨509, 513, 128, 45, 11, 1, false⟩, ⟨513, 517, 128, 44, 11, 1, false⟩,
   ⟨517, 521, 128, 44, 11, 1, false⟩, ⟨521, 525, 128, 44, 11, 1, false⟩,
   ⟨525, 529, 128, 44, 11, 1, false⟩, ⟨529, 533, 128, 44, 11, 1, false⟩,
   ⟨533, 537, 128, 44, 11, 1, false⟩, ⟨537, 541, 128, 44, 11, 1, false⟩,
   ⟨541, 545, 128, 44, 11, 1, false⟩, ⟨545, 549, 128, 44, 11, 1, false⟩,
   ⟨549, 553, 128, 44, 12, 1, false⟩, ⟨553, 557, 128, 44, 12, 1, false⟩,
   ⟨557, 561, 128, 44, 12, 1, false⟩, ⟨561, 565, 128, 44, 12, 1, false⟩,
   ⟨565, 569, 128, 44, 12, 1, false⟩, ⟨569, 573, 128, 44, 12, 1, false⟩,
   ⟨573, 577, 128, 44, 13, 1, false⟩, ⟨577, 581, 128, 44, 13, 1, false⟩,
   ⟨581, 585, 128, 44, 13, 1, false⟩, ⟨585, 589, 128, 44, 13, 1, false⟩,
   ⟨589, 593, 128, 44, 13, 1, false⟩, ⟨593, 597, 128, 44, 12, 1, false⟩,
   ⟨597, 601, 128, 44, 12, 1, false⟩, ⟨601, 605, 128, 44, 12, 1, false⟩,
   ⟨605, 609, 128, 44, 11, 1, false⟩, ⟨609, 613, 128, 44, 11, 1, false⟩,
   ⟨613, 617, 128, 44, 11, 1, false⟩, ⟨617, 621, 128, 44, 11, 1, false⟩,
   ⟨621, 625, 128, 44, 11, 1, false⟩, ⟨625, 629, 128, 44, 10, 1, false⟩,
   ⟨629, 637, 128, 44, 12, 1, false⟩, ⟨637, 645, 128, 44, 11, 1, false⟩,
   ⟨645, 653, 128, 43, 10, 1, false⟩, ⟨653, 661, 128, 43, 10, 1, false⟩,
   ⟨661, 669, 128, 43, 9, 1, false⟩, ⟨669, 677, 128, 43, 9, 1, false⟩,
   ⟨677, 685, 128, 43, 9, 1, false⟩, ⟨685, 693, 128, 43, 9, 1, false⟩,
   ⟨693, 701, 128, 43, 9, 1, false⟩, ⟨701, 717, 128, 43, 10, 1, false⟩,
   ⟨717, 733, 128, 43, 9, 1, false⟩, ⟨733, 749, 128, 43, 9, 1, false⟩,
   ⟨749, 765, 128, 43, 8, 1, false⟩, ⟨765, 781, 128, 43, 8, 1, false⟩]
def pcp091_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨781, 797, 128, 42, 8, 1, false⟩, ⟨797, 813, 128, 42, 7, 1, false⟩,
   ⟨813, 829, 128, 42, 7, 1, false⟩, ⟨829, 845, 128, 42, 7, 1, false⟩,
   ⟨845, 861, 128, 42, 7, 1, false⟩, ⟨861, 893, 128, 42, 9, 1, false⟩,
   ⟨893, 925, 128, 42, 8, 1, false⟩, ⟨925, 957, 128, 41, 7, 1, false⟩,
   ⟨957, 989, 128, 41, 7, 1, false⟩, ⟨989, 1021, 128, 41, 7, 1, false⟩,
   ⟨1021, 1053, 128, 41, 7, 1, false⟩, ⟨1053, 1085, 128, 40, 6, 1, false⟩,
   ⟨1085, 1117, 128, 40, 6, 1, false⟩, ⟨1117, 1149, 128, 40, 6, 1, false⟩,
   ⟨1149, 1181, 128, 40, 6, 1, false⟩, ⟨1181, 1213, 128, 39, 5, 1, false⟩,
   ⟨1213, 1245, 128, 39, 5, 1, false⟩, ⟨1245, 1309, 128, 39, 8, 1, false⟩,
   ⟨1309, 1373, 128, 38, 7, 1, false⟩, ⟨1373, 1437, 128, 38, 7, 1, false⟩,
   ⟨1437, 1501, 128, 37, 6, 1, false⟩, ⟨1501, 1565, 128, 37, 6, 1, false⟩,
   ⟨1565, 1629, 128, 36, 5, 1, false⟩, ⟨1629, 1693, 128, 36, 5, 1, false⟩,
   ⟨1693, 1757, 128, 35, 5, 1, false⟩, ⟨1757, 1821, 128, 35, 5, 1, false⟩,
   ⟨1821, 1885, 128, 34, 5, 1, false⟩, ⟨1885, 1949, 128, 34, 5, 1, false⟩,
   ⟨1949, 2077, 128, 33, 7, 1, false⟩, ⟨2077, 2205, 128, 32, 6, 1, false⟩,
   ⟨2205, 2333, 128, 31, 7, 0, false⟩, ⟨2333, 2461, 128, 30, 6, 0, false⟩,
   ⟨2461, 2589, 128, 29, 5, 0, false⟩, ⟨2589, 2717, 128, 28, 5, 0, false⟩,
   ⟨2717, 2845, 128, 27, 5, 0, false⟩, ⟨2845, 2973, 128, 26, 4, 0, false⟩,
   ⟨2973, 3229, 128, 25, 7, 1, false⟩, ⟨3229, 3485, 128, 23, 6, 0, false⟩,
   ⟨3485, 3741, 128, 21, 5, 0, false⟩, ⟨3741, 3997, 128, 19, 5, 0, false⟩,
   ⟨3997, 4253, 128, 17, 5, 0, false⟩, ⟨4253, 4509, 128, 15, 4, 0, false⟩,
   ⟨4509, 4765, 128, 13, 4, 0, false⟩, ⟨4765, 5021, 128, 11, 4, 0, false⟩,
   ⟨5021, 5533, 128, 9, 6, 0, false⟩, ⟨5533, 6045, 128, 5, 5, 0, false⟩,
   ⟨6045, 6144, 128, 1, 1, 0, false⟩]
def pcp091_od2_s1_boxes : List OddFastBox :=
  pcp091_od2_s1_boxes_c0 ++ pcp091_od2_s1_boxes_c1
private theorem pcp091_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp091_pPos pcp091_pNeg pcp091_pPosCol pcp091_pNegCol
      5170 5184 12810 12855 10000 2 48 1 6144 128
      781 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp091_pPos pcp091_pNeg pcp091_pPosCol pcp091_pNegCol
      5170 5184 12810 12855 10000 2 48 1 6144 128
      463 128 (pcp091_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_59 <|
  hr
private theorem pcp091_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp091_pPos pcp091_pNeg pcp091_pPosCol pcp091_pNegCol
      5170 5184 12810 12855 10000 2 48 1 6144 128
      781 128 pcp091_od2_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od2_s1_106 <|
  checkOddSegFast_nil (by decide)
theorem pcp091_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp091_pPos pcp091_pNeg pcp091_pPosCol pcp091_pNegCol
      5170 5184 12810 12855 10000 2 48 1 6144 128
      463 128 pcp091_od2_s1_boxes = true :=
  pcp091_od2_s1_ok_s0 <|
  pcp091_od2_s1_ok_last

theorem pcp091_od2_s1 :
    OnRect 5170 5184 12810 12855 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp091_alpha 48 1 2
        463 128 6144 128) :=
  pcp091_oddSeg 2 463 128 (by decide) 6144 128 (by decide)
    pcp091_od2_s1_boxes rfl pcp091_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
