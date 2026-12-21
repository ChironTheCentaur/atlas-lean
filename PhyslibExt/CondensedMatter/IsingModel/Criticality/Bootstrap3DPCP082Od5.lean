/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP082Core

/-!
# Parent Odd Continuum Chunk 5 for `[64/125,1027/2000]x[121/100,61/50]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp082_od5_s0_0 :
    pcp082_odBoxOk 5
      ⟨48, 49, 8, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_1 :
    pcp082_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_2 :
    pcp082_odBoxOk 5
      ⟨99, 100, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_3 :
    pcp082_odBoxOk 5
      ⟨100, 101, 16, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_4 :
    pcp082_odBoxOk 5
      ⟨202, 203, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_5 :
    pcp082_odBoxOk 5
      ⟨203, 204, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_6 :
    pcp082_odBoxOk 5
      ⟨204, 205, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_7 :
    pcp082_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_8 :
    pcp082_odBoxOk 5
      ⟨411, 412, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_9 :
    pcp082_odBoxOk 5
      ⟨412, 413, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_10 :
    pcp082_odBoxOk 5
      ⟨413, 414, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_11 :
    pcp082_odBoxOk 5
      ⟨414, 415, 64, 42, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_12 :
    pcp082_odBoxOk 5
      ⟨415, 416, 64, 42, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_13 :
    pcp082_odBoxOk 5
      ⟨416, 417, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_14 :
    pcp082_odBoxOk 5
      ⟨417, 418, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_15 :
    pcp082_odBoxOk 5
      ⟨418, 419, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_16 :
    pcp082_odBoxOk 5
      ⟨419, 420, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_17 :
    pcp082_odBoxOk 5
      ⟨420, 421, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_18 :
    pcp082_odBoxOk 5
      ⟨421, 423, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_19 :
    pcp082_odBoxOk 5
      ⟨423, 425, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_20 :
    pcp082_odBoxOk 5
      ⟨425, 427, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_21 :
    pcp082_odBoxOk 5
      ⟨427, 429, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_22 :
    pcp082_odBoxOk 5
      ⟨429, 431, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_23 :
    pcp082_odBoxOk 5
      ⟨431, 433, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_24 :
    pcp082_odBoxOk 5
      ⟨433, 435, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_25 :
    pcp082_odBoxOk 5
      ⟨435, 437, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_26 :
    pcp082_odBoxOk 5
      ⟨437, 441, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_27 :
    pcp082_odBoxOk 5
      ⟨441, 445, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_28 :
    pcp082_odBoxOk 5
      ⟨445, 449, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_29 :
    pcp082_odBoxOk 5
      ⟨449, 453, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_30 :
    pcp082_odBoxOk 5
      ⟨453, 457, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_31 :
    pcp082_odBoxOk 5
      ⟨457, 461, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_32 :
    pcp082_odBoxOk 5
      ⟨461, 465, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_33 :
    pcp082_odBoxOk 5
      ⟨465, 469, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_34 :
    pcp082_odBoxOk 5
      ⟨469, 473, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_35 :
    pcp082_odBoxOk 5
      ⟨473, 477, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_36 :
    pcp082_odBoxOk 5
      ⟨477, 481, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_37 :
    pcp082_odBoxOk 5
      ⟨481, 485, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_38 :
    pcp082_odBoxOk 5
      ⟨485, 489, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_39 :
    pcp082_odBoxOk 5
      ⟨489, 493, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_40 :
    pcp082_odBoxOk 5
      ⟨493, 497, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_41 :
    pcp082_odBoxOk 5
      ⟨497, 501, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_42 :
    pcp082_odBoxOk 5
      ⟨501, 505, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_43 :
    pcp082_odBoxOk 5
      ⟨505, 509, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_44 :
    pcp082_odBoxOk 5
      ⟨509, 513, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_45 :
    pcp082_odBoxOk 5
      ⟨513, 517, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_46 :
    pcp082_odBoxOk 5
      ⟨517, 521, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_47 :
    pcp082_odBoxOk 5
      ⟨521, 525, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_48 :
    pcp082_odBoxOk 5
      ⟨525, 529, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_49 :
    pcp082_odBoxOk 5
      ⟨529, 533, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_50 :
    pcp082_odBoxOk 5
      ⟨533, 537, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_51 :
    pcp082_odBoxOk 5
      ⟨537, 541, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_52 :
    pcp082_odBoxOk 5
      ⟨541, 545, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_53 :
    pcp082_odBoxOk 5
      ⟨545, 549, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_54 :
    pcp082_odBoxOk 5
      ⟨549, 553, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_55 :
    pcp082_odBoxOk 5
      ⟨553, 557, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_56 :
    pcp082_odBoxOk 5
      ⟨557, 561, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_57 :
    pcp082_odBoxOk 5
      ⟨561, 565, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_58 :
    pcp082_odBoxOk 5
      ⟨565, 569, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_59 :
    pcp082_odBoxOk 5
      ⟨569, 573, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_60 :
    pcp082_odBoxOk 5
      ⟨573, 577, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_61 :
    pcp082_odBoxOk 5
      ⟨577, 581, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_62 :
    pcp082_odBoxOk 5
      ⟨581, 585, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_63 :
    pcp082_odBoxOk 5
      ⟨585, 589, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_64 :
    pcp082_odBoxOk 5
      ⟨589, 597, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_65 :
    pcp082_odBoxOk 5
      ⟨597, 605, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_66 :
    pcp082_odBoxOk 5
      ⟨605, 613, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_67 :
    pcp082_odBoxOk 5
      ⟨613, 621, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_68 :
    pcp082_odBoxOk 5
      ⟨621, 629, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_69 :
    pcp082_odBoxOk 5
      ⟨629, 637, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_70 :
    pcp082_odBoxOk 5
      ⟨637, 645, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_71 :
    pcp082_odBoxOk 5
      ⟨645, 653, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_72 :
    pcp082_odBoxOk 5
      ⟨653, 661, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_73 :
    pcp082_odBoxOk 5
      ⟨661, 669, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_74 :
    pcp082_odBoxOk 5
      ⟨669, 677, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_75 :
    pcp082_odBoxOk 5
      ⟨677, 685, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_76 :
    pcp082_odBoxOk 5
      ⟨685, 701, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_77 :
    pcp082_odBoxOk 5
      ⟨701, 717, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_78 :
    pcp082_odBoxOk 5
      ⟨717, 733, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_79 :
    pcp082_odBoxOk 5
      ⟨733, 749, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_80 :
    pcp082_odBoxOk 5
      ⟨749, 765, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_81 :
    pcp082_odBoxOk 5
      ⟨765, 781, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_82 :
    pcp082_odBoxOk 5
      ⟨781, 797, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_83 :
    pcp082_odBoxOk 5
      ⟨797, 813, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_84 :
    pcp082_odBoxOk 5
      ⟨813, 829, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_85 :
    pcp082_odBoxOk 5
      ⟨829, 845, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_86 :
    pcp082_odBoxOk 5
      ⟨845, 861, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_87 :
    pcp082_odBoxOk 5
      ⟨861, 877, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_88 :
    pcp082_odBoxOk 5
      ⟨877, 909, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_89 :
    pcp082_odBoxOk 5
      ⟨909, 941, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_90 :
    pcp082_odBoxOk 5
      ⟨941, 973, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_91 :
    pcp082_odBoxOk 5
      ⟨973, 1005, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_92 :
    pcp082_odBoxOk 5
      ⟨1005, 1037, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_93 :
    pcp082_odBoxOk 5
      ⟨1037, 1069, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_94 :
    pcp082_odBoxOk 5
      ⟨1069, 1101, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_95 :
    pcp082_odBoxOk 5
      ⟨1101, 1133, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_96 :
    pcp082_odBoxOk 5
      ⟨1133, 1165, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_97 :
    pcp082_odBoxOk 5
      ⟨1165, 1197, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_98 :
    pcp082_odBoxOk 5
      ⟨1197, 1229, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_99 :
    pcp082_odBoxOk 5
      ⟨1229, 1261, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_100 :
    pcp082_odBoxOk 5
      ⟨1261, 1325, 64, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_101 :
    pcp082_odBoxOk 5
      ⟨1325, 1389, 64, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_102 :
    pcp082_odBoxOk 5
      ⟨1389, 1453, 64, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_103 :
    pcp082_odBoxOk 5
      ⟨1453, 1517, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_104 :
    pcp082_odBoxOk 5
      ⟨1517, 1581, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_105 :
    pcp082_odBoxOk 5
      ⟨1581, 1645, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_106 :
    pcp082_odBoxOk 5
      ⟨1645, 1709, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_107 :
    pcp082_odBoxOk 5
      ⟨1709, 1773, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_108 :
    pcp082_odBoxOk 5
      ⟨1773, 1837, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_109 :
    pcp082_odBoxOk 5
      ⟨1837, 1901, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_110 :
    pcp082_odBoxOk 5
      ⟨1901, 1965, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_111 :
    pcp082_odBoxOk 5
      ⟨1965, 2029, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_112 :
    pcp082_odBoxOk 5
      ⟨2029, 2093, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_113 :
    pcp082_odBoxOk 5
      ⟨2093, 2221, 64, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_114 :
    pcp082_odBoxOk 5
      ⟨2221, 2349, 64, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_115 :
    pcp082_odBoxOk 5
      ⟨2349, 2477, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_116 :
    pcp082_odBoxOk 5
      ⟨2477, 2605, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_117 :
    pcp082_odBoxOk 5
      ⟨2605, 2733, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_118 :
    pcp082_odBoxOk 5
      ⟨2733, 2861, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_119 :
    pcp082_odBoxOk 5
      ⟨5722, 5933, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp082_od5_s0_120 :
    pcp082_odBoxOk 5
      ⟨5933, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp082_od5_s0_boxes_c0 : List OddFastBox :=
  [⟨48, 49, 8, 42, 13, 1, true⟩, ⟨98, 99, 16, 42, 10, 1, true⟩, ⟨99, 100, 16, 42, 11, 1, true⟩,
   ⟨100, 101, 16, 42, 13, 1, true⟩, ⟨202, 203, 32, 42, 11, 1, true⟩,
   ⟨203, 204, 32, 42, 12, 1, true⟩, ⟨204, 205, 32, 42, 14, 1, true⟩,
   ⟨410, 411, 64, 42, 12, 1, true⟩, ⟨411, 412, 64, 42, 13, 1, true⟩,
   ⟨412, 413, 64, 42, 14, 1, true⟩, ⟨413, 414, 64, 42, 14, 1, true⟩,
   ⟨414, 415, 64, 42, 12, 4, true⟩, ⟨415, 416, 64, 42, 16, 1, true⟩,
   ⟨416, 417, 64, 42, 14, 1, false⟩, ⟨417, 418, 64, 42, 13, 1, false⟩,
   ⟨418, 419, 64, 42, 12, 1, false⟩, ⟨419, 420, 64, 42, 12, 1, false⟩,
   ⟨420, 421, 64, 42, 12, 1, false⟩, ⟨421, 423, 64, 42, 14, 1, false⟩,
   ⟨423, 425, 64, 42, 12, 1, false⟩, ⟨425, 427, 64, 42, 11, 1, false⟩,
   ⟨427, 429, 64, 42, 11, 1, false⟩, ⟨429, 431, 64, 42, 10, 1, false⟩,
   ⟨431, 433, 64, 42, 10, 1, false⟩, ⟨433, 435, 64, 42, 10, 1, false⟩,
   ⟨435, 437, 64, 42, 10, 1, false⟩, ⟨437, 441, 64, 42, 12, 1, false⟩,
   ⟨441, 445, 64, 42, 11, 1, false⟩, ⟨445, 449, 64, 42, 10, 1, false⟩,
   ⟨449, 453, 64, 41, 10, 1, false⟩, ⟨453, 457, 64, 41, 10, 1, false⟩,
   ⟨457, 461, 64, 41, 10, 1, false⟩, ⟨461, 465, 64, 41, 10, 1, false⟩,
   ⟨465, 469, 64, 41, 10, 1, false⟩, ⟨469, 473, 64, 41, 10, 1, false⟩,
   ⟨473, 477, 64, 41, 10, 1, false⟩, ⟨477, 481, 64, 41, 10, 1, false⟩,
   ⟨481, 485, 64, 41, 10, 1, false⟩, ⟨485, 489, 64, 41, 10, 1, false⟩,
   ⟨489, 493, 64, 41, 10, 1, false⟩, ⟨493, 497, 64, 41, 10, 1, false⟩,
   ⟨497, 501, 64, 41, 10, 1, false⟩, ⟨501, 505, 64, 41, 10, 1, false⟩,
   ⟨505, 509, 64, 41, 10, 1, false⟩, ⟨509, 513, 64, 41, 11, 1, false⟩,
   ⟨513, 517, 64, 40, 11, 1, false⟩, ⟨517, 521, 64, 40, 11, 1, false⟩,
   ⟨521, 525, 64, 40, 11, 1, false⟩, ⟨525, 529, 64, 40, 11, 1, false⟩,
   ⟨529, 533, 64, 40, 11, 1, false⟩, ⟨533, 537, 64, 40, 10, 1, false⟩,
   ⟨537, 541, 64, 40, 10, 1, false⟩, ⟨541, 545, 64, 40, 10, 1, false⟩,
   ⟨545, 549, 64, 40, 10, 1, false⟩, ⟨549, 553, 64, 40, 9, 1, false⟩,
   ⟨553, 557, 64, 40, 9, 1, false⟩, ⟨557, 561, 64, 40, 9, 1, false⟩,
   ⟨561, 565, 64, 40, 8, 1, false⟩, ⟨565, 569, 64, 40, 8, 1, false⟩,
   ⟨569, 573, 64, 40, 8, 1, false⟩]
def pcp082_od5_s0_boxes_c1 : List OddFastBox :=
  [⟨573, 577, 64, 40, 8, 1, false⟩, ⟨577, 581, 64, 39, 8, 1, false⟩,
   ⟨581, 585, 64, 39, 8, 1, false⟩, ⟨585, 589, 64, 39, 7, 1, false⟩,
   ⟨589, 597, 64, 39, 10, 1, false⟩, ⟨597, 605, 64, 39, 9, 1, false⟩,
   ⟨605, 613, 64, 39, 8, 1, false⟩, ⟨613, 621, 64, 39, 8, 1, false⟩,
   ⟨621, 629, 64, 39, 7, 1, false⟩, ⟨629, 637, 64, 39, 7, 1, false⟩,
   ⟨637, 645, 64, 39, 7, 1, false⟩, ⟨645, 653, 64, 38, 7, 1, false⟩,
   ⟨653, 661, 64, 38, 7, 1, false⟩, ⟨661, 669, 64, 38, 6, 1, false⟩,
   ⟨669, 677, 64, 38, 6, 1, false⟩, ⟨677, 685, 64, 38, 6, 1, false⟩,
   ⟨685, 701, 64, 38, 9, 1, false⟩, ⟨701, 717, 64, 38, 7, 1, false⟩,
   ⟨717, 733, 64, 37, 7, 1, false⟩, ⟨733, 749, 64, 37, 7, 1, false⟩,
   ⟨749, 765, 64, 37, 6, 1, false⟩, ⟨765, 781, 64, 37, 6, 1, false⟩,
   ⟨781, 797, 64, 36, 6, 1, false⟩, ⟨797, 813, 64, 36, 5, 1, false⟩,
   ⟨813, 829, 64, 36, 5, 1, false⟩, ⟨829, 845, 64, 36, 5, 1, false⟩,
   ⟨845, 861, 64, 35, 5, 1, false⟩, ⟨861, 877, 64, 35, 5, 1, false⟩,
   ⟨877, 909, 64, 35, 8, 1, false⟩, ⟨909, 941, 64, 34, 7, 1, false⟩,
   ⟨941, 973, 64, 34, 6, 1, false⟩, ⟨973, 1005, 64, 33, 6, 1, false⟩,
   ⟨1005, 1037, 64, 33, 5, 1, false⟩, ⟨1037, 1069, 64, 32, 5, 1, false⟩,
   ⟨1069, 1101, 64, 32, 5, 1, false⟩, ⟨1101, 1133, 64, 31, 5, 1, false⟩,
   ⟨1133, 1165, 64, 31, 5, 1, false⟩, ⟨1165, 1197, 64, 30, 5, 1, false⟩,
   ⟨1197, 1229, 64, 30, 6, 0, false⟩, ⟨1229, 1261, 64, 29, 5, 0, false⟩,
   ⟨1261, 1325, 64, 29, 8, 1, false⟩, ⟨1325, 1389, 64, 28, 6, 1, false⟩,
   ⟨1389, 1453, 64, 27, 6, 1, false⟩, ⟨1453, 1517, 64, 26, 6, 0, false⟩,
   ⟨1517, 1581, 64, 25, 5, 0, false⟩, ⟨1581, 1645, 64, 24, 5, 0, false⟩,
   ⟨1645, 1709, 64, 23, 5, 0, false⟩, ⟨1709, 1773, 64, 22, 5, 0, false⟩,
   ⟨1773, 1837, 64, 21, 4, 0, false⟩, ⟨1837, 1901, 64, 20, 4, 0, false⟩,
   ⟨1901, 1965, 64, 19, 4, 0, false⟩, ⟨1965, 2029, 64, 18, 4, 0, false⟩,
   ⟨2029, 2093, 64, 17, 4, 0, false⟩, ⟨2093, 2221, 64, 16, 6, 1, false⟩,
   ⟨2221, 2349, 64, 14, 6, 0, false⟩, ⟨2349, 2477, 64, 12, 5, 0, false⟩,
   ⟨2477, 2605, 64, 10, 5, 0, false⟩, ⟨2605, 2733, 64, 8, 5, 0, false⟩,
   ⟨2733, 2861, 64, 6, 4, 0, false⟩, ⟨5722, 5933, 128, 4, 4, 0, false⟩]
def pcp082_od5_s0_boxes_c2 : List OddFastBox :=
  [⟨5933, 6144, 128, 2, 2, 0, false⟩]
def pcp082_od5_s0_boxes : List OddFastBox :=
  pcp082_od5_s0_boxes_c0 ++ pcp082_od5_s0_boxes_c1 ++ pcp082_od5_s0_boxes_c2
private theorem pcp082_od5_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp082_pPos pcp082_pNeg pcp082_pPosCol pcp082_pNegCol
      1024 1027 2420 2440 2000 5 48 1 6144 128
      573 64 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp082_pPos pcp082_pNeg pcp082_pPosCol pcp082_pNegCol
      1024 1027 2420 2440 2000 5 48 1 6144 128
      48 8 (pcp082_od5_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_59 <|
  hr
private theorem pcp082_od5_s0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp082_pPos pcp082_pNeg pcp082_pPosCol pcp082_pNegCol
      1024 1027 2420 2440 2000 5 48 1 6144 128
      5933 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp082_pPos pcp082_pNeg pcp082_pPosCol pcp082_pNegCol
      1024 1027 2420 2440 2000 5 48 1 6144 128
      573 64 (pcp082_od5_s0_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_119 <|
  hr
private theorem pcp082_od5_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp082_pPos pcp082_pNeg pcp082_pPosCol pcp082_pNegCol
      1024 1027 2420 2440 2000 5 48 1 6144 128
      5933 128 pcp082_od5_s0_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp082_od5_s0_120 <|
  checkOddSegFast_nil (by decide)
theorem pcp082_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp082_pPos pcp082_pNeg pcp082_pPosCol pcp082_pNegCol
      1024 1027 2420 2440 2000 5 48 1 6144 128
      48 8 pcp082_od5_s0_boxes = true :=
  pcp082_od5_s0_ok_s0 <|
  pcp082_od5_s0_ok_s1 <|
  pcp082_od5_s0_ok_last

theorem pcp082_od5_s0 :
    OnRect 1024 1027 2420 2440 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp082_alpha 48 1 5
        48 8 6144 128) :=
  pcp082_oddSeg 5 48 8 (by decide) 6144 128 (by decide)
    pcp082_od5_s0_boxes rfl pcp082_od5_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
