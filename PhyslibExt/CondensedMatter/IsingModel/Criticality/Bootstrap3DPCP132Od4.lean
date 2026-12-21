/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP132Core

/-!
# Parent Odd Continuum Chunk 4 for `[64/125,1027/2000]x[2169/1600,543/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp132_od4_s0_0 :
    pcp132_odBoxOk 4
      ⟨40, 41, 8, 43, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_1 :
    pcp132_odBoxOk 4
      ⟨41, 42, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_2 :
    pcp132_odBoxOk 4
      ⟨42, 43, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_3 :
    pcp132_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_4 :
    pcp132_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_5 :
    pcp132_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_6 :
    pcp132_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_7 :
    pcp132_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_8 :
    pcp132_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_9 :
    pcp132_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_10 :
    pcp132_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_11 :
    pcp132_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_12 :
    pcp132_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_13 :
    pcp132_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_14 :
    pcp132_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_15 :
    pcp132_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_16 :
    pcp132_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_17 :
    pcp132_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_18 :
    pcp132_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_19 :
    pcp132_odBoxOk 4
      ⟨387, 388, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_20 :
    pcp132_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_21 :
    pcp132_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_22 :
    pcp132_odBoxOk 4
      ⟨390, 391, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_23 :
    pcp132_odBoxOk 4
      ⟨391, 392, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_24 :
    pcp132_odBoxOk 4
      ⟨392, 393, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_25 :
    pcp132_odBoxOk 4
      ⟨393, 394, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_26 :
    pcp132_odBoxOk 4
      ⟨394, 395, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_27 :
    pcp132_odBoxOk 4
      ⟨395, 396, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_28 :
    pcp132_odBoxOk 4
      ⟨396, 397, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_29 :
    pcp132_odBoxOk 4
      ⟨397, 399, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_30 :
    pcp132_odBoxOk 4
      ⟨399, 401, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_31 :
    pcp132_odBoxOk 4
      ⟨401, 403, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_32 :
    pcp132_odBoxOk 4
      ⟨403, 405, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_33 :
    pcp132_odBoxOk 4
      ⟨405, 407, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_34 :
    pcp132_odBoxOk 4
      ⟨407, 409, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_35 :
    pcp132_odBoxOk 4
      ⟨409, 413, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_36 :
    pcp132_odBoxOk 4
      ⟨413, 417, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_37 :
    pcp132_odBoxOk 4
      ⟨417, 421, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_38 :
    pcp132_odBoxOk 4
      ⟨421, 425, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_39 :
    pcp132_odBoxOk 4
      ⟨425, 429, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_40 :
    pcp132_odBoxOk 4
      ⟨429, 433, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_41 :
    pcp132_odBoxOk 4
      ⟨433, 437, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_42 :
    pcp132_odBoxOk 4
      ⟨437, 441, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_43 :
    pcp132_odBoxOk 4
      ⟨441, 445, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_44 :
    pcp132_odBoxOk 4
      ⟨445, 449, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_45 :
    pcp132_odBoxOk 4
      ⟨449, 453, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_46 :
    pcp132_odBoxOk 4
      ⟨453, 457, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_47 :
    pcp132_odBoxOk 4
      ⟨457, 461, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_48 :
    pcp132_odBoxOk 4
      ⟨461, 469, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_49 :
    pcp132_odBoxOk 4
      ⟨469, 477, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_50 :
    pcp132_odBoxOk 4
      ⟨477, 485, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_51 :
    pcp132_odBoxOk 4
      ⟨485, 493, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_52 :
    pcp132_odBoxOk 4
      ⟨493, 501, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_53 :
    pcp132_odBoxOk 4
      ⟨501, 509, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_54 :
    pcp132_odBoxOk 4
      ⟨509, 517, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_55 :
    pcp132_odBoxOk 4
      ⟨517, 525, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_56 :
    pcp132_odBoxOk 4
      ⟨525, 533, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_57 :
    pcp132_odBoxOk 4
      ⟨533, 541, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_58 :
    pcp132_odBoxOk 4
      ⟨541, 549, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_59 :
    pcp132_odBoxOk 4
      ⟨549, 557, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_60 :
    pcp132_odBoxOk 4
      ⟨557, 565, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_61 :
    pcp132_odBoxOk 4
      ⟨565, 573, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_62 :
    pcp132_odBoxOk 4
      ⟨573, 581, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_63 :
    pcp132_odBoxOk 4
      ⟨581, 589, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_64 :
    pcp132_odBoxOk 4
      ⟨589, 597, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_65 :
    pcp132_odBoxOk 4
      ⟨597, 605, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_66 :
    pcp132_odBoxOk 4
      ⟨605, 613, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_67 :
    pcp132_odBoxOk 4
      ⟨613, 621, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_68 :
    pcp132_odBoxOk 4
      ⟨621, 629, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_69 :
    pcp132_odBoxOk 4
      ⟨629, 637, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_70 :
    pcp132_odBoxOk 4
      ⟨637, 645, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_71 :
    pcp132_odBoxOk 4
      ⟨645, 653, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_72 :
    pcp132_odBoxOk 4
      ⟨653, 661, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_73 :
    pcp132_odBoxOk 4
      ⟨661, 669, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_74 :
    pcp132_odBoxOk 4
      ⟨669, 677, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_75 :
    pcp132_odBoxOk 4
      ⟨677, 685, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_76 :
    pcp132_odBoxOk 4
      ⟨685, 693, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_77 :
    pcp132_odBoxOk 4
      ⟨693, 701, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_78 :
    pcp132_odBoxOk 4
      ⟨701, 709, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_79 :
    pcp132_odBoxOk 4
      ⟨709, 717, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_80 :
    pcp132_odBoxOk 4
      ⟨717, 725, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_81 :
    pcp132_odBoxOk 4
      ⟨725, 733, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_82 :
    pcp132_odBoxOk 4
      ⟨733, 741, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_83 :
    pcp132_odBoxOk 4
      ⟨741, 749, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_84 :
    pcp132_odBoxOk 4
      ⟨749, 757, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_85 :
    pcp132_odBoxOk 4
      ⟨757, 765, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_86 :
    pcp132_odBoxOk 4
      ⟨765, 773, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_87 :
    pcp132_odBoxOk 4
      ⟨773, 781, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_88 :
    pcp132_odBoxOk 4
      ⟨781, 789, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_89 :
    pcp132_odBoxOk 4
      ⟨789, 797, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_90 :
    pcp132_odBoxOk 4
      ⟨797, 805, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_91 :
    pcp132_odBoxOk 4
      ⟨805, 813, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_92 :
    pcp132_odBoxOk 4
      ⟨813, 829, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_93 :
    pcp132_odBoxOk 4
      ⟨829, 845, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_94 :
    pcp132_odBoxOk 4
      ⟨845, 861, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_95 :
    pcp132_odBoxOk 4
      ⟨861, 877, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_96 :
    pcp132_odBoxOk 4
      ⟨877, 893, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_97 :
    pcp132_odBoxOk 4
      ⟨893, 909, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_98 :
    pcp132_odBoxOk 4
      ⟨909, 925, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_99 :
    pcp132_odBoxOk 4
      ⟨925, 941, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_100 :
    pcp132_odBoxOk 4
      ⟨941, 957, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_101 :
    pcp132_odBoxOk 4
      ⟨957, 973, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_102 :
    pcp132_odBoxOk 4
      ⟨973, 989, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_103 :
    pcp132_odBoxOk 4
      ⟨989, 1005, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_104 :
    pcp132_odBoxOk 4
      ⟨1005, 1021, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_105 :
    pcp132_odBoxOk 4
      ⟨1021, 1037, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_106 :
    pcp132_odBoxOk 4
      ⟨1037, 1053, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_107 :
    pcp132_odBoxOk 4
      ⟨1053, 1069, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_108 :
    pcp132_odBoxOk 4
      ⟨1069, 1085, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_109 :
    pcp132_odBoxOk 4
      ⟨1085, 1117, 64, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_110 :
    pcp132_odBoxOk 4
      ⟨1117, 1149, 64, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_111 :
    pcp132_odBoxOk 4
      ⟨1149, 1181, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_112 :
    pcp132_odBoxOk 4
      ⟨1181, 1213, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_113 :
    pcp132_odBoxOk 4
      ⟨1213, 1245, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_114 :
    pcp132_odBoxOk 4
      ⟨1245, 1277, 64, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_115 :
    pcp132_odBoxOk 4
      ⟨1277, 1309, 64, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_116 :
    pcp132_odBoxOk 4
      ⟨1309, 1341, 64, 28, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_117 :
    pcp132_odBoxOk 4
      ⟨1341, 1373, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_118 :
    pcp132_odBoxOk 4
      ⟨1373, 1405, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_119 :
    pcp132_odBoxOk 4
      ⟨1405, 1437, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_120 :
    pcp132_odBoxOk 4
      ⟨1437, 1469, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_121 :
    pcp132_odBoxOk 4
      ⟨1469, 1501, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_122 :
    pcp132_odBoxOk 4
      ⟨1501, 1533, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_123 :
    pcp132_odBoxOk 4
      ⟨1533, 1565, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_124 :
    pcp132_odBoxOk 4
      ⟨1565, 1597, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_125 :
    pcp132_odBoxOk 4
      ⟨1597, 1629, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_126 :
    pcp132_odBoxOk 4
      ⟨1629, 1693, 64, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_127 :
    pcp132_odBoxOk 4
      ⟨1693, 1757, 64, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_128 :
    pcp132_odBoxOk 4
      ⟨1757, 1821, 64, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_129 :
    pcp132_odBoxOk 4
      ⟨1821, 1885, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_130 :
    pcp132_odBoxOk 4
      ⟨1885, 1949, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_131 :
    pcp132_odBoxOk 4
      ⟨1949, 2013, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_132 :
    pcp132_odBoxOk 4
      ⟨2013, 2077, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_133 :
    pcp132_odBoxOk 4
      ⟨2077, 2141, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_134 :
    pcp132_odBoxOk 4
      ⟨2141, 2205, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_135 :
    pcp132_odBoxOk 4
      ⟨2205, 2269, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_136 :
    pcp132_odBoxOk 4
      ⟨2269, 2333, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_137 :
    pcp132_odBoxOk 4
      ⟨2333, 2397, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_138 :
    pcp132_odBoxOk 4
      ⟨2397, 2461, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_139 :
    pcp132_odBoxOk 4
      ⟨2461, 2525, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_140 :
    pcp132_odBoxOk 4
      ⟨2525, 2589, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_141 :
    pcp132_odBoxOk 4
      ⟨2589, 2653, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_142 :
    pcp132_odBoxOk 4
      ⟨2653, 2717, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_143 :
    pcp132_odBoxOk 4
      ⟨2717, 2845, 64, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_144 :
    pcp132_odBoxOk 4
      ⟨5690, 5917, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od4_s0_145 :
    pcp132_odBoxOk 4
      ⟨5917, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp132_od4_s0_boxes_c0 : List OddFastBox :=
  [⟨40, 41, 8, 43, 12, 4, true⟩, ⟨41, 42, 8, 43, 11, 1, true⟩, ⟨42, 43, 8, 43, 11, 1, true⟩,
   ⟨86, 87, 16, 43, 9, 1, true⟩, ⟨87, 88, 16, 43, 9, 1, true⟩, ⟨88, 89, 16, 43, 9, 1, false⟩,
   ⟨89, 90, 16, 43, 9, 1, false⟩, ⟨90, 91, 16, 43, 10, 1, false⟩, ⟨91, 92, 16, 43, 10, 1, false⟩,
   ⟨92, 93, 16, 43, 11, 1, false⟩, ⟨186, 187, 32, 43, 9, 1, false⟩,
   ⟨187, 188, 32, 43, 10, 1, false⟩, ⟨188, 189, 32, 43, 10, 1, false⟩,
   ⟨189, 190, 32, 43, 10, 1, false⟩, ⟨190, 191, 32, 43, 11, 1, false⟩,
   ⟨191, 192, 32, 43, 12, 1, false⟩, ⟨384, 385, 64, 42, 11, 1, false⟩,
   ⟨385, 386, 64, 42, 11, 1, false⟩, ⟨386, 387, 64, 42, 11, 1, false⟩,
   ⟨387, 388, 64, 42, 12, 1, false⟩, ⟨388, 389, 64, 42, 12, 1, false⟩,
   ⟨389, 390, 64, 42, 13, 1, false⟩, ⟨390, 391, 64, 42, 13, 1, false⟩,
   ⟨391, 392, 64, 42, 13, 1, false⟩, ⟨392, 393, 64, 42, 12, 1, false⟩,
   ⟨393, 394, 64, 42, 12, 1, false⟩, ⟨394, 395, 64, 42, 11, 1, false⟩,
   ⟨395, 396, 64, 42, 11, 1, false⟩, ⟨396, 397, 64, 42, 11, 1, false⟩,
   ⟨397, 399, 64, 42, 12, 1, false⟩, ⟨399, 401, 64, 42, 11, 1, false⟩,
   ⟨401, 403, 64, 42, 11, 1, false⟩, ⟨403, 405, 64, 42, 10, 1, false⟩,
   ⟨405, 407, 64, 42, 9, 1, false⟩, ⟨407, 409, 64, 42, 9, 1, false⟩,
   ⟨409, 413, 64, 42, 13, 1, false⟩, ⟨413, 417, 64, 42, 10, 1, false⟩,
   ⟨417, 421, 64, 42, 9, 1, false⟩, ⟨421, 425, 64, 42, 9, 1, false⟩,
   ⟨425, 429, 64, 42, 9, 1, false⟩, ⟨429, 433, 64, 42, 9, 1, false⟩,
   ⟨433, 437, 64, 42, 8, 1, false⟩, ⟨437, 441, 64, 42, 8, 1, false⟩,
   ⟨441, 445, 64, 42, 8, 1, false⟩, ⟨445, 449, 64, 42, 7, 1, false⟩,
   ⟨449, 453, 64, 41, 7, 1, false⟩, ⟨453, 457, 64, 41, 7, 1, false⟩,
   ⟨457, 461, 64, 41, 7, 1, false⟩, ⟨461, 469, 64, 41, 10, 1, false⟩,
   ⟨469, 477, 64, 41, 9, 1, false⟩, ⟨477, 485, 64, 41, 9, 1, false⟩,
   ⟨485, 493, 64, 41, 8, 1, false⟩, ⟨493, 501, 64, 41, 8, 1, false⟩,
   ⟨501, 509, 64, 41, 8, 1, false⟩, ⟨509, 517, 64, 41, 8, 1, false⟩,
   ⟨517, 525, 64, 40, 8, 1, false⟩, ⟨525, 533, 64, 40, 7, 1, false⟩,
   ⟨533, 541, 64, 40, 7, 1, false⟩, ⟨541, 549, 64, 40, 7, 1, false⟩,
   ⟨549, 557, 64, 40, 7, 1, false⟩]
def pcp132_od4_s0_boxes_c1 : List OddFastBox :=
  [⟨557, 565, 64, 40, 7, 1, false⟩, ⟨565, 573, 64, 40, 7, 1, false⟩,
   ⟨573, 581, 64, 40, 7, 1, false⟩, ⟨581, 589, 64, 39, 7, 1, false⟩,
   ⟨589, 597, 64, 39, 7, 1, false⟩, ⟨597, 605, 64, 39, 7, 1, false⟩,
   ⟨605, 613, 64, 39, 7, 1, false⟩, ⟨613, 621, 64, 39, 7, 1, false⟩,
   ⟨621, 629, 64, 39, 7, 1, false⟩, ⟨629, 637, 64, 39, 7, 1, false⟩,
   ⟨637, 645, 64, 39, 7, 1, false⟩, ⟨645, 653, 64, 38, 7, 1, false⟩,
   ⟨653, 661, 64, 38, 7, 1, false⟩, ⟨661, 669, 64, 38, 7, 1, false⟩,
   ⟨669, 677, 64, 38, 7, 1, false⟩, ⟨677, 685, 64, 38, 7, 1, false⟩,
   ⟨685, 693, 64, 38, 7, 1, false⟩, ⟨693, 701, 64, 38, 7, 1, false⟩,
   ⟨701, 709, 64, 38, 7, 1, false⟩, ⟨709, 717, 64, 37, 7, 1, false⟩,
   ⟨717, 725, 64, 37, 7, 1, false⟩, ⟨725, 733, 64, 37, 7, 1, false⟩,
   ⟨733, 741, 64, 37, 7, 1, false⟩, ⟨741, 749, 64, 37, 6, 1, false⟩,
   ⟨749, 757, 64, 37, 6, 1, false⟩, ⟨757, 765, 64, 37, 6, 1, false⟩,
   ⟨765, 773, 64, 37, 6, 1, false⟩, ⟨773, 781, 64, 36, 5, 1, false⟩,
   ⟨781, 789, 64, 36, 5, 1, false⟩, ⟨789, 797, 64, 36, 5, 1, false⟩,
   ⟨797, 805, 64, 36, 5, 1, false⟩, ⟨805, 813, 64, 36, 5, 1, false⟩,
   ⟨813, 829, 64, 36, 10, 1, false⟩, ⟨829, 845, 64, 36, 7, 1, false⟩,
   ⟨845, 861, 64, 35, 7, 1, false⟩, ⟨861, 877, 64, 35, 6, 1, false⟩,
   ⟨877, 893, 64, 35, 6, 1, false⟩, ⟨893, 909, 64, 35, 6, 1, false⟩,
   ⟨909, 925, 64, 34, 5, 1, false⟩, ⟨925, 941, 64, 34, 5, 1, false⟩,
   ⟨941, 957, 64, 34, 5, 1, false⟩, ⟨957, 973, 64, 34, 5, 1, false⟩,
   ⟨973, 989, 64, 33, 5, 1, false⟩, ⟨989, 1005, 64, 33, 5, 1, false⟩,
   ⟨1005, 1021, 64, 33, 5, 1, false⟩, ⟨1021, 1037, 64, 33, 5, 1, false⟩,
   ⟨1037, 1053, 64, 32, 5, 1, false⟩, ⟨1053, 1069, 64, 32, 5, 1, false⟩,
   ⟨1069, 1085, 64, 32, 5, 1, false⟩, ⟨1085, 1117, 64, 32, 7, 1, false⟩,
   ⟨1117, 1149, 64, 31, 6, 1, false⟩, ⟨1149, 1181, 64, 31, 5, 1, false⟩,
   ⟨1181, 1213, 64, 30, 5, 1, false⟩, ⟨1213, 1245, 64, 30, 5, 1, false⟩,
   ⟨1245, 1277, 64, 29, 5, 1, false⟩, ⟨1277, 1309, 64, 29, 5, 1, false⟩,
   ⟨1309, 1341, 64, 28, 7, 0, false⟩, ⟨1341, 1373, 64, 28, 5, 0, false⟩,
   ⟨1373, 1405, 64, 27, 5, 0, false⟩, ⟨1405, 1437, 64, 27, 5, 0, false⟩]
def pcp132_od4_s0_boxes_c2 : List OddFastBox :=
  [⟨1437, 1469, 64, 26, 5, 0, false⟩, ⟨1469, 1501, 64, 26, 5, 0, false⟩,
   ⟨1501, 1533, 64, 25, 5, 0, false⟩, ⟨1533, 1565, 64, 25, 5, 0, false⟩,
   ⟨1565, 1597, 64, 24, 5, 0, false⟩, ⟨1597, 1629, 64, 24, 4, 0, false⟩,
   ⟨1629, 1693, 64, 23, 7, 1, false⟩, ⟨1693, 1757, 64, 22, 6, 1, false⟩,
   ⟨1757, 1821, 64, 21, 6, 0, false⟩, ⟨1821, 1885, 64, 20, 5, 0, false⟩,
   ⟨1885, 1949, 64, 19, 5, 0, false⟩, ⟨1949, 2013, 64, 18, 5, 0, false⟩,
   ⟨2013, 2077, 64, 17, 5, 0, false⟩, ⟨2077, 2141, 64, 16, 5, 0, false⟩,
   ⟨2141, 2205, 64, 15, 5, 0, false⟩, ⟨2205, 2269, 64, 14, 5, 0, false⟩,
   ⟨2269, 2333, 64, 13, 4, 0, false⟩, ⟨2333, 2397, 64, 12, 4, 0, false⟩,
   ⟨2397, 2461, 64, 11, 4, 0, false⟩, ⟨2461, 2525, 64, 10, 4, 0, false⟩,
   ⟨2525, 2589, 64, 9, 4, 0, false⟩, ⟨2589, 2653, 64, 8, 4, 0, false⟩,
   ⟨2653, 2717, 64, 7, 4, 0, false⟩, ⟨2717, 2845, 64, 6, 6, 1, false⟩,
   ⟨5690, 5917, 128, 4, 4, 0, false⟩, ⟨5917, 6144, 128, 2, 2, 0, false⟩]
def pcp132_od4_s0_boxes : List OddFastBox :=
  pcp132_od4_s0_boxes_c0 ++ pcp132_od4_s0_boxes_c1 ++ pcp132_od4_s0_boxes_c2
private theorem pcp132_od4_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp132_pPos pcp132_pNeg pcp132_pPosCol pcp132_pNegCol
      4096 4108 10845 10860 8000 4 48 1 6144 128
      557 64 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp132_pPos pcp132_pNeg pcp132_pPosCol pcp132_pNegCol
      4096 4108 10845 10860 8000 4 48 1 6144 128
      40 8 (pcp132_od4_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_59 <|
  hr
private theorem pcp132_od4_s0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp132_pPos pcp132_pNeg pcp132_pPosCol pcp132_pNegCol
      4096 4108 10845 10860 8000 4 48 1 6144 128
      1437 64 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp132_pPos pcp132_pNeg pcp132_pPosCol pcp132_pNegCol
      4096 4108 10845 10860 8000 4 48 1 6144 128
      557 64 (pcp132_od4_s0_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_119 <|
  hr
private theorem pcp132_od4_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp132_pPos pcp132_pNeg pcp132_pPosCol pcp132_pNegCol
      4096 4108 10845 10860 8000 4 48 1 6144 128
      1437 64 pcp132_od4_s0_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_139 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_140 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_141 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_142 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_143 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_144 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od4_s0_145 <|
  checkOddSegFast_nil (by decide)
theorem pcp132_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp132_pPos pcp132_pNeg pcp132_pPosCol pcp132_pNegCol
      4096 4108 10845 10860 8000 4 48 1 6144 128
      40 8 pcp132_od4_s0_boxes = true :=
  pcp132_od4_s0_ok_s0 <|
  pcp132_od4_s0_ok_s1 <|
  pcp132_od4_s0_ok_last

theorem pcp132_od4_s0 :
    OnRect 4096 4108 10845 10860 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp132_alpha 48 1 4
        40 8 6144 128) :=
  pcp132_oddSeg 4 40 8 (by decide) 6144 128 (by decide)
    pcp132_od4_s0_boxes rfl pcp132_od4_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
