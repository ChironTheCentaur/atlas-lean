/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP123Core

/-!
# Parent Odd Continuum Chunk 8 for `[103/200,129/250]x[2201/1600,4407/3200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp123_od8_s0_0 :
    pcp123_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_1 :
    pcp123_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_2 :
    pcp123_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_3 :
    pcp123_odBoxOk 8
      ⟨75, 76, 8, 39, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_4 :
    pcp123_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_5 :
    pcp123_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_6 :
    pcp123_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_7 :
    pcp123_odBoxOk 8
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_8 :
    pcp123_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_9 :
    pcp123_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_10 :
    pcp123_odBoxOk 8
      ⟨316, 317, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_11 :
    pcp123_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_12 :
    pcp123_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_13 :
    pcp123_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_14 :
    pcp123_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_15 :
    pcp123_odBoxOk 8
      ⟨321, 322, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_16 :
    pcp123_odBoxOk 8
      ⟨322, 323, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_17 :
    pcp123_odBoxOk 8
      ⟨323, 324, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_18 :
    pcp123_odBoxOk 8
      ⟨324, 325, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_19 :
    pcp123_odBoxOk 8
      ⟨325, 326, 32, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_20 :
    pcp123_odBoxOk 8
      ⟨326, 327, 32, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_21 :
    pcp123_odBoxOk 8
      ⟨327, 328, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_22 :
    pcp123_odBoxOk 8
      ⟨328, 329, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_23 :
    pcp123_odBoxOk 8
      ⟨329, 330, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_24 :
    pcp123_odBoxOk 8
      ⟨330, 331, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_25 :
    pcp123_odBoxOk 8
      ⟨331, 332, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_26 :
    pcp123_odBoxOk 8
      ⟨332, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_27 :
    pcp123_odBoxOk 8
      ⟨333, 334, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_28 :
    pcp123_odBoxOk 8
      ⟨334, 335, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_29 :
    pcp123_odBoxOk 8
      ⟨335, 337, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_30 :
    pcp123_odBoxOk 8
      ⟨337, 339, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_31 :
    pcp123_odBoxOk 8
      ⟨339, 341, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_32 :
    pcp123_odBoxOk 8
      ⟨341, 343, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_33 :
    pcp123_odBoxOk 8
      ⟨343, 345, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_34 :
    pcp123_odBoxOk 8
      ⟨345, 347, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_35 :
    pcp123_odBoxOk 8
      ⟨347, 349, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_36 :
    pcp123_odBoxOk 8
      ⟨349, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_37 :
    pcp123_odBoxOk 8
      ⟨351, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_38 :
    pcp123_odBoxOk 8
      ⟨353, 355, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_39 :
    pcp123_odBoxOk 8
      ⟨355, 357, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_40 :
    pcp123_odBoxOk 8
      ⟨357, 361, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_41 :
    pcp123_odBoxOk 8
      ⟨361, 365, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_42 :
    pcp123_odBoxOk 8
      ⟨365, 369, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_43 :
    pcp123_odBoxOk 8
      ⟨369, 373, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_44 :
    pcp123_odBoxOk 8
      ⟨373, 377, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_45 :
    pcp123_odBoxOk 8
      ⟨377, 381, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_46 :
    pcp123_odBoxOk 8
      ⟨381, 385, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_47 :
    pcp123_odBoxOk 8
      ⟨385, 389, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_48 :
    pcp123_odBoxOk 8
      ⟨389, 393, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_49 :
    pcp123_odBoxOk 8
      ⟨393, 397, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_50 :
    pcp123_odBoxOk 8
      ⟨397, 401, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_51 :
    pcp123_odBoxOk 8
      ⟨401, 405, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_52 :
    pcp123_odBoxOk 8
      ⟨405, 409, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_53 :
    pcp123_odBoxOk 8
      ⟨409, 413, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_54 :
    pcp123_odBoxOk 8
      ⟨413, 417, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_55 :
    pcp123_odBoxOk 8
      ⟨417, 421, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_56 :
    pcp123_odBoxOk 8
      ⟨421, 425, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_57 :
    pcp123_odBoxOk 8
      ⟨425, 429, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_58 :
    pcp123_odBoxOk 8
      ⟨429, 437, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_59 :
    pcp123_odBoxOk 8
      ⟨437, 445, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_60 :
    pcp123_odBoxOk 8
      ⟨445, 453, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_61 :
    pcp123_odBoxOk 8
      ⟨453, 461, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_62 :
    pcp123_odBoxOk 8
      ⟨461, 469, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_63 :
    pcp123_odBoxOk 8
      ⟨469, 477, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_64 :
    pcp123_odBoxOk 8
      ⟨477, 485, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_65 :
    pcp123_odBoxOk 8
      ⟨485, 493, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_66 :
    pcp123_odBoxOk 8
      ⟨493, 501, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_67 :
    pcp123_odBoxOk 8
      ⟨501, 509, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_68 :
    pcp123_odBoxOk 8
      ⟨509, 517, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_69 :
    pcp123_odBoxOk 8
      ⟨517, 525, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_70 :
    pcp123_odBoxOk 8
      ⟨525, 533, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_71 :
    pcp123_odBoxOk 8
      ⟨533, 541, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_72 :
    pcp123_odBoxOk 8
      ⟨541, 549, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_73 :
    pcp123_odBoxOk 8
      ⟨549, 557, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_74 :
    pcp123_odBoxOk 8
      ⟨557, 565, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_75 :
    pcp123_odBoxOk 8
      ⟨565, 581, 32, 31, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_76 :
    pcp123_odBoxOk 8
      ⟨581, 597, 32, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_77 :
    pcp123_odBoxOk 8
      ⟨597, 613, 32, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_78 :
    pcp123_odBoxOk 8
      ⟨613, 629, 32, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_79 :
    pcp123_odBoxOk 8
      ⟨629, 645, 32, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_80 :
    pcp123_odBoxOk 8
      ⟨645, 661, 32, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_81 :
    pcp123_odBoxOk 8
      ⟨661, 677, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_82 :
    pcp123_odBoxOk 8
      ⟨677, 693, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_83 :
    pcp123_odBoxOk 8
      ⟨693, 709, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_84 :
    pcp123_odBoxOk 8
      ⟨709, 725, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_85 :
    pcp123_odBoxOk 8
      ⟨725, 741, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_86 :
    pcp123_odBoxOk 8
      ⟨741, 757, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_87 :
    pcp123_odBoxOk 8
      ⟨757, 773, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_88 :
    pcp123_odBoxOk 8
      ⟨773, 789, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_89 :
    pcp123_odBoxOk 8
      ⟨789, 805, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_90 :
    pcp123_odBoxOk 8
      ⟨805, 821, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_91 :
    pcp123_odBoxOk 8
      ⟨821, 853, 32, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_92 :
    pcp123_odBoxOk 8
      ⟨853, 885, 32, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_93 :
    pcp123_odBoxOk 8
      ⟨885, 917, 32, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_94 :
    pcp123_odBoxOk 8
      ⟨917, 949, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_95 :
    pcp123_odBoxOk 8
      ⟨949, 981, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_96 :
    pcp123_odBoxOk 8
      ⟨981, 1013, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_97 :
    pcp123_odBoxOk 8
      ⟨1013, 1045, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_98 :
    pcp123_odBoxOk 8
      ⟨1045, 1077, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_99 :
    pcp123_odBoxOk 8
      ⟨1077, 1109, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_100 :
    pcp123_odBoxOk 8
      ⟨1109, 1141, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_101 :
    pcp123_odBoxOk 8
      ⟨1141, 1173, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_102 :
    pcp123_odBoxOk 8
      ⟨1173, 1205, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_103 :
    pcp123_odBoxOk 8
      ⟨1205, 1237, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_104 :
    pcp123_odBoxOk 8
      ⟨1237, 1269, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_105 :
    pcp123_odBoxOk 8
      ⟨1269, 1301, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_106 :
    pcp123_odBoxOk 8
      ⟨1301, 1333, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_107 :
    pcp123_odBoxOk 8
      ⟨1333, 1397, 32, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_108 :
    pcp123_odBoxOk 8
      ⟨1397, 1461, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_109 :
    pcp123_odBoxOk 8
      ⟨2922, 2997, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od8_s0_110 :
    pcp123_odBoxOk 8
      ⟨2997, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp123_od8_s0_boxes_c0 : List OddFastBox :=
  [⟨72, 73, 8, 39, 8, 1, true⟩, ⟨73, 74, 8, 39, 8, 1, true⟩, ⟨74, 75, 8, 39, 9, 1, true⟩,
   ⟨75, 76, 8, 39, 11, 1, true⟩, ⟨152, 153, 16, 39, 8, 1, false⟩, ⟨153, 154, 16, 39, 8, 1, false⟩,
   ⟨154, 155, 16, 39, 8, 1, false⟩, ⟨155, 156, 16, 39, 8, 1, false⟩,
   ⟨156, 157, 16, 39, 9, 1, false⟩, ⟨157, 158, 16, 39, 10, 1, false⟩,
   ⟨316, 317, 32, 39, 8, 1, false⟩, ⟨317, 318, 32, 39, 9, 1, false⟩,
   ⟨318, 319, 32, 39, 9, 1, false⟩, ⟨319, 320, 32, 39, 9, 1, false⟩,
   ⟨320, 321, 32, 38, 9, 1, false⟩, ⟨321, 322, 32, 38, 10, 1, false⟩,
   ⟨322, 323, 32, 38, 10, 1, false⟩, ⟨323, 324, 32, 38, 11, 1, false⟩,
   ⟨324, 325, 32, 38, 12, 1, false⟩, ⟨325, 326, 32, 38, 13, 1, false⟩,
   ⟨326, 327, 32, 38, 13, 1, false⟩, ⟨327, 328, 32, 38, 11, 1, false⟩,
   ⟨328, 329, 32, 38, 11, 1, false⟩, ⟨329, 330, 32, 38, 10, 1, false⟩,
   ⟨330, 331, 32, 38, 9, 1, false⟩, ⟨331, 332, 32, 38, 9, 1, false⟩,
   ⟨332, 333, 32, 38, 9, 1, false⟩, ⟨333, 334, 32, 38, 9, 1, false⟩,
   ⟨334, 335, 32, 38, 8, 1, false⟩, ⟨335, 337, 32, 38, 12, 1, false⟩,
   ⟨337, 339, 32, 38, 9, 1, false⟩, ⟨339, 341, 32, 38, 9, 1, false⟩,
   ⟨341, 343, 32, 38, 8, 1, false⟩, ⟨343, 345, 32, 38, 8, 1, false⟩,
   ⟨345, 347, 32, 38, 8, 1, false⟩, ⟨347, 349, 32, 38, 7, 1, false⟩,
   ⟨349, 351, 32, 38, 7, 1, false⟩, ⟨351, 353, 32, 38, 7, 1, false⟩,
   ⟨353, 355, 32, 37, 7, 1, false⟩, ⟨355, 357, 32, 37, 7, 1, false⟩,
   ⟨357, 361, 32, 37, 10, 1, false⟩, ⟨361, 365, 32, 37, 8, 1, false⟩,
   ⟨365, 369, 32, 37, 8, 1, false⟩, ⟨369, 373, 32, 37, 7, 1, false⟩,
   ⟨373, 377, 32, 37, 7, 1, false⟩, ⟨377, 381, 32, 37, 7, 1, false⟩,
   ⟨381, 385, 32, 37, 7, 1, false⟩, ⟨385, 389, 32, 36, 7, 1, false⟩,
   ⟨389, 393, 32, 36, 7, 1, false⟩, ⟨393, 397, 32, 36, 7, 1, false⟩,
   ⟨397, 401, 32, 36, 6, 1, false⟩, ⟨401, 405, 32, 36, 6, 1, false⟩,
   ⟨405, 409, 32, 36, 6, 1, false⟩, ⟨409, 413, 32, 36, 6, 1, false⟩,
   ⟨413, 417, 32, 36, 6, 1, false⟩, ⟨417, 421, 32, 35, 6, 1, false⟩,
   ⟨421, 425, 32, 35, 6, 1, false⟩, ⟨425, 429, 32, 35, 6, 1, false⟩,
   ⟨429, 437, 32, 35, 9, 1, false⟩, ⟨437, 445, 32, 35, 7, 1, false⟩]
def pcp123_od8_s0_boxes_c1 : List OddFastBox :=
  [⟨445, 453, 32, 35, 7, 1, false⟩, ⟨453, 461, 32, 34, 7, 1, false⟩,
   ⟨461, 469, 32, 34, 6, 1, false⟩, ⟨469, 477, 32, 34, 6, 1, false⟩,
   ⟨477, 485, 32, 34, 6, 1, false⟩, ⟨485, 493, 32, 33, 6, 1, false⟩,
   ⟨493, 501, 32, 33, 6, 1, false⟩, ⟨501, 509, 32, 33, 5, 1, false⟩,
   ⟨509, 517, 32, 33, 5, 1, false⟩, ⟨517, 525, 32, 32, 5, 1, false⟩,
   ⟨525, 533, 32, 32, 5, 1, false⟩, ⟨533, 541, 32, 32, 5, 1, false⟩,
   ⟨541, 549, 32, 32, 5, 1, false⟩, ⟨549, 557, 32, 31, 5, 1, false⟩,
   ⟨557, 565, 32, 31, 5, 1, false⟩, ⟨565, 581, 32, 31, 8, 1, false⟩,
   ⟨581, 597, 32, 30, 6, 1, false⟩, ⟨597, 613, 32, 30, 6, 1, false⟩,
   ⟨613, 629, 32, 29, 6, 1, false⟩, ⟨629, 645, 32, 29, 5, 1, false⟩,
   ⟨645, 661, 32, 28, 5, 1, false⟩, ⟨661, 677, 32, 28, 6, 0, false⟩,
   ⟨677, 693, 32, 27, 6, 0, false⟩, ⟨693, 709, 32, 27, 5, 0, false⟩,
   ⟨709, 725, 32, 26, 5, 0, false⟩, ⟨725, 741, 32, 26, 5, 0, false⟩,
   ⟨741, 757, 32, 25, 5, 0, false⟩, ⟨757, 773, 32, 25, 5, 0, false⟩,
   ⟨773, 789, 32, 24, 5, 0, false⟩, ⟨789, 805, 32, 24, 5, 0, false⟩,
   ⟨805, 821, 32, 23, 4, 0, false⟩, ⟨821, 853, 32, 23, 7, 1, false⟩,
   ⟨853, 885, 32, 22, 7, 0, false⟩, ⟨885, 917, 32, 21, 6, 0, false⟩,
   ⟨917, 949, 32, 20, 5, 0, false⟩, ⟨949, 981, 32, 19, 5, 0, false⟩,
   ⟨981, 1013, 32, 18, 5, 0, false⟩, ⟨1013, 1045, 32, 17, 5, 0, false⟩,
   ⟨1045, 1077, 32, 16, 5, 0, false⟩, ⟨1077, 1109, 32, 15, 5, 0, false⟩,
   ⟨1109, 1141, 32, 14, 5, 0, false⟩, ⟨1141, 1173, 32, 13, 4, 0, false⟩,
   ⟨1173, 1205, 32, 12, 4, 0, false⟩, ⟨1205, 1237, 32, 11, 4, 0, false⟩,
   ⟨1237, 1269, 32, 10, 4, 0, false⟩, ⟨1269, 1301, 32, 9, 4, 0, false⟩,
   ⟨1301, 1333, 32, 8, 4, 0, false⟩, ⟨1333, 1397, 32, 7, 7, 0, false⟩,
   ⟨1397, 1461, 32, 5, 5, 0, false⟩, ⟨2922, 2997, 64, 3, 3, 0, false⟩,
   ⟨2997, 3072, 64, 2, 2, 0, false⟩]
def pcp123_od8_s0_boxes : List OddFastBox :=
  pcp123_od8_s0_boxes_c0 ++ pcp123_od8_s0_boxes_c1
private theorem pcp123_od8_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 8 48 1 3072 64
      445 32 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 8 48 1 3072 64
      72 8 (pcp123_od8_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_59 <|
  hr
private theorem pcp123_od8_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 8 48 1 3072 64
      445 32 pcp123_od8_s0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od8_s0_110 <|
  checkOddSegFast_nil (by decide)
theorem pcp123_od8_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 8 48 1 3072 64
      72 8 pcp123_od8_s0_boxes = true :=
  pcp123_od8_s0_ok_s0 <|
  pcp123_od8_s0_ok_last

theorem pcp123_od8_s0 :
    OnRect 8240 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 8
        72 8 3072 64) :=
  pcp123_oddSeg 8 72 8 (by decide) 3072 64 (by decide)
    pcp123_od8_s0_boxes rfl pcp123_od8_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
