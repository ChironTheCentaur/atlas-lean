/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP101Core

/-!
# Parent Odd Continuum Chunk 8 for `[64/125,1027/2000]x[33/25,133/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp101_od8_s0_0 :
    pcp101_odBoxOk 8
      ⟨72, 73, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_1 :
    pcp101_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_2 :
    pcp101_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_3 :
    pcp101_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_4 :
    pcp101_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_5 :
    pcp101_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_6 :
    pcp101_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_7 :
    pcp101_odBoxOk 8
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_8 :
    pcp101_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_9 :
    pcp101_odBoxOk 8
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_10 :
    pcp101_odBoxOk 8
      ⟨158, 159, 16, 39, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_11 :
    pcp101_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_12 :
    pcp101_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_13 :
    pcp101_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_14 :
    pcp101_odBoxOk 8
      ⟨321, 322, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_15 :
    pcp101_odBoxOk 8
      ⟨322, 323, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_16 :
    pcp101_odBoxOk 8
      ⟨646, 647, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_17 :
    pcp101_odBoxOk 8
      ⟨647, 648, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_18 :
    pcp101_odBoxOk 8
      ⟨648, 649, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_19 :
    pcp101_odBoxOk 8
      ⟨649, 650, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_20 :
    pcp101_odBoxOk 8
      ⟨650, 651, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_21 :
    pcp101_odBoxOk 8
      ⟨651, 652, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_22 :
    pcp101_odBoxOk 8
      ⟨652, 653, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_23 :
    pcp101_odBoxOk 8
      ⟨653, 654, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_24 :
    pcp101_odBoxOk 8
      ⟨654, 655, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_25 :
    pcp101_odBoxOk 8
      ⟨655, 656, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_26 :
    pcp101_odBoxOk 8
      ⟨328, 329, 32, 38, 13, 2, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_27 :
    pcp101_odBoxOk 8
      ⟨329, 330, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_28 :
    pcp101_odBoxOk 8
      ⟨330, 331, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_29 :
    pcp101_odBoxOk 8
      ⟨331, 332, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_30 :
    pcp101_odBoxOk 8
      ⟨332, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_31 :
    pcp101_odBoxOk 8
      ⟨333, 334, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_32 :
    pcp101_odBoxOk 8
      ⟨334, 335, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_33 :
    pcp101_odBoxOk 8
      ⟨335, 337, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_34 :
    pcp101_odBoxOk 8
      ⟨337, 339, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_35 :
    pcp101_odBoxOk 8
      ⟨339, 341, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_36 :
    pcp101_odBoxOk 8
      ⟨341, 343, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_37 :
    pcp101_odBoxOk 8
      ⟨343, 345, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_38 :
    pcp101_odBoxOk 8
      ⟨345, 347, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_39 :
    pcp101_odBoxOk 8
      ⟨347, 349, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_40 :
    pcp101_odBoxOk 8
      ⟨349, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_41 :
    pcp101_odBoxOk 8
      ⟨351, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_42 :
    pcp101_odBoxOk 8
      ⟨353, 355, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_43 :
    pcp101_odBoxOk 8
      ⟨355, 357, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_44 :
    pcp101_odBoxOk 8
      ⟨357, 361, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_45 :
    pcp101_odBoxOk 8
      ⟨361, 365, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_46 :
    pcp101_odBoxOk 8
      ⟨365, 369, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_47 :
    pcp101_odBoxOk 8
      ⟨369, 373, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_48 :
    pcp101_odBoxOk 8
      ⟨373, 377, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_49 :
    pcp101_odBoxOk 8
      ⟨377, 381, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_50 :
    pcp101_odBoxOk 8
      ⟨381, 385, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_51 :
    pcp101_odBoxOk 8
      ⟨385, 389, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_52 :
    pcp101_odBoxOk 8
      ⟨389, 393, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_53 :
    pcp101_odBoxOk 8
      ⟨393, 397, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_54 :
    pcp101_odBoxOk 8
      ⟨397, 401, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_55 :
    pcp101_odBoxOk 8
      ⟨401, 405, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_56 :
    pcp101_odBoxOk 8
      ⟨405, 409, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_57 :
    pcp101_odBoxOk 8
      ⟨409, 413, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_58 :
    pcp101_odBoxOk 8
      ⟨413, 417, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_59 :
    pcp101_odBoxOk 8
      ⟨417, 421, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_60 :
    pcp101_odBoxOk 8
      ⟨421, 425, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_61 :
    pcp101_odBoxOk 8
      ⟨425, 429, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_62 :
    pcp101_odBoxOk 8
      ⟨429, 433, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_63 :
    pcp101_odBoxOk 8
      ⟨433, 437, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_64 :
    pcp101_odBoxOk 8
      ⟨437, 441, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_65 :
    pcp101_odBoxOk 8
      ⟨441, 445, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_66 :
    pcp101_odBoxOk 8
      ⟨445, 449, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_67 :
    pcp101_odBoxOk 8
      ⟨449, 453, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_68 :
    pcp101_odBoxOk 8
      ⟨453, 457, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_69 :
    pcp101_odBoxOk 8
      ⟨457, 465, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_70 :
    pcp101_odBoxOk 8
      ⟨465, 473, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_71 :
    pcp101_odBoxOk 8
      ⟨473, 481, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_72 :
    pcp101_odBoxOk 8
      ⟨481, 489, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_73 :
    pcp101_odBoxOk 8
      ⟨489, 497, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_74 :
    pcp101_odBoxOk 8
      ⟨497, 505, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_75 :
    pcp101_odBoxOk 8
      ⟨505, 513, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_76 :
    pcp101_odBoxOk 8
      ⟨513, 521, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_77 :
    pcp101_odBoxOk 8
      ⟨521, 529, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_78 :
    pcp101_odBoxOk 8
      ⟨529, 537, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_79 :
    pcp101_odBoxOk 8
      ⟨537, 545, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_80 :
    pcp101_odBoxOk 8
      ⟨545, 553, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_81 :
    pcp101_odBoxOk 8
      ⟨553, 561, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_82 :
    pcp101_odBoxOk 8
      ⟨561, 569, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_83 :
    pcp101_odBoxOk 8
      ⟨569, 585, 32, 31, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_84 :
    pcp101_odBoxOk 8
      ⟨585, 601, 32, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_85 :
    pcp101_odBoxOk 8
      ⟨601, 617, 32, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_86 :
    pcp101_odBoxOk 8
      ⟨617, 633, 32, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_87 :
    pcp101_odBoxOk 8
      ⟨633, 649, 32, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_88 :
    pcp101_odBoxOk 8
      ⟨649, 665, 32, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_89 :
    pcp101_odBoxOk 8
      ⟨665, 681, 32, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_90 :
    pcp101_odBoxOk 8
      ⟨681, 697, 32, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_91 :
    pcp101_odBoxOk 8
      ⟨697, 713, 32, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_92 :
    pcp101_odBoxOk 8
      ⟨713, 729, 32, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_93 :
    pcp101_odBoxOk 8
      ⟨729, 745, 32, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_94 :
    pcp101_odBoxOk 8
      ⟨745, 761, 32, 25, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_95 :
    pcp101_odBoxOk 8
      ⟨761, 793, 32, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_96 :
    pcp101_odBoxOk 8
      ⟨793, 825, 32, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_97 :
    pcp101_odBoxOk 8
      ⟨825, 857, 32, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_98 :
    pcp101_odBoxOk 8
      ⟨857, 889, 32, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_99 :
    pcp101_odBoxOk 8
      ⟨889, 921, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_100 :
    pcp101_odBoxOk 8
      ⟨921, 953, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_101 :
    pcp101_odBoxOk 8
      ⟨953, 985, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_102 :
    pcp101_odBoxOk 8
      ⟨985, 1017, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_103 :
    pcp101_odBoxOk 8
      ⟨1017, 1049, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_104 :
    pcp101_odBoxOk 8
      ⟨1049, 1081, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_105 :
    pcp101_odBoxOk 8
      ⟨1081, 1113, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_106 :
    pcp101_odBoxOk 8
      ⟨1113, 1145, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_107 :
    pcp101_odBoxOk 8
      ⟨1145, 1209, 32, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_108 :
    pcp101_odBoxOk 8
      ⟨1209, 1273, 32, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_109 :
    pcp101_odBoxOk 8
      ⟨1273, 1337, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_110 :
    pcp101_odBoxOk 8
      ⟨1337, 1401, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_111 :
    pcp101_odBoxOk 8
      ⟨1401, 1465, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od8_s0_112 :
    pcp101_odBoxOk 8
      ⟨1465, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp101_od8_s0_boxes_c0 : List OddFastBox :=
  [⟨72, 73, 8, 39, 10, 1, true⟩, ⟨73, 74, 8, 39, 9, 1, true⟩, ⟨74, 75, 8, 39, 9, 1, true⟩,
   ⟨75, 76, 8, 39, 9, 1, true⟩, ⟨152, 153, 16, 39, 8, 1, false⟩, ⟨153, 154, 16, 39, 8, 1, false⟩,
   ⟨154, 155, 16, 39, 8, 1, false⟩, ⟨155, 156, 16, 39, 8, 1, false⟩,
   ⟨156, 157, 16, 39, 9, 1, false⟩, ⟨157, 158, 16, 39, 9, 1, false⟩,
   ⟨158, 159, 16, 39, 12, 1, false⟩, ⟨318, 319, 32, 39, 9, 1, false⟩,
   ⟨319, 320, 32, 39, 9, 1, false⟩, ⟨320, 321, 32, 38, 10, 1, false⟩,
   ⟨321, 322, 32, 38, 10, 1, false⟩, ⟨322, 323, 32, 38, 11, 1, false⟩,
   ⟨646, 647, 64, 38, 10, 1, false⟩, ⟨647, 648, 64, 38, 10, 1, false⟩,
   ⟨648, 649, 64, 38, 11, 1, false⟩, ⟨649, 650, 64, 38, 11, 1, false⟩,
   ⟨650, 651, 64, 38, 11, 1, false⟩, ⟨651, 652, 64, 38, 11, 1, false⟩,
   ⟨652, 653, 64, 38, 11, 1, false⟩, ⟨653, 654, 64, 38, 11, 1, false⟩,
   ⟨654, 655, 64, 38, 11, 1, false⟩, ⟨655, 656, 64, 38, 11, 1, false⟩,
   ⟨328, 329, 32, 38, 13, 2, false⟩, ⟨329, 330, 32, 38, 11, 1, false⟩,
   ⟨330, 331, 32, 38, 10, 1, false⟩, ⟨331, 332, 32, 38, 9, 1, false⟩,
   ⟨332, 333, 32, 38, 9, 1, false⟩, ⟨333, 334, 32, 38, 9, 1, false⟩,
   ⟨334, 335, 32, 38, 9, 1, false⟩, ⟨335, 337, 32, 38, 11, 1, false⟩,
   ⟨337, 339, 32, 38, 9, 1, false⟩, ⟨339, 341, 32, 38, 9, 1, false⟩,
   ⟨341, 343, 32, 38, 8, 1, false⟩, ⟨343, 345, 32, 38, 8, 1, false⟩,
   ⟨345, 347, 32, 38, 8, 1, false⟩, ⟨347, 349, 32, 38, 7, 1, false⟩,
   ⟨349, 351, 32, 38, 7, 1, false⟩, ⟨351, 353, 32, 38, 7, 1, false⟩,
   ⟨353, 355, 32, 37, 7, 1, false⟩, ⟨355, 357, 32, 37, 7, 1, false⟩,
   ⟨357, 361, 32, 37, 9, 1, false⟩, ⟨361, 365, 32, 37, 8, 1, false⟩,
   ⟨365, 369, 32, 37, 8, 1, false⟩, ⟨369, 373, 32, 37, 7, 1, false⟩,
   ⟨373, 377, 32, 37, 7, 1, false⟩, ⟨377, 381, 32, 37, 7, 1, false⟩,
   ⟨381, 385, 32, 37, 7, 1, false⟩, ⟨385, 389, 32, 36, 7, 1, false⟩,
   ⟨389, 393, 32, 36, 7, 1, false⟩, ⟨393, 397, 32, 36, 7, 1, false⟩,
   ⟨397, 401, 32, 36, 7, 1, false⟩, ⟨401, 405, 32, 36, 7, 1, false⟩,
   ⟨405, 409, 32, 36, 7, 1, false⟩, ⟨409, 413, 32, 36, 7, 1, false⟩,
   ⟨413, 417, 32, 36, 7, 1, false⟩, ⟨417, 421, 32, 35, 6, 1, false⟩]
def pcp101_od8_s0_boxes_c1 : List OddFastBox :=
  [⟨421, 425, 32, 35, 6, 1, false⟩, ⟨425, 429, 32, 35, 6, 1, false⟩,
   ⟨429, 433, 32, 35, 6, 1, false⟩, ⟨433, 437, 32, 35, 6, 1, false⟩,
   ⟨437, 441, 32, 35, 6, 1, false⟩, ⟨441, 445, 32, 35, 6, 1, false⟩,
   ⟨445, 449, 32, 35, 6, 1, false⟩, ⟨449, 453, 32, 34, 5, 1, false⟩,
   ⟨453, 457, 32, 34, 5, 1, false⟩, ⟨457, 465, 32, 34, 8, 1, false⟩,
   ⟨465, 473, 32, 34, 7, 1, false⟩, ⟨473, 481, 32, 34, 7, 1, false⟩,
   ⟨481, 489, 32, 33, 7, 1, false⟩, ⟨489, 497, 32, 33, 6, 1, false⟩,
   ⟨497, 505, 32, 33, 6, 1, false⟩, ⟨505, 513, 32, 33, 6, 1, false⟩,
   ⟨513, 521, 32, 32, 5, 1, false⟩, ⟨521, 529, 32, 32, 5, 1, false⟩,
   ⟨529, 537, 32, 32, 5, 1, false⟩, ⟨537, 545, 32, 32, 5, 1, false⟩,
   ⟨545, 553, 32, 31, 5, 1, false⟩, ⟨553, 561, 32, 31, 5, 1, false⟩,
   ⟨561, 569, 32, 31, 5, 1, false⟩, ⟨569, 585, 32, 31, 9, 1, false⟩,
   ⟨585, 601, 32, 30, 7, 1, false⟩, ⟨601, 617, 32, 30, 6, 1, false⟩,
   ⟨617, 633, 32, 29, 5, 1, false⟩, ⟨633, 649, 32, 29, 5, 1, false⟩,
   ⟨649, 665, 32, 28, 5, 1, false⟩, ⟨665, 681, 32, 28, 5, 1, false⟩,
   ⟨681, 697, 32, 27, 5, 1, false⟩, ⟨697, 713, 32, 27, 5, 1, false⟩,
   ⟨713, 729, 32, 26, 5, 1, false⟩, ⟨729, 745, 32, 26, 5, 1, false⟩,
   ⟨745, 761, 32, 25, 4, 1, false⟩, ⟨761, 793, 32, 25, 7, 1, false⟩,
   ⟨793, 825, 32, 24, 6, 1, false⟩, ⟨825, 857, 32, 23, 5, 1, false⟩,
   ⟨857, 889, 32, 22, 7, 0, false⟩, ⟨889, 921, 32, 21, 5, 0, false⟩,
   ⟨921, 953, 32, 20, 5, 0, false⟩, ⟨953, 985, 32, 19, 5, 0, false⟩,
   ⟨985, 1017, 32, 18, 5, 0, false⟩, ⟨1017, 1049, 32, 17, 5, 0, false⟩,
   ⟨1049, 1081, 32, 16, 4, 0, false⟩, ⟨1081, 1113, 32, 15, 4, 0, false⟩,
   ⟨1113, 1145, 32, 14, 4, 0, false⟩, ⟨1145, 1209, 32, 13, 6, 1, false⟩,
   ⟨1209, 1273, 32, 11, 6, 0, false⟩, ⟨1273, 1337, 32, 9, 5, 0, false⟩,
   ⟨1337, 1401, 32, 7, 5, 0, false⟩, ⟨1401, 1465, 32, 5, 4, 0, false⟩,
   ⟨1465, 1536, 32, 3, 3, 0, false⟩]
def pcp101_od8_s0_boxes : List OddFastBox :=
  pcp101_od8_s0_boxes_c0 ++ pcp101_od8_s0_boxes_c1
private theorem pcp101_od8_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp101_pPos pcp101_pNeg pcp101_pPosCol pcp101_pNegCol
      1024 1027 2640 2660 2000 8 48 1 1536 32
      421 32 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp101_pPos pcp101_pNeg pcp101_pPosCol pcp101_pNegCol
      1024 1027 2640 2660 2000 8 48 1 1536 32
      72 8 (pcp101_od8_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_59 <|
  hr
private theorem pcp101_od8_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp101_pPos pcp101_pNeg pcp101_pPosCol pcp101_pNegCol
      1024 1027 2640 2660 2000 8 48 1 1536 32
      421 32 pcp101_od8_s0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od8_s0_112 <|
  checkOddSegFast_nil (by decide)
theorem pcp101_od8_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp101_pPos pcp101_pNeg pcp101_pPosCol pcp101_pNegCol
      1024 1027 2640 2660 2000 8 48 1 1536 32
      72 8 pcp101_od8_s0_boxes = true :=
  pcp101_od8_s0_ok_s0 <|
  pcp101_od8_s0_ok_last

theorem pcp101_od8_s0 :
    OnRect 1024 1027 2640 2660 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp101_alpha 48 1 8
        72 8 1536 32) :=
  pcp101_oddSeg 8 72 8 (by decide) 1536 32 (by decide)
    pcp101_od8_s0_boxes rfl pcp101_od8_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
