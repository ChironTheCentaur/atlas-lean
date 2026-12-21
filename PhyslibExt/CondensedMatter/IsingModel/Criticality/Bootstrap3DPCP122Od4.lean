/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP122Core

/-!
# Parent Odd Continuum Chunk 4 for `[64/125,1027/2000]x[1071/800,537/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp122_od4_s0_0 :
    pcp122_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 4, true⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_1 :
    pcp122_odBoxOk 4
      ⟨41, 42, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_2 :
    pcp122_odBoxOk 4
      ⟨42, 43, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_3 :
    pcp122_odBoxOk 4
      ⟨43, 44, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_4 :
    pcp122_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_5 :
    pcp122_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_6 :
    pcp122_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_7 :
    pcp122_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_8 :
    pcp122_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_9 :
    pcp122_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_10 :
    pcp122_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_11 :
    pcp122_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_12 :
    pcp122_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_13 :
    pcp122_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_14 :
    pcp122_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_15 :
    pcp122_odBoxOk 4
      ⟨192, 193, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_16 :
    pcp122_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_17 :
    pcp122_odBoxOk 4
      ⟨387, 388, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_18 :
    pcp122_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_19 :
    pcp122_odBoxOk 4
      ⟨389, 390, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_20 :
    pcp122_odBoxOk 4
      ⟨390, 391, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_21 :
    pcp122_odBoxOk 4
      ⟨391, 392, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_22 :
    pcp122_odBoxOk 4
      ⟨392, 393, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_23 :
    pcp122_odBoxOk 4
      ⟨393, 395, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_24 :
    pcp122_odBoxOk 4
      ⟨395, 397, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_25 :
    pcp122_odBoxOk 4
      ⟨397, 399, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_26 :
    pcp122_odBoxOk 4
      ⟨399, 401, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_27 :
    pcp122_odBoxOk 4
      ⟨401, 403, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_28 :
    pcp122_odBoxOk 4
      ⟨403, 407, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_29 :
    pcp122_odBoxOk 4
      ⟨407, 411, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_30 :
    pcp122_odBoxOk 4
      ⟨411, 415, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_31 :
    pcp122_odBoxOk 4
      ⟨415, 419, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_32 :
    pcp122_odBoxOk 4
      ⟨419, 423, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_33 :
    pcp122_odBoxOk 4
      ⟨423, 427, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_34 :
    pcp122_odBoxOk 4
      ⟨427, 431, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_35 :
    pcp122_odBoxOk 4
      ⟨431, 435, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_36 :
    pcp122_odBoxOk 4
      ⟨435, 443, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_37 :
    pcp122_odBoxOk 4
      ⟨443, 451, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_38 :
    pcp122_odBoxOk 4
      ⟨451, 459, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_39 :
    pcp122_odBoxOk 4
      ⟨459, 467, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_40 :
    pcp122_odBoxOk 4
      ⟨467, 475, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_41 :
    pcp122_odBoxOk 4
      ⟨475, 483, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_42 :
    pcp122_odBoxOk 4
      ⟨483, 491, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_43 :
    pcp122_odBoxOk 4
      ⟨491, 499, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_44 :
    pcp122_odBoxOk 4
      ⟨499, 507, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_45 :
    pcp122_odBoxOk 4
      ⟨507, 515, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_46 :
    pcp122_odBoxOk 4
      ⟨515, 523, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_47 :
    pcp122_odBoxOk 4
      ⟨523, 531, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_48 :
    pcp122_odBoxOk 4
      ⟨531, 539, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_49 :
    pcp122_odBoxOk 4
      ⟨539, 547, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_50 :
    pcp122_odBoxOk 4
      ⟨547, 555, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_51 :
    pcp122_odBoxOk 4
      ⟨555, 563, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_52 :
    pcp122_odBoxOk 4
      ⟨563, 571, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_53 :
    pcp122_odBoxOk 4
      ⟨571, 579, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_54 :
    pcp122_odBoxOk 4
      ⟨579, 587, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_55 :
    pcp122_odBoxOk 4
      ⟨587, 595, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_56 :
    pcp122_odBoxOk 4
      ⟨595, 603, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_57 :
    pcp122_odBoxOk 4
      ⟨603, 611, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_58 :
    pcp122_odBoxOk 4
      ⟨611, 619, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_59 :
    pcp122_odBoxOk 4
      ⟨619, 627, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_60 :
    pcp122_odBoxOk 4
      ⟨627, 635, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_61 :
    pcp122_odBoxOk 4
      ⟨635, 643, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_62 :
    pcp122_odBoxOk 4
      ⟨643, 651, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_63 :
    pcp122_odBoxOk 4
      ⟨651, 659, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_64 :
    pcp122_odBoxOk 4
      ⟨659, 667, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_65 :
    pcp122_odBoxOk 4
      ⟨667, 675, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_66 :
    pcp122_odBoxOk 4
      ⟨675, 683, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_67 :
    pcp122_odBoxOk 4
      ⟨683, 691, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_68 :
    pcp122_odBoxOk 4
      ⟨691, 699, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_69 :
    pcp122_odBoxOk 4
      ⟨699, 707, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_70 :
    pcp122_odBoxOk 4
      ⟨707, 715, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_71 :
    pcp122_odBoxOk 4
      ⟨715, 723, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_72 :
    pcp122_odBoxOk 4
      ⟨723, 731, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_73 :
    pcp122_odBoxOk 4
      ⟨731, 739, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_74 :
    pcp122_odBoxOk 4
      ⟨739, 747, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_75 :
    pcp122_odBoxOk 4
      ⟨747, 763, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_76 :
    pcp122_odBoxOk 4
      ⟨763, 779, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_77 :
    pcp122_odBoxOk 4
      ⟨779, 795, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_78 :
    pcp122_odBoxOk 4
      ⟨795, 811, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_79 :
    pcp122_odBoxOk 4
      ⟨811, 827, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_80 :
    pcp122_odBoxOk 4
      ⟨827, 843, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_81 :
    pcp122_odBoxOk 4
      ⟨843, 859, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_82 :
    pcp122_odBoxOk 4
      ⟨859, 875, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_83 :
    pcp122_odBoxOk 4
      ⟨875, 891, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_84 :
    pcp122_odBoxOk 4
      ⟨891, 907, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_85 :
    pcp122_odBoxOk 4
      ⟨907, 923, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_86 :
    pcp122_odBoxOk 4
      ⟨923, 939, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_87 :
    pcp122_odBoxOk 4
      ⟨939, 955, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_88 :
    pcp122_odBoxOk 4
      ⟨955, 987, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_89 :
    pcp122_odBoxOk 4
      ⟨987, 1019, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_90 :
    pcp122_odBoxOk 4
      ⟨1019, 1051, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_91 :
    pcp122_odBoxOk 4
      ⟨1051, 1083, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_92 :
    pcp122_odBoxOk 4
      ⟨1083, 1115, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_93 :
    pcp122_odBoxOk 4
      ⟨1115, 1147, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_94 :
    pcp122_odBoxOk 4
      ⟨1147, 1179, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_95 :
    pcp122_odBoxOk 4
      ⟨1179, 1211, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_96 :
    pcp122_odBoxOk 4
      ⟨1211, 1243, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_97 :
    pcp122_odBoxOk 4
      ⟨1243, 1275, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_98 :
    pcp122_odBoxOk 4
      ⟨1275, 1307, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_99 :
    pcp122_odBoxOk 4
      ⟨1307, 1371, 64, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_100 :
    pcp122_odBoxOk 4
      ⟨1371, 1435, 64, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_101 :
    pcp122_odBoxOk 4
      ⟨1435, 1499, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_102 :
    pcp122_odBoxOk 4
      ⟨1499, 1563, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_103 :
    pcp122_odBoxOk 4
      ⟨1563, 1627, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_104 :
    pcp122_odBoxOk 4
      ⟨1627, 1691, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_105 :
    pcp122_odBoxOk 4
      ⟨1691, 1755, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_106 :
    pcp122_odBoxOk 4
      ⟨1755, 1819, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_107 :
    pcp122_odBoxOk 4
      ⟨1819, 1883, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_108 :
    pcp122_odBoxOk 4
      ⟨1883, 1947, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_109 :
    pcp122_odBoxOk 4
      ⟨1947, 2011, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_110 :
    pcp122_odBoxOk 4
      ⟨2011, 2139, 64, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_111 :
    pcp122_odBoxOk 4
      ⟨2139, 2267, 64, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_112 :
    pcp122_odBoxOk 4
      ⟨2267, 2395, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_113 :
    pcp122_odBoxOk 4
      ⟨2395, 2523, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_114 :
    pcp122_odBoxOk 4
      ⟨2523, 2651, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_115 :
    pcp122_odBoxOk 4
      ⟨2651, 2779, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_116 :
    pcp122_odBoxOk 4
      ⟨2779, 2907, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od4_s0_117 :
    pcp122_odBoxOk 4
      ⟨2907, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp122_od4_s0_boxes_c0 : List OddFastBox :=
  [⟨40, 41, 8, 43, 11, 4, true⟩, ⟨41, 42, 8, 43, 10, 1, true⟩, ⟨42, 43, 8, 43, 10, 1, true⟩,
   ⟨43, 44, 8, 43, 11, 1, true⟩, ⟨88, 89, 16, 43, 9, 1, false⟩, ⟨89, 90, 16, 43, 9, 1, false⟩,
   ⟨90, 91, 16, 43, 10, 1, false⟩, ⟨91, 92, 16, 43, 10, 1, false⟩, ⟨92, 93, 16, 43, 11, 1, false⟩,
   ⟨186, 187, 32, 43, 9, 1, false⟩, ⟨187, 188, 32, 43, 10, 1, false⟩,
   ⟨188, 189, 32, 43, 10, 1, false⟩, ⟨189, 190, 32, 43, 11, 1, false⟩,
   ⟨190, 191, 32, 43, 11, 1, false⟩, ⟨191, 192, 32, 43, 12, 1, false⟩,
   ⟨192, 193, 32, 42, 13, 1, false⟩, ⟨386, 387, 64, 42, 12, 1, false⟩,
   ⟨387, 388, 64, 42, 12, 1, false⟩, ⟨388, 389, 64, 42, 12, 1, false⟩,
   ⟨389, 390, 64, 42, 12, 1, false⟩, ⟨390, 391, 64, 42, 12, 1, false⟩,
   ⟨391, 392, 64, 42, 12, 1, false⟩, ⟨392, 393, 64, 42, 12, 1, false⟩,
   ⟨393, 395, 64, 42, 13, 1, false⟩, ⟨395, 397, 64, 42, 12, 1, false⟩,
   ⟨397, 399, 64, 42, 11, 1, false⟩, ⟨399, 401, 64, 42, 10, 1, false⟩,
   ⟨401, 403, 64, 42, 10, 1, false⟩, ⟨403, 407, 64, 42, 12, 1, false⟩,
   ⟨407, 411, 64, 42, 10, 1, false⟩, ⟨411, 415, 64, 42, 9, 1, false⟩,
   ⟨415, 419, 64, 42, 9, 1, false⟩, ⟨419, 423, 64, 42, 9, 1, false⟩,
   ⟨423, 427, 64, 42, 9, 1, false⟩, ⟨427, 431, 64, 42, 8, 1, false⟩,
   ⟨431, 435, 64, 42, 8, 1, false⟩, ⟨435, 443, 64, 42, 10, 1, false⟩,
   ⟨443, 451, 64, 42, 9, 1, false⟩, ⟨451, 459, 64, 41, 8, 1, false⟩,
   ⟨459, 467, 64, 41, 8, 1, false⟩, ⟨467, 475, 64, 41, 8, 1, false⟩,
   ⟨475, 483, 64, 41, 7, 1, false⟩, ⟨483, 491, 64, 41, 7, 1, false⟩,
   ⟨491, 499, 64, 41, 7, 1, false⟩, ⟨499, 507, 64, 41, 7, 1, false⟩,
   ⟨507, 515, 64, 41, 7, 1, false⟩, ⟨515, 523, 64, 40, 7, 1, false⟩,
   ⟨523, 531, 64, 40, 7, 1, false⟩, ⟨531, 539, 64, 40, 7, 1, false⟩,
   ⟨539, 547, 64, 40, 7, 1, false⟩, ⟨547, 555, 64, 40, 7, 1, false⟩,
   ⟨555, 563, 64, 40, 7, 1, false⟩, ⟨563, 571, 64, 40, 7, 1, false⟩,
   ⟨571, 579, 64, 40, 7, 1, false⟩, ⟨579, 587, 64, 39, 7, 1, false⟩,
   ⟨587, 595, 64, 39, 7, 1, false⟩, ⟨595, 603, 64, 39, 7, 1, false⟩,
   ⟨603, 611, 64, 39, 7, 1, false⟩, ⟨611, 619, 64, 39, 7, 1, false⟩,
   ⟨619, 627, 64, 39, 7, 1, false⟩]
def pcp122_od4_s0_boxes_c1 : List OddFastBox :=
  [⟨627, 635, 64, 39, 7, 1, false⟩, ⟨635, 643, 64, 39, 7, 1, false⟩,
   ⟨643, 651, 64, 38, 7, 1, false⟩, ⟨651, 659, 64, 38, 7, 1, false⟩,
   ⟨659, 667, 64, 38, 7, 1, false⟩, ⟨667, 675, 64, 38, 6, 1, false⟩,
   ⟨675, 683, 64, 38, 6, 1, false⟩, ⟨683, 691, 64, 38, 6, 1, false⟩,
   ⟨691, 699, 64, 38, 6, 1, false⟩, ⟨699, 707, 64, 38, 6, 1, false⟩,
   ⟨707, 715, 64, 37, 6, 1, false⟩, ⟨715, 723, 64, 37, 6, 1, false⟩,
   ⟨723, 731, 64, 37, 6, 1, false⟩, ⟨731, 739, 64, 37, 6, 1, false⟩,
   ⟨739, 747, 64, 37, 6, 1, false⟩, ⟨747, 763, 64, 37, 9, 1, false⟩,
   ⟨763, 779, 64, 37, 7, 1, false⟩, ⟨779, 795, 64, 36, 7, 1, false⟩,
   ⟨795, 811, 64, 36, 7, 1, false⟩, ⟨811, 827, 64, 36, 6, 1, false⟩,
   ⟨827, 843, 64, 36, 6, 1, false⟩, ⟨843, 859, 64, 35, 5, 1, false⟩,
   ⟨859, 875, 64, 35, 5, 1, false⟩, ⟨875, 891, 64, 35, 5, 1, false⟩,
   ⟨891, 907, 64, 35, 5, 1, false⟩, ⟨907, 923, 64, 34, 5, 1, false⟩,
   ⟨923, 939, 64, 34, 5, 1, false⟩, ⟨939, 955, 64, 34, 5, 1, false⟩,
   ⟨955, 987, 64, 34, 8, 1, false⟩, ⟨987, 1019, 64, 33, 6, 1, false⟩,
   ⟨1019, 1051, 64, 33, 5, 1, false⟩, ⟨1051, 1083, 64, 32, 5, 1, false⟩,
   ⟨1083, 1115, 64, 32, 5, 1, false⟩, ⟨1115, 1147, 64, 31, 5, 1, false⟩,
   ⟨1147, 1179, 64, 31, 5, 1, false⟩, ⟨1179, 1211, 64, 30, 5, 1, false⟩,
   ⟨1211, 1243, 64, 30, 5, 0, false⟩, ⟨1243, 1275, 64, 29, 5, 0, false⟩,
   ⟨1275, 1307, 64, 29, 5, 0, false⟩, ⟨1307, 1371, 64, 28, 7, 1, false⟩,
   ⟨1371, 1435, 64, 27, 5, 1, false⟩, ⟨1435, 1499, 64, 26, 6, 0, false⟩,
   ⟨1499, 1563, 64, 25, 5, 0, false⟩, ⟨1563, 1627, 64, 24, 5, 0, false⟩,
   ⟨1627, 1691, 64, 23, 5, 0, false⟩, ⟨1691, 1755, 64, 22, 5, 0, false⟩,
   ⟨1755, 1819, 64, 21, 4, 0, false⟩, ⟨1819, 1883, 64, 20, 4, 0, false⟩,
   ⟨1883, 1947, 64, 19, 4, 0, false⟩, ⟨1947, 2011, 64, 18, 4, 0, false⟩,
   ⟨2011, 2139, 64, 17, 7, 1, false⟩, ⟨2139, 2267, 64, 15, 6, 0, false⟩,
   ⟨2267, 2395, 64, 13, 5, 0, false⟩, ⟨2395, 2523, 64, 11, 5, 0, false⟩,
   ⟨2523, 2651, 64, 9, 5, 0, false⟩, ⟨2651, 2779, 64, 7, 4, 0, false⟩,
   ⟨2779, 2907, 64, 5, 4, 0, false⟩, ⟨2907, 3072, 64, 3, 3, 0, false⟩]
def pcp122_od4_s0_boxes : List OddFastBox :=
  pcp122_od4_s0_boxes_c0 ++ pcp122_od4_s0_boxes_c1
private theorem pcp122_od4_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp122_pPos pcp122_pNeg pcp122_pPosCol pcp122_pNegCol
      2048 2054 5355 5370 4000 4 48 1 3072 64
      627 64 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp122_pPos pcp122_pNeg pcp122_pPosCol pcp122_pNegCol
      2048 2054 5355 5370 4000 4 48 1 3072 64
      40 8 (pcp122_od4_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_59 <|
  hr
private theorem pcp122_od4_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp122_pPos pcp122_pNeg pcp122_pPosCol pcp122_pNegCol
      2048 2054 5355 5370 4000 4 48 1 3072 64
      627 64 pcp122_od4_s0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od4_s0_117 <|
  checkOddSegFast_nil (by decide)
theorem pcp122_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp122_pPos pcp122_pNeg pcp122_pPosCol pcp122_pNegCol
      2048 2054 5355 5370 4000 4 48 1 3072 64
      40 8 pcp122_od4_s0_boxes = true :=
  pcp122_od4_s0_ok_s0 <|
  pcp122_od4_s0_ok_last

theorem pcp122_od4_s0 :
    OnRect 2048 2054 5355 5370 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp122_alpha 48 1 4
        40 8 3072 64) :=
  pcp122_oddSeg 4 40 8 (by decide) 3072 64 (by decide)
    pcp122_od4_s0_boxes rfl pcp122_od4_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
