/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS100Core

/-!
# Mixed Odd Chunk 4 for `[0.5145,0.515]x[1.368,1.3695]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `sms1_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms1_00_od4_0 :
    sms1_00_odBoxOk 4
      ⟨40, 41, 8, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_1 :
    sms1_00_odBoxOk 4
      ⟨41, 42, 8, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_2 :
    sms1_00_odBoxOk 4
      ⟨42, 43, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_3 :
    sms1_00_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_4 :
    sms1_00_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_5 :
    sms1_00_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_6 :
    sms1_00_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_7 :
    sms1_00_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_8 :
    sms1_00_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_9 :
    sms1_00_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_10 :
    sms1_00_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_11 :
    sms1_00_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_12 :
    sms1_00_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_13 :
    sms1_00_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_14 :
    sms1_00_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_15 :
    sms1_00_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_16 :
    sms1_00_odBoxOk 4
      ⟨192, 193, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_17 :
    sms1_00_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_18 :
    sms1_00_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_19 :
    sms1_00_odBoxOk 4
      ⟨388, 389, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_20 :
    sms1_00_odBoxOk 4
      ⟨389, 390, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_21 :
    sms1_00_odBoxOk 4
      ⟨390, 391, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_22 :
    sms1_00_odBoxOk 4
      ⟨391, 392, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_23 :
    sms1_00_odBoxOk 4
      ⟨392, 393, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_24 :
    sms1_00_odBoxOk 4
      ⟨393, 394, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_25 :
    sms1_00_odBoxOk 4
      ⟨394, 395, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_26 :
    sms1_00_odBoxOk 4
      ⟨395, 397, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_27 :
    sms1_00_odBoxOk 4
      ⟨397, 399, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_28 :
    sms1_00_odBoxOk 4
      ⟨399, 401, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_29 :
    sms1_00_odBoxOk 4
      ⟨401, 403, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_30 :
    sms1_00_odBoxOk 4
      ⟨403, 405, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_31 :
    sms1_00_odBoxOk 4
      ⟨405, 407, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_32 :
    sms1_00_odBoxOk 4
      ⟨407, 411, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_33 :
    sms1_00_odBoxOk 4
      ⟨411, 415, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_34 :
    sms1_00_odBoxOk 4
      ⟨415, 419, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_35 :
    sms1_00_odBoxOk 4
      ⟨419, 423, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_36 :
    sms1_00_odBoxOk 4
      ⟨423, 427, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_37 :
    sms1_00_odBoxOk 4
      ⟨427, 431, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_38 :
    sms1_00_odBoxOk 4
      ⟨431, 435, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_39 :
    sms1_00_odBoxOk 4
      ⟨435, 439, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_40 :
    sms1_00_odBoxOk 4
      ⟨439, 443, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_41 :
    sms1_00_odBoxOk 4
      ⟨443, 447, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_42 :
    sms1_00_odBoxOk 4
      ⟨447, 451, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_43 :
    sms1_00_odBoxOk 4
      ⟨451, 459, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_44 :
    sms1_00_odBoxOk 4
      ⟨459, 467, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_45 :
    sms1_00_odBoxOk 4
      ⟨467, 475, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_46 :
    sms1_00_odBoxOk 4
      ⟨475, 483, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_47 :
    sms1_00_odBoxOk 4
      ⟨483, 491, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_48 :
    sms1_00_odBoxOk 4
      ⟨491, 499, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_49 :
    sms1_00_odBoxOk 4
      ⟨499, 507, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_50 :
    sms1_00_odBoxOk 4
      ⟨507, 515, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_51 :
    sms1_00_odBoxOk 4
      ⟨515, 523, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_52 :
    sms1_00_odBoxOk 4
      ⟨523, 531, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_53 :
    sms1_00_odBoxOk 4
      ⟨531, 539, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_54 :
    sms1_00_odBoxOk 4
      ⟨539, 547, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_55 :
    sms1_00_odBoxOk 4
      ⟨547, 555, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_56 :
    sms1_00_odBoxOk 4
      ⟨555, 563, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_57 :
    sms1_00_odBoxOk 4
      ⟨563, 571, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_58 :
    sms1_00_odBoxOk 4
      ⟨571, 579, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_59 :
    sms1_00_odBoxOk 4
      ⟨579, 587, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_60 :
    sms1_00_odBoxOk 4
      ⟨587, 595, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_61 :
    sms1_00_odBoxOk 4
      ⟨595, 603, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_62 :
    sms1_00_odBoxOk 4
      ⟨603, 611, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_63 :
    sms1_00_odBoxOk 4
      ⟨611, 619, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_64 :
    sms1_00_odBoxOk 4
      ⟨619, 627, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_65 :
    sms1_00_odBoxOk 4
      ⟨627, 635, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_66 :
    sms1_00_odBoxOk 4
      ⟨635, 643, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_67 :
    sms1_00_odBoxOk 4
      ⟨643, 651, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_68 :
    sms1_00_odBoxOk 4
      ⟨651, 659, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_69 :
    sms1_00_odBoxOk 4
      ⟨659, 667, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_70 :
    sms1_00_odBoxOk 4
      ⟨667, 675, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_71 :
    sms1_00_odBoxOk 4
      ⟨675, 683, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_72 :
    sms1_00_odBoxOk 4
      ⟨683, 691, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_73 :
    sms1_00_odBoxOk 4
      ⟨691, 699, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_74 :
    sms1_00_odBoxOk 4
      ⟨699, 707, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_75 :
    sms1_00_odBoxOk 4
      ⟨707, 715, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_76 :
    sms1_00_odBoxOk 4
      ⟨715, 723, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_77 :
    sms1_00_odBoxOk 4
      ⟨723, 731, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_78 :
    sms1_00_odBoxOk 4
      ⟨731, 739, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_79 :
    sms1_00_odBoxOk 4
      ⟨739, 747, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_80 :
    sms1_00_odBoxOk 4
      ⟨747, 755, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_81 :
    sms1_00_odBoxOk 4
      ⟨755, 763, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_82 :
    sms1_00_odBoxOk 4
      ⟨763, 779, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_83 :
    sms1_00_odBoxOk 4
      ⟨779, 795, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_84 :
    sms1_00_odBoxOk 4
      ⟨795, 811, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_85 :
    sms1_00_odBoxOk 4
      ⟨811, 827, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_86 :
    sms1_00_odBoxOk 4
      ⟨827, 843, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_87 :
    sms1_00_odBoxOk 4
      ⟨843, 859, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_88 :
    sms1_00_odBoxOk 4
      ⟨859, 875, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_89 :
    sms1_00_odBoxOk 4
      ⟨875, 891, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_90 :
    sms1_00_odBoxOk 4
      ⟨891, 907, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_91 :
    sms1_00_odBoxOk 4
      ⟨907, 923, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_92 :
    sms1_00_odBoxOk 4
      ⟨923, 939, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_93 :
    sms1_00_odBoxOk 4
      ⟨939, 955, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_94 :
    sms1_00_odBoxOk 4
      ⟨955, 971, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_95 :
    sms1_00_odBoxOk 4
      ⟨971, 987, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_96 :
    sms1_00_odBoxOk 4
      ⟨987, 1019, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_97 :
    sms1_00_odBoxOk 4
      ⟨1019, 1051, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_98 :
    sms1_00_odBoxOk 4
      ⟨1051, 1083, 64, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_99 :
    sms1_00_odBoxOk 4
      ⟨1083, 1115, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_100 :
    sms1_00_odBoxOk 4
      ⟨1115, 1147, 64, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_101 :
    sms1_00_odBoxOk 4
      ⟨1147, 1179, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_102 :
    sms1_00_odBoxOk 4
      ⟨1179, 1211, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_103 :
    sms1_00_odBoxOk 4
      ⟨1211, 1243, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_104 :
    sms1_00_odBoxOk 4
      ⟨1243, 1275, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_105 :
    sms1_00_odBoxOk 4
      ⟨1275, 1307, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_106 :
    sms1_00_odBoxOk 4
      ⟨1307, 1339, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_107 :
    sms1_00_odBoxOk 4
      ⟨1339, 1371, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_108 :
    sms1_00_odBoxOk 4
      ⟨1371, 1403, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_109 :
    sms1_00_odBoxOk 4
      ⟨1403, 1435, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_110 :
    sms1_00_odBoxOk 4
      ⟨1435, 1499, 64, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_111 :
    sms1_00_odBoxOk 4
      ⟨1499, 1563, 64, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_112 :
    sms1_00_odBoxOk 4
      ⟨1563, 1627, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_113 :
    sms1_00_odBoxOk 4
      ⟨1627, 1691, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_114 :
    sms1_00_odBoxOk 4
      ⟨1691, 1755, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_115 :
    sms1_00_odBoxOk 4
      ⟨1755, 1819, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_116 :
    sms1_00_odBoxOk 4
      ⟨1819, 1883, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_117 :
    sms1_00_odBoxOk 4
      ⟨1883, 1947, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_118 :
    sms1_00_odBoxOk 4
      ⟨1947, 2011, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_119 :
    sms1_00_odBoxOk 4
      ⟨2011, 2075, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_120 :
    sms1_00_odBoxOk 4
      ⟨2075, 2139, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_121 :
    sms1_00_odBoxOk 4
      ⟨2139, 2203, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_122 :
    sms1_00_odBoxOk 4
      ⟨2203, 2267, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_123 :
    sms1_00_odBoxOk 4
      ⟨2267, 2331, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_124 :
    sms1_00_odBoxOk 4
      ⟨2331, 2459, 64, 12, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_125 :
    sms1_00_odBoxOk 4
      ⟨2459, 2587, 64, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_126 :
    sms1_00_odBoxOk 4
      ⟨2587, 2715, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_127 :
    sms1_00_odBoxOk 4
      ⟨2715, 2843, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_128 :
    sms1_00_odBoxOk 4
      ⟨5686, 5915, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_129 :
    sms1_00_odBoxOk 4
      ⟨5915, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 4
      48 1
      587 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 4
      48 1
      5 1 (sms1_00_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_59 <|
  hr
private theorem sms1_00_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 4
      48 1
      2075 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 4
      48 1
      587 64 (sms1_00_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_119 <|
  hr
private theorem sms1_00_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 4
      48 1
      2075 64 sms1_00_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od4_129 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem sms1_00_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 4
      48 1
      5 1 sms1_00_od4_boxes = true :=
  sms1_00_od4_ok_s0 <|
  sms1_00_od4_ok_s1 <|
  sms1_00_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
