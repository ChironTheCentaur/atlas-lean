/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aababCore

/-!
# Mixed Odd Chunk 8 for `[0.51675,0.517]x[1.28,1.280625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m8b_16aabab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_16aabab_od8_0 :
    m8b_16aabab_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_1 :
    m8b_16aabab_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_2 :
    m8b_16aabab_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_3 :
    m8b_16aabab_odBoxOk 8
      ⟨75, 76, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_4 :
    m8b_16aabab_odBoxOk 8
      ⟨152, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_5 :
    m8b_16aabab_odBoxOk 8
      ⟨153, 154, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_6 :
    m8b_16aabab_odBoxOk 8
      ⟨154, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_7 :
    m8b_16aabab_odBoxOk 8
      ⟨155, 156, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_8 :
    m8b_16aabab_odBoxOk 8
      ⟨156, 157, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_9 :
    m8b_16aabab_odBoxOk 8
      ⟨157, 158, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_10 :
    m8b_16aabab_odBoxOk 8
      ⟨158, 159, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_11 :
    m8b_16aabab_odBoxOk 8
      ⟨318, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_12 :
    m8b_16aabab_odBoxOk 8
      ⟨319, 320, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_13 :
    m8b_16aabab_odBoxOk 8
      ⟨320, 321, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_14 :
    m8b_16aabab_odBoxOk 8
      ⟨321, 322, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_15 :
    m8b_16aabab_odBoxOk 8
      ⟨322, 323, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_16 :
    m8b_16aabab_odBoxOk 8
      ⟨323, 324, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_17 :
    m8b_16aabab_odBoxOk 8
      ⟨324, 325, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_18 :
    m8b_16aabab_odBoxOk 8
      ⟨325, 326, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_19 :
    m8b_16aabab_odBoxOk 8
      ⟨326, 327, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_20 :
    m8b_16aabab_odBoxOk 8
      ⟨327, 328, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_21 :
    m8b_16aabab_odBoxOk 8
      ⟨328, 329, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_22 :
    m8b_16aabab_odBoxOk 8
      ⟨329, 330, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_23 :
    m8b_16aabab_odBoxOk 8
      ⟨330, 331, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_24 :
    m8b_16aabab_odBoxOk 8
      ⟨331, 332, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_25 :
    m8b_16aabab_odBoxOk 8
      ⟨332, 333, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_26 :
    m8b_16aabab_odBoxOk 8
      ⟨333, 335, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_27 :
    m8b_16aabab_odBoxOk 8
      ⟨335, 337, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_28 :
    m8b_16aabab_odBoxOk 8
      ⟨337, 339, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_29 :
    m8b_16aabab_odBoxOk 8
      ⟨339, 341, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_30 :
    m8b_16aabab_odBoxOk 8
      ⟨341, 343, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_31 :
    m8b_16aabab_odBoxOk 8
      ⟨343, 345, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_32 :
    m8b_16aabab_odBoxOk 8
      ⟨345, 347, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_33 :
    m8b_16aabab_odBoxOk 8
      ⟨347, 349, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_34 :
    m8b_16aabab_odBoxOk 8
      ⟨349, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_35 :
    m8b_16aabab_odBoxOk 8
      ⟨351, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_36 :
    m8b_16aabab_odBoxOk 8
      ⟨353, 355, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_37 :
    m8b_16aabab_odBoxOk 8
      ⟨355, 359, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_38 :
    m8b_16aabab_odBoxOk 8
      ⟨359, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_39 :
    m8b_16aabab_odBoxOk 8
      ⟨363, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_40 :
    m8b_16aabab_odBoxOk 8
      ⟨367, 371, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_41 :
    m8b_16aabab_odBoxOk 8
      ⟨371, 375, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_42 :
    m8b_16aabab_odBoxOk 8
      ⟨375, 379, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_43 :
    m8b_16aabab_odBoxOk 8
      ⟨379, 383, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_44 :
    m8b_16aabab_odBoxOk 8
      ⟨383, 387, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_45 :
    m8b_16aabab_odBoxOk 8
      ⟨387, 391, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_46 :
    m8b_16aabab_odBoxOk 8
      ⟨391, 395, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_47 :
    m8b_16aabab_odBoxOk 8
      ⟨395, 399, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_48 :
    m8b_16aabab_odBoxOk 8
      ⟨399, 403, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_49 :
    m8b_16aabab_odBoxOk 8
      ⟨403, 407, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_50 :
    m8b_16aabab_odBoxOk 8
      ⟨407, 411, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_51 :
    m8b_16aabab_odBoxOk 8
      ⟨411, 415, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_52 :
    m8b_16aabab_odBoxOk 8
      ⟨415, 419, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_53 :
    m8b_16aabab_odBoxOk 8
      ⟨419, 423, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_54 :
    m8b_16aabab_odBoxOk 8
      ⟨423, 427, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_55 :
    m8b_16aabab_odBoxOk 8
      ⟨427, 431, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_56 :
    m8b_16aabab_odBoxOk 8
      ⟨431, 435, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_57 :
    m8b_16aabab_odBoxOk 8
      ⟨435, 443, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_58 :
    m8b_16aabab_odBoxOk 8
      ⟨443, 451, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_59 :
    m8b_16aabab_odBoxOk 8
      ⟨451, 459, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_60 :
    m8b_16aabab_odBoxOk 8
      ⟨459, 467, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_61 :
    m8b_16aabab_odBoxOk 8
      ⟨467, 475, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_62 :
    m8b_16aabab_odBoxOk 8
      ⟨475, 483, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_63 :
    m8b_16aabab_odBoxOk 8
      ⟨483, 491, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_64 :
    m8b_16aabab_odBoxOk 8
      ⟨491, 499, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_65 :
    m8b_16aabab_odBoxOk 8
      ⟨499, 507, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_66 :
    m8b_16aabab_odBoxOk 8
      ⟨507, 515, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_67 :
    m8b_16aabab_odBoxOk 8
      ⟨515, 523, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_68 :
    m8b_16aabab_odBoxOk 8
      ⟨523, 531, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_69 :
    m8b_16aabab_odBoxOk 8
      ⟨531, 539, 32, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_70 :
    m8b_16aabab_odBoxOk 8
      ⟨539, 547, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_71 :
    m8b_16aabab_odBoxOk 8
      ⟨547, 555, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_72 :
    m8b_16aabab_odBoxOk 8
      ⟨555, 563, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_73 :
    m8b_16aabab_odBoxOk 8
      ⟨563, 571, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_74 :
    m8b_16aabab_odBoxOk 8
      ⟨571, 579, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_75 :
    m8b_16aabab_odBoxOk 8
      ⟨579, 587, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_76 :
    m8b_16aabab_odBoxOk 8
      ⟨587, 595, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_77 :
    m8b_16aabab_odBoxOk 8
      ⟨595, 603, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_78 :
    m8b_16aabab_odBoxOk 8
      ⟨603, 619, 32, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_79 :
    m8b_16aabab_odBoxOk 8
      ⟨619, 635, 32, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_80 :
    m8b_16aabab_odBoxOk 8
      ⟨635, 651, 32, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_81 :
    m8b_16aabab_odBoxOk 8
      ⟨651, 667, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_82 :
    m8b_16aabab_odBoxOk 8
      ⟨667, 683, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_83 :
    m8b_16aabab_odBoxOk 8
      ⟨683, 699, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_84 :
    m8b_16aabab_odBoxOk 8
      ⟨699, 715, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_85 :
    m8b_16aabab_odBoxOk 8
      ⟨715, 731, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_86 :
    m8b_16aabab_odBoxOk 8
      ⟨731, 747, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_87 :
    m8b_16aabab_odBoxOk 8
      ⟨747, 763, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_88 :
    m8b_16aabab_odBoxOk 8
      ⟨763, 779, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_89 :
    m8b_16aabab_odBoxOk 8
      ⟨779, 795, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_90 :
    m8b_16aabab_odBoxOk 8
      ⟨795, 811, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_91 :
    m8b_16aabab_odBoxOk 8
      ⟨811, 827, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_92 :
    m8b_16aabab_odBoxOk 8
      ⟨827, 843, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_93 :
    m8b_16aabab_odBoxOk 8
      ⟨843, 875, 32, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_94 :
    m8b_16aabab_odBoxOk 8
      ⟨875, 907, 32, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_95 :
    m8b_16aabab_odBoxOk 8
      ⟨907, 939, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_96 :
    m8b_16aabab_odBoxOk 8
      ⟨939, 971, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_97 :
    m8b_16aabab_odBoxOk 8
      ⟨971, 1003, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_98 :
    m8b_16aabab_odBoxOk 8
      ⟨1003, 1035, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_99 :
    m8b_16aabab_odBoxOk 8
      ⟨1035, 1067, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_100 :
    m8b_16aabab_odBoxOk 8
      ⟨1067, 1099, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_101 :
    m8b_16aabab_odBoxOk 8
      ⟨1099, 1131, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_102 :
    m8b_16aabab_odBoxOk 8
      ⟨1131, 1163, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_103 :
    m8b_16aabab_odBoxOk 8
      ⟨1163, 1195, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_104 :
    m8b_16aabab_odBoxOk 8
      ⟨1195, 1227, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_105 :
    m8b_16aabab_odBoxOk 8
      ⟨1227, 1259, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_106 :
    m8b_16aabab_odBoxOk 8
      ⟨1259, 1291, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_107 :
    m8b_16aabab_odBoxOk 8
      ⟨1291, 1355, 32, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_108 :
    m8b_16aabab_odBoxOk 8
      ⟨1355, 1419, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_109 :
    m8b_16aabab_odBoxOk 8
      ⟨2838, 2955, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_110 :
    m8b_16aabab_odBoxOk 8
      ⟨2955, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabab_pPos m8b_16aabab_pNeg m8b_16aabab_pPosCol m8b_16aabab_pNegCol
      4134 4136 10240 10245 8000 8
      48 1
      459 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabab_pPos m8b_16aabab_pNeg m8b_16aabab_pPosCol m8b_16aabab_pNegCol
      4134 4136 10240 10245 8000 8
      48 1
      9 1 (m8b_16aabab_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_59 <|
  hr
private theorem m8b_16aabab_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabab_pPos m8b_16aabab_pNeg m8b_16aabab_pPosCol m8b_16aabab_pNegCol
      4134 4136 10240 10245 8000 8
      48 1
      459 32 m8b_16aabab_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od8_110 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_16aabab_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabab_pPos m8b_16aabab_pNeg m8b_16aabab_pPosCol m8b_16aabab_pNegCol
      4134 4136 10240 10245 8000 8
      48 1
      9 1 m8b_16aabab_od8_boxes = true :=
  m8b_16aabab_od8_ok_s0 <|
  m8b_16aabab_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
