/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAB05babCore

/-!
# Mixed Odd Chunk 8 for `[0.51675,0.517]x[1.367813,1.368594]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9aab_05bab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aab_05bab_od8_0 :
    m9aab_05bab_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_1 :
    m9aab_05bab_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_2 :
    m9aab_05bab_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_3 :
    m9aab_05bab_odBoxOk 8
      ⟨150, 151, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_4 :
    m9aab_05bab_odBoxOk 8
      ⟨151, 152, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_5 :
    m9aab_05bab_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_6 :
    m9aab_05bab_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_7 :
    m9aab_05bab_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_8 :
    m9aab_05bab_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_9 :
    m9aab_05bab_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_10 :
    m9aab_05bab_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_11 :
    m9aab_05bab_odBoxOk 8
      ⟨316, 317, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_12 :
    m9aab_05bab_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_13 :
    m9aab_05bab_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_14 :
    m9aab_05bab_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_15 :
    m9aab_05bab_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_16 :
    m9aab_05bab_odBoxOk 8
      ⟨321, 322, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_17 :
    m9aab_05bab_odBoxOk 8
      ⟨644, 645, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_18 :
    m9aab_05bab_odBoxOk 8
      ⟨645, 646, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_19 :
    m9aab_05bab_odBoxOk 8
      ⟨646, 647, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_20 :
    m9aab_05bab_odBoxOk 8
      ⟨647, 648, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_21 :
    m9aab_05bab_odBoxOk 8
      ⟨648, 649, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_22 :
    m9aab_05bab_odBoxOk 8
      ⟨649, 650, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_23 :
    m9aab_05bab_odBoxOk 8
      ⟨650, 651, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_24 :
    m9aab_05bab_odBoxOk 8
      ⟨651, 652, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_25 :
    m9aab_05bab_odBoxOk 8
      ⟨652, 653, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_26 :
    m9aab_05bab_odBoxOk 8
      ⟨653, 654, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_27 :
    m9aab_05bab_odBoxOk 8
      ⟨654, 655, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_28 :
    m9aab_05bab_odBoxOk 8
      ⟨655, 656, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_29 :
    m9aab_05bab_odBoxOk 8
      ⟨656, 657, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_30 :
    m9aab_05bab_odBoxOk 8
      ⟨657, 658, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_31 :
    m9aab_05bab_odBoxOk 8
      ⟨658, 659, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_32 :
    m9aab_05bab_odBoxOk 8
      ⟨659, 660, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_33 :
    m9aab_05bab_odBoxOk 8
      ⟨330, 331, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_34 :
    m9aab_05bab_odBoxOk 8
      ⟨331, 332, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_35 :
    m9aab_05bab_odBoxOk 8
      ⟨332, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_36 :
    m9aab_05bab_odBoxOk 8
      ⟨333, 334, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_37 :
    m9aab_05bab_odBoxOk 8
      ⟨334, 335, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_38 :
    m9aab_05bab_odBoxOk 8
      ⟨335, 336, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_39 :
    m9aab_05bab_odBoxOk 8
      ⟨336, 337, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_40 :
    m9aab_05bab_odBoxOk 8
      ⟨337, 339, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_41 :
    m9aab_05bab_odBoxOk 8
      ⟨339, 341, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_42 :
    m9aab_05bab_odBoxOk 8
      ⟨341, 343, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_43 :
    m9aab_05bab_odBoxOk 8
      ⟨343, 345, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_44 :
    m9aab_05bab_odBoxOk 8
      ⟨345, 347, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_45 :
    m9aab_05bab_odBoxOk 8
      ⟨347, 349, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_46 :
    m9aab_05bab_odBoxOk 8
      ⟨349, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_47 :
    m9aab_05bab_odBoxOk 8
      ⟨351, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_48 :
    m9aab_05bab_odBoxOk 8
      ⟨353, 355, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_49 :
    m9aab_05bab_odBoxOk 8
      ⟨355, 357, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_50 :
    m9aab_05bab_odBoxOk 8
      ⟨357, 359, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_51 :
    m9aab_05bab_odBoxOk 8
      ⟨359, 361, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_52 :
    m9aab_05bab_odBoxOk 8
      ⟨361, 365, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_53 :
    m9aab_05bab_odBoxOk 8
      ⟨365, 369, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_54 :
    m9aab_05bab_odBoxOk 8
      ⟨369, 373, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_55 :
    m9aab_05bab_odBoxOk 8
      ⟨373, 377, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_56 :
    m9aab_05bab_odBoxOk 8
      ⟨377, 381, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_57 :
    m9aab_05bab_odBoxOk 8
      ⟨381, 385, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_58 :
    m9aab_05bab_odBoxOk 8
      ⟨385, 389, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_59 :
    m9aab_05bab_odBoxOk 8
      ⟨389, 393, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_60 :
    m9aab_05bab_odBoxOk 8
      ⟨393, 397, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_61 :
    m9aab_05bab_odBoxOk 8
      ⟨397, 401, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_62 :
    m9aab_05bab_odBoxOk 8
      ⟨401, 405, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_63 :
    m9aab_05bab_odBoxOk 8
      ⟨405, 409, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_64 :
    m9aab_05bab_odBoxOk 8
      ⟨409, 413, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_65 :
    m9aab_05bab_odBoxOk 8
      ⟨413, 417, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_66 :
    m9aab_05bab_odBoxOk 8
      ⟨417, 421, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_67 :
    m9aab_05bab_odBoxOk 8
      ⟨421, 425, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_68 :
    m9aab_05bab_odBoxOk 8
      ⟨425, 429, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_69 :
    m9aab_05bab_odBoxOk 8
      ⟨429, 433, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_70 :
    m9aab_05bab_odBoxOk 8
      ⟨433, 437, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_71 :
    m9aab_05bab_odBoxOk 8
      ⟨437, 441, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_72 :
    m9aab_05bab_odBoxOk 8
      ⟨441, 449, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_73 :
    m9aab_05bab_odBoxOk 8
      ⟨449, 457, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_74 :
    m9aab_05bab_odBoxOk 8
      ⟨457, 465, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_75 :
    m9aab_05bab_odBoxOk 8
      ⟨465, 473, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_76 :
    m9aab_05bab_odBoxOk 8
      ⟨473, 481, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_77 :
    m9aab_05bab_odBoxOk 8
      ⟨481, 489, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_78 :
    m9aab_05bab_odBoxOk 8
      ⟨489, 497, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_79 :
    m9aab_05bab_odBoxOk 8
      ⟨497, 505, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_80 :
    m9aab_05bab_odBoxOk 8
      ⟨505, 513, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_81 :
    m9aab_05bab_odBoxOk 8
      ⟨513, 521, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_82 :
    m9aab_05bab_odBoxOk 8
      ⟨521, 529, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_83 :
    m9aab_05bab_odBoxOk 8
      ⟨529, 537, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_84 :
    m9aab_05bab_odBoxOk 8
      ⟨537, 545, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_85 :
    m9aab_05bab_odBoxOk 8
      ⟨545, 553, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_86 :
    m9aab_05bab_odBoxOk 8
      ⟨553, 561, 32, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_87 :
    m9aab_05bab_odBoxOk 8
      ⟨561, 569, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_88 :
    m9aab_05bab_odBoxOk 8
      ⟨569, 577, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_89 :
    m9aab_05bab_odBoxOk 8
      ⟨577, 585, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_90 :
    m9aab_05bab_odBoxOk 8
      ⟨585, 593, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_91 :
    m9aab_05bab_odBoxOk 8
      ⟨593, 609, 32, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_92 :
    m9aab_05bab_odBoxOk 8
      ⟨609, 625, 32, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_93 :
    m9aab_05bab_odBoxOk 8
      ⟨625, 641, 32, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_94 :
    m9aab_05bab_odBoxOk 8
      ⟨641, 657, 32, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_95 :
    m9aab_05bab_odBoxOk 8
      ⟨657, 673, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_96 :
    m9aab_05bab_odBoxOk 8
      ⟨673, 689, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_97 :
    m9aab_05bab_odBoxOk 8
      ⟨689, 705, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_98 :
    m9aab_05bab_odBoxOk 8
      ⟨705, 721, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_99 :
    m9aab_05bab_odBoxOk 8
      ⟨721, 737, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_100 :
    m9aab_05bab_odBoxOk 8
      ⟨737, 753, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_101 :
    m9aab_05bab_odBoxOk 8
      ⟨753, 769, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_102 :
    m9aab_05bab_odBoxOk 8
      ⟨769, 785, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_103 :
    m9aab_05bab_odBoxOk 8
      ⟨785, 801, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_104 :
    m9aab_05bab_odBoxOk 8
      ⟨801, 817, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_105 :
    m9aab_05bab_odBoxOk 8
      ⟨817, 833, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_106 :
    m9aab_05bab_odBoxOk 8
      ⟨833, 849, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_107 :
    m9aab_05bab_odBoxOk 8
      ⟨849, 865, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_108 :
    m9aab_05bab_odBoxOk 8
      ⟨865, 881, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_109 :
    m9aab_05bab_odBoxOk 8
      ⟨881, 913, 32, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_110 :
    m9aab_05bab_odBoxOk 8
      ⟨913, 945, 32, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_111 :
    m9aab_05bab_odBoxOk 8
      ⟨945, 977, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_112 :
    m9aab_05bab_odBoxOk 8
      ⟨977, 1009, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_113 :
    m9aab_05bab_odBoxOk 8
      ⟨1009, 1041, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_114 :
    m9aab_05bab_odBoxOk 8
      ⟨1041, 1073, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_115 :
    m9aab_05bab_odBoxOk 8
      ⟨1073, 1105, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_116 :
    m9aab_05bab_odBoxOk 8
      ⟨1105, 1137, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_117 :
    m9aab_05bab_odBoxOk 8
      ⟨1137, 1169, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_118 :
    m9aab_05bab_odBoxOk 8
      ⟨1169, 1201, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_119 :
    m9aab_05bab_odBoxOk 8
      ⟨1201, 1233, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_120 :
    m9aab_05bab_odBoxOk 8
      ⟨1233, 1265, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_121 :
    m9aab_05bab_odBoxOk 8
      ⟨1265, 1297, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_122 :
    m9aab_05bab_odBoxOk 8
      ⟨1297, 1329, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_123 :
    m9aab_05bab_odBoxOk 8
      ⟨1329, 1361, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_124 :
    m9aab_05bab_odBoxOk 8
      ⟨1361, 1393, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_125 :
    m9aab_05bab_odBoxOk 8
      ⟨1393, 1425, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_126 :
    m9aab_05bab_odBoxOk 8
      ⟨1425, 1457, 32, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_127 :
    m9aab_05bab_odBoxOk 8
      ⟨1457, 1521, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_128 :
    m9aab_05bab_odBoxOk 8
      ⟨1521, 1536, 32, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05bab_pPos m9aab_05bab_pNeg m9aab_05bab_pPosCol m9aab_05bab_pNegCol
      16536 16544 43770 43795 32000 8
      48 1
      393 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05bab_pPos m9aab_05bab_pNeg m9aab_05bab_pPosCol m9aab_05bab_pNegCol
      16536 16544 43770 43795 32000 8
      48 1
      9 1 (m9aab_05bab_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_59 <|
  hr
private theorem m9aab_05bab_od8_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05bab_pPos m9aab_05bab_pNeg m9aab_05bab_pPosCol m9aab_05bab_pNegCol
      16536 16544 43770 43795 32000 8
      48 1
      1233 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05bab_pPos m9aab_05bab_pNeg m9aab_05bab_pPosCol m9aab_05bab_pNegCol
      16536 16544 43770 43795 32000 8
      48 1
      393 32 (m9aab_05bab_od8_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_119 <|
  hr
private theorem m9aab_05bab_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05bab_pPos m9aab_05bab_pNeg m9aab_05bab_pPosCol m9aab_05bab_pNegCol
      16536 16544 43770 43795 32000 8
      48 1
      1233 32 m9aab_05bab_od8_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od8_128 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aab_05bab_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05bab_pPos m9aab_05bab_pNeg m9aab_05bab_pPosCol m9aab_05bab_pNegCol
      16536 16544 43770 43795 32000 8
      48 1
      9 1 m9aab_05bab_od8_boxes = true :=
  m9aab_05bab_od8_ok_s0 <|
  m9aab_05bab_od8_ok_s1 <|
  m9aab_05bab_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
