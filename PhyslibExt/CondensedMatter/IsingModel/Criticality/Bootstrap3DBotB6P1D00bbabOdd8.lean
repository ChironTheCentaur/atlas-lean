/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6P1D00bbabCore

/-!
# Mixed Odd Chunk 8 for `[0.518312,0.5184]x[1.3935,1.39375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `b6p1d_00bbab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6p1d_00bbab_od8_0 :
    b6p1d_00bbab_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_1 :
    b6p1d_00bbab_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_2 :
    b6p1d_00bbab_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_3 :
    b6p1d_00bbab_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_4 :
    b6p1d_00bbab_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_5 :
    b6p1d_00bbab_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_6 :
    b6p1d_00bbab_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_7 :
    b6p1d_00bbab_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_8 :
    b6p1d_00bbab_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_9 :
    b6p1d_00bbab_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_10 :
    b6p1d_00bbab_odBoxOk 8
      ⟨158, 159, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_11 :
    b6p1d_00bbab_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_12 :
    b6p1d_00bbab_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_13 :
    b6p1d_00bbab_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_14 :
    b6p1d_00bbab_odBoxOk 8
      ⟨321, 322, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_15 :
    b6p1d_00bbab_odBoxOk 8
      ⟨322, 323, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_16 :
    b6p1d_00bbab_odBoxOk 8
      ⟨646, 647, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_17 :
    b6p1d_00bbab_odBoxOk 8
      ⟨647, 648, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_18 :
    b6p1d_00bbab_odBoxOk 8
      ⟨648, 649, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_19 :
    b6p1d_00bbab_odBoxOk 8
      ⟨649, 650, 64, 38, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_20 :
    b6p1d_00bbab_odBoxOk 8
      ⟨1300, 1301, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_21 :
    b6p1d_00bbab_odBoxOk 8
      ⟨1301, 1302, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_22 :
    b6p1d_00bbab_odBoxOk 8
      ⟨1302, 1303, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_23 :
    b6p1d_00bbab_odBoxOk 8
      ⟨1303, 1304, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_24 :
    b6p1d_00bbab_odBoxOk 8
      ⟨1304, 1305, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_25 :
    b6p1d_00bbab_odBoxOk 8
      ⟨1305, 1306, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_26 :
    b6p1d_00bbab_odBoxOk 8
      ⟨1306, 1307, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_27 :
    b6p1d_00bbab_odBoxOk 8
      ⟨1307, 1308, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_28 :
    b6p1d_00bbab_odBoxOk 8
      ⟨654, 655, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_29 :
    b6p1d_00bbab_odBoxOk 8
      ⟨655, 656, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_30 :
    b6p1d_00bbab_odBoxOk 8
      ⟨656, 657, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_31 :
    b6p1d_00bbab_odBoxOk 8
      ⟨657, 658, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_32 :
    b6p1d_00bbab_odBoxOk 8
      ⟨329, 330, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_33 :
    b6p1d_00bbab_odBoxOk 8
      ⟨330, 331, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_34 :
    b6p1d_00bbab_odBoxOk 8
      ⟨331, 332, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_35 :
    b6p1d_00bbab_odBoxOk 8
      ⟨332, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_36 :
    b6p1d_00bbab_odBoxOk 8
      ⟨333, 334, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_37 :
    b6p1d_00bbab_odBoxOk 8
      ⟨334, 335, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_38 :
    b6p1d_00bbab_odBoxOk 8
      ⟨335, 337, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_39 :
    b6p1d_00bbab_odBoxOk 8
      ⟨337, 339, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_40 :
    b6p1d_00bbab_odBoxOk 8
      ⟨339, 341, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_41 :
    b6p1d_00bbab_odBoxOk 8
      ⟨341, 343, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_42 :
    b6p1d_00bbab_odBoxOk 8
      ⟨343, 345, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_43 :
    b6p1d_00bbab_odBoxOk 8
      ⟨345, 347, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_44 :
    b6p1d_00bbab_odBoxOk 8
      ⟨347, 349, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_45 :
    b6p1d_00bbab_odBoxOk 8
      ⟨349, 351, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_46 :
    b6p1d_00bbab_odBoxOk 8
      ⟨351, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_47 :
    b6p1d_00bbab_odBoxOk 8
      ⟨353, 355, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_48 :
    b6p1d_00bbab_odBoxOk 8
      ⟨355, 357, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_49 :
    b6p1d_00bbab_odBoxOk 8
      ⟨357, 361, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_50 :
    b6p1d_00bbab_odBoxOk 8
      ⟨361, 365, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_51 :
    b6p1d_00bbab_odBoxOk 8
      ⟨365, 369, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_52 :
    b6p1d_00bbab_odBoxOk 8
      ⟨369, 373, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_53 :
    b6p1d_00bbab_odBoxOk 8
      ⟨373, 377, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_54 :
    b6p1d_00bbab_odBoxOk 8
      ⟨377, 381, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_55 :
    b6p1d_00bbab_odBoxOk 8
      ⟨381, 385, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_56 :
    b6p1d_00bbab_odBoxOk 8
      ⟨385, 389, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_57 :
    b6p1d_00bbab_odBoxOk 8
      ⟨389, 393, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_58 :
    b6p1d_00bbab_odBoxOk 8
      ⟨393, 397, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_59 :
    b6p1d_00bbab_odBoxOk 8
      ⟨397, 401, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_60 :
    b6p1d_00bbab_odBoxOk 8
      ⟨401, 405, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_61 :
    b6p1d_00bbab_odBoxOk 8
      ⟨405, 409, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_62 :
    b6p1d_00bbab_odBoxOk 8
      ⟨409, 413, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_63 :
    b6p1d_00bbab_odBoxOk 8
      ⟨413, 417, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_64 :
    b6p1d_00bbab_odBoxOk 8
      ⟨417, 421, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_65 :
    b6p1d_00bbab_odBoxOk 8
      ⟨421, 425, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_66 :
    b6p1d_00bbab_odBoxOk 8
      ⟨425, 433, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_67 :
    b6p1d_00bbab_odBoxOk 8
      ⟨433, 441, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_68 :
    b6p1d_00bbab_odBoxOk 8
      ⟨441, 449, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_69 :
    b6p1d_00bbab_odBoxOk 8
      ⟨449, 457, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_70 :
    b6p1d_00bbab_odBoxOk 8
      ⟨457, 465, 32, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_71 :
    b6p1d_00bbab_odBoxOk 8
      ⟨465, 473, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_72 :
    b6p1d_00bbab_odBoxOk 8
      ⟨473, 481, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_73 :
    b6p1d_00bbab_odBoxOk 8
      ⟨481, 489, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_74 :
    b6p1d_00bbab_odBoxOk 8
      ⟨489, 497, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_75 :
    b6p1d_00bbab_odBoxOk 8
      ⟨497, 505, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_76 :
    b6p1d_00bbab_odBoxOk 8
      ⟨505, 513, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_77 :
    b6p1d_00bbab_odBoxOk 8
      ⟨513, 521, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_78 :
    b6p1d_00bbab_odBoxOk 8
      ⟨521, 537, 32, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_79 :
    b6p1d_00bbab_odBoxOk 8
      ⟨537, 553, 32, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_80 :
    b6p1d_00bbab_odBoxOk 8
      ⟨553, 569, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_81 :
    b6p1d_00bbab_odBoxOk 8
      ⟨569, 585, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_82 :
    b6p1d_00bbab_odBoxOk 8
      ⟨585, 601, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_83 :
    b6p1d_00bbab_odBoxOk 8
      ⟨601, 617, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_84 :
    b6p1d_00bbab_odBoxOk 8
      ⟨617, 633, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_85 :
    b6p1d_00bbab_odBoxOk 8
      ⟨633, 649, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_86 :
    b6p1d_00bbab_odBoxOk 8
      ⟨649, 665, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_87 :
    b6p1d_00bbab_odBoxOk 8
      ⟨665, 681, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_88 :
    b6p1d_00bbab_odBoxOk 8
      ⟨681, 697, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_89 :
    b6p1d_00bbab_odBoxOk 8
      ⟨697, 713, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_90 :
    b6p1d_00bbab_odBoxOk 8
      ⟨713, 745, 32, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_91 :
    b6p1d_00bbab_odBoxOk 8
      ⟨745, 777, 32, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_92 :
    b6p1d_00bbab_odBoxOk 8
      ⟨777, 809, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_93 :
    b6p1d_00bbab_odBoxOk 8
      ⟨809, 841, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_94 :
    b6p1d_00bbab_odBoxOk 8
      ⟨841, 873, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_95 :
    b6p1d_00bbab_odBoxOk 8
      ⟨873, 905, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_96 :
    b6p1d_00bbab_odBoxOk 8
      ⟨905, 937, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_97 :
    b6p1d_00bbab_odBoxOk 8
      ⟨937, 969, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_98 :
    b6p1d_00bbab_odBoxOk 8
      ⟨969, 1001, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_99 :
    b6p1d_00bbab_odBoxOk 8
      ⟨1001, 1033, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_100 :
    b6p1d_00bbab_odBoxOk 8
      ⟨1033, 1065, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_101 :
    b6p1d_00bbab_odBoxOk 8
      ⟨1065, 1097, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_102 :
    b6p1d_00bbab_odBoxOk 8
      ⟨1097, 1129, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_103 :
    b6p1d_00bbab_odBoxOk 8
      ⟨1129, 1193, 32, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_104 :
    b6p1d_00bbab_odBoxOk 8
      ⟨1193, 1257, 32, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_105 :
    b6p1d_00bbab_odBoxOk 8
      ⟨1257, 1321, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_106 :
    b6p1d_00bbab_odBoxOk 8
      ⟨1321, 1385, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_107 :
    b6p1d_00bbab_odBoxOk 8
      ⟨1385, 1449, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_108 :
    b6p1d_00bbab_odBoxOk 8
      ⟨1449, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbab_pPos b6p1d_00bbab_pNeg b6p1d_00bbab_pPosCol b6p1d_00bbab_pNegCol
      41465 41472 111480 111500 80000 8
      48 1
      401 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbab_pPos b6p1d_00bbab_pNeg b6p1d_00bbab_pPosCol b6p1d_00bbab_pNegCol
      41465 41472 111480 111500 80000 8
      48 1
      9 1 (b6p1d_00bbab_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_59 <|
  hr
private theorem b6p1d_00bbab_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbab_pPos b6p1d_00bbab_pNeg b6p1d_00bbab_pPosCol b6p1d_00bbab_pNegCol
      41465 41472 111480 111500 80000 8
      48 1
      401 32 b6p1d_00bbab_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od8_108 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6p1d_00bbab_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbab_pPos b6p1d_00bbab_pNeg b6p1d_00bbab_pPosCol b6p1d_00bbab_pNegCol
      41465 41472 111480 111500 80000 8
      48 1
      9 1 b6p1d_00bbab_od8_boxes = true :=
  b6p1d_00bbab_od8_ok_s0 <|
  b6p1d_00bbab_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
