/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba17abaCore

/-!
# Mixed Odd Chunk 3 for `[0.51425,0.515]x[1.33,1.33125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m7ba_17aba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_17aba_od3_0 :
    m7ba_17aba_odBoxOk 3
      ⟨64, 65, 16, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_1 :
    m7ba_17aba_odBoxOk 3
      ⟨65, 66, 16, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_2 :
    m7ba_17aba_odBoxOk 3
      ⟨66, 67, 16, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_3 :
    m7ba_17aba_odBoxOk 3
      ⟨134, 135, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_4 :
    m7ba_17aba_odBoxOk 3
      ⟨135, 136, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_5 :
    m7ba_17aba_odBoxOk 3
      ⟨136, 137, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_6 :
    m7ba_17aba_odBoxOk 3
      ⟨137, 138, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_7 :
    m7ba_17aba_odBoxOk 3
      ⟨138, 139, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_8 :
    m7ba_17aba_odBoxOk 3
      ⟨139, 140, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_9 :
    m7ba_17aba_odBoxOk 3
      ⟨140, 141, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_10 :
    m7ba_17aba_odBoxOk 3
      ⟨141, 142, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_11 :
    m7ba_17aba_odBoxOk 3
      ⟨142, 143, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_12 :
    m7ba_17aba_odBoxOk 3
      ⟨143, 144, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_13 :
    m7ba_17aba_odBoxOk 3
      ⟨144, 145, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_14 :
    m7ba_17aba_odBoxOk 3
      ⟨145, 146, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_15 :
    m7ba_17aba_odBoxOk 3
      ⟨146, 147, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_16 :
    m7ba_17aba_odBoxOk 3
      ⟨147, 148, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_17 :
    m7ba_17aba_odBoxOk 3
      ⟨148, 149, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_18 :
    m7ba_17aba_odBoxOk 3
      ⟨149, 150, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_19 :
    m7ba_17aba_odBoxOk 3
      ⟨150, 151, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_20 :
    m7ba_17aba_odBoxOk 3
      ⟨151, 152, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_21 :
    m7ba_17aba_odBoxOk 3
      ⟨152, 153, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_22 :
    m7ba_17aba_odBoxOk 3
      ⟨153, 154, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_23 :
    m7ba_17aba_odBoxOk 3
      ⟨308, 309, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_24 :
    m7ba_17aba_odBoxOk 3
      ⟨309, 310, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_25 :
    m7ba_17aba_odBoxOk 3
      ⟨310, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_26 :
    m7ba_17aba_odBoxOk 3
      ⟨311, 312, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_27 :
    m7ba_17aba_odBoxOk 3
      ⟨312, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_28 :
    m7ba_17aba_odBoxOk 3
      ⟨313, 314, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_29 :
    m7ba_17aba_odBoxOk 3
      ⟨314, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_30 :
    m7ba_17aba_odBoxOk 3
      ⟨315, 316, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_31 :
    m7ba_17aba_odBoxOk 3
      ⟨316, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_32 :
    m7ba_17aba_odBoxOk 3
      ⟨317, 318, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_33 :
    m7ba_17aba_odBoxOk 3
      ⟨318, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_34 :
    m7ba_17aba_odBoxOk 3
      ⟨319, 320, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_35 :
    m7ba_17aba_odBoxOk 3
      ⟨320, 321, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_36 :
    m7ba_17aba_odBoxOk 3
      ⟨321, 322, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_37 :
    m7ba_17aba_odBoxOk 3
      ⟨322, 323, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_38 :
    m7ba_17aba_odBoxOk 3
      ⟨323, 325, 64, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_39 :
    m7ba_17aba_odBoxOk 3
      ⟨325, 327, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_40 :
    m7ba_17aba_odBoxOk 3
      ⟨327, 329, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_41 :
    m7ba_17aba_odBoxOk 3
      ⟨329, 331, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_42 :
    m7ba_17aba_odBoxOk 3
      ⟨331, 333, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_43 :
    m7ba_17aba_odBoxOk 3
      ⟨333, 335, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_44 :
    m7ba_17aba_odBoxOk 3
      ⟨335, 337, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_45 :
    m7ba_17aba_odBoxOk 3
      ⟨337, 339, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_46 :
    m7ba_17aba_odBoxOk 3
      ⟨339, 341, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_47 :
    m7ba_17aba_odBoxOk 3
      ⟨341, 345, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_48 :
    m7ba_17aba_odBoxOk 3
      ⟨345, 349, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_49 :
    m7ba_17aba_odBoxOk 3
      ⟨349, 353, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_50 :
    m7ba_17aba_odBoxOk 3
      ⟨353, 357, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_51 :
    m7ba_17aba_odBoxOk 3
      ⟨357, 361, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_52 :
    m7ba_17aba_odBoxOk 3
      ⟨361, 365, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_53 :
    m7ba_17aba_odBoxOk 3
      ⟨365, 369, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_54 :
    m7ba_17aba_odBoxOk 3
      ⟨369, 373, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_55 :
    m7ba_17aba_odBoxOk 3
      ⟨373, 377, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_56 :
    m7ba_17aba_odBoxOk 3
      ⟨377, 385, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_57 :
    m7ba_17aba_odBoxOk 3
      ⟨385, 393, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_58 :
    m7ba_17aba_odBoxOk 3
      ⟨393, 401, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_59 :
    m7ba_17aba_odBoxOk 3
      ⟨401, 409, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_60 :
    m7ba_17aba_odBoxOk 3
      ⟨409, 417, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_61 :
    m7ba_17aba_odBoxOk 3
      ⟨417, 425, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_62 :
    m7ba_17aba_odBoxOk 3
      ⟨425, 433, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_63 :
    m7ba_17aba_odBoxOk 3
      ⟨433, 441, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_64 :
    m7ba_17aba_odBoxOk 3
      ⟨441, 449, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_65 :
    m7ba_17aba_odBoxOk 3
      ⟨449, 457, 64, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_66 :
    m7ba_17aba_odBoxOk 3
      ⟨457, 473, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_67 :
    m7ba_17aba_odBoxOk 3
      ⟨473, 489, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_68 :
    m7ba_17aba_odBoxOk 3
      ⟨489, 505, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_69 :
    m7ba_17aba_odBoxOk 3
      ⟨505, 521, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_70 :
    m7ba_17aba_odBoxOk 3
      ⟨521, 537, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_71 :
    m7ba_17aba_odBoxOk 3
      ⟨537, 553, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_72 :
    m7ba_17aba_odBoxOk 3
      ⟨553, 569, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_73 :
    m7ba_17aba_odBoxOk 3
      ⟨569, 585, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_74 :
    m7ba_17aba_odBoxOk 3
      ⟨585, 601, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_75 :
    m7ba_17aba_odBoxOk 3
      ⟨601, 617, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_76 :
    m7ba_17aba_odBoxOk 3
      ⟨617, 633, 64, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_77 :
    m7ba_17aba_odBoxOk 3
      ⟨633, 649, 64, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_78 :
    m7ba_17aba_odBoxOk 3
      ⟨649, 665, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_79 :
    m7ba_17aba_odBoxOk 3
      ⟨665, 681, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_80 :
    m7ba_17aba_odBoxOk 3
      ⟨681, 697, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_81 :
    m7ba_17aba_odBoxOk 3
      ⟨697, 713, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_82 :
    m7ba_17aba_odBoxOk 3
      ⟨713, 745, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_83 :
    m7ba_17aba_odBoxOk 3
      ⟨745, 777, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_84 :
    m7ba_17aba_odBoxOk 3
      ⟨777, 809, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_85 :
    m7ba_17aba_odBoxOk 3
      ⟨809, 841, 64, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_86 :
    m7ba_17aba_odBoxOk 3
      ⟨841, 873, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_87 :
    m7ba_17aba_odBoxOk 3
      ⟨873, 905, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_88 :
    m7ba_17aba_odBoxOk 3
      ⟨905, 937, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_89 :
    m7ba_17aba_odBoxOk 3
      ⟨937, 969, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_90 :
    m7ba_17aba_odBoxOk 3
      ⟨969, 1001, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_91 :
    m7ba_17aba_odBoxOk 3
      ⟨1001, 1033, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_92 :
    m7ba_17aba_odBoxOk 3
      ⟨1033, 1065, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_93 :
    m7ba_17aba_odBoxOk 3
      ⟨1065, 1097, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_94 :
    m7ba_17aba_odBoxOk 3
      ⟨1097, 1129, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_95 :
    m7ba_17aba_odBoxOk 3
      ⟨1129, 1161, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_96 :
    m7ba_17aba_odBoxOk 3
      ⟨1161, 1193, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_97 :
    m7ba_17aba_odBoxOk 3
      ⟨1193, 1225, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_98 :
    m7ba_17aba_odBoxOk 3
      ⟨1225, 1289, 64, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_99 :
    m7ba_17aba_odBoxOk 3
      ⟨1289, 1353, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_100 :
    m7ba_17aba_odBoxOk 3
      ⟨1353, 1417, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_101 :
    m7ba_17aba_odBoxOk 3
      ⟨1417, 1481, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_102 :
    m7ba_17aba_odBoxOk 3
      ⟨1481, 1545, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_103 :
    m7ba_17aba_odBoxOk 3
      ⟨1545, 1609, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_104 :
    m7ba_17aba_odBoxOk 3
      ⟨1609, 1673, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_105 :
    m7ba_17aba_odBoxOk 3
      ⟨1673, 1737, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_106 :
    m7ba_17aba_odBoxOk 3
      ⟨1737, 1801, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_107 :
    m7ba_17aba_odBoxOk 3
      ⟨1801, 1865, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_108 :
    m7ba_17aba_odBoxOk 3
      ⟨1865, 1929, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_109 :
    m7ba_17aba_odBoxOk 3
      ⟨1929, 1993, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_110 :
    m7ba_17aba_odBoxOk 3
      ⟨1993, 2121, 64, 17, 13, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_111 :
    m7ba_17aba_odBoxOk 3
      ⟨2121, 2249, 64, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_112 :
    m7ba_17aba_odBoxOk 3
      ⟨2249, 2377, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_113 :
    m7ba_17aba_odBoxOk 3
      ⟨2377, 2505, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_114 :
    m7ba_17aba_odBoxOk 3
      ⟨2505, 2633, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_115 :
    m7ba_17aba_odBoxOk 3
      ⟨2633, 2761, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_116 :
    m7ba_17aba_odBoxOk 3
      ⟨2761, 2889, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_117 :
    m7ba_17aba_odBoxOk 3
      ⟨2889, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17aba_pPos m7ba_17aba_pNeg m7ba_17aba_pPosCol m7ba_17aba_pNegCol
      2057 2060 5320 5325 4000 3
      48 1
      409 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17aba_pPos m7ba_17aba_pNeg m7ba_17aba_pPosCol m7ba_17aba_pNegCol
      2057 2060 5320 5325 4000 3
      48 1
      4 1 (m7ba_17aba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_59 <|
  hr
private theorem m7ba_17aba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17aba_pPos m7ba_17aba_pNeg m7ba_17aba_pPosCol m7ba_17aba_pNegCol
      2057 2060 5320 5325 4000 3
      48 1
      409 64 m7ba_17aba_od3_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aba_od3_117 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7ba_17aba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17aba_pPos m7ba_17aba_pNeg m7ba_17aba_pPosCol m7ba_17aba_pNegCol
      2057 2060 5320 5325 4000 3
      48 1
      4 1 m7ba_17aba_od3_boxes = true :=
  m7ba_17aba_od3_ok_s0 <|
  m7ba_17aba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
