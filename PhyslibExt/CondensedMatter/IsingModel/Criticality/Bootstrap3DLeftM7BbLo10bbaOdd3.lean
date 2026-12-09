/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo10bbaCore

/-!
# Mixed Odd Chunk 3 for `[0.51425,0.515]x[1.351875,1.352812]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m7bblo_10bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bblo_10bba_od3_0 :
    m7bblo_10bba_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_1 :
    m7bblo_10bba_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_2 :
    m7bblo_10bba_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_3 :
    m7bblo_10bba_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_4 :
    m7bblo_10bba_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_5 :
    m7bblo_10bba_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_6 :
    m7bblo_10bba_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_7 :
    m7bblo_10bba_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_8 :
    m7bblo_10bba_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_9 :
    m7bblo_10bba_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_10 :
    m7bblo_10bba_odBoxOk 3
      ⟨138, 139, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_11 :
    m7bblo_10bba_odBoxOk 3
      ⟨139, 140, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_12 :
    m7bblo_10bba_odBoxOk 3
      ⟨140, 141, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_13 :
    m7bblo_10bba_odBoxOk 3
      ⟨141, 142, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_14 :
    m7bblo_10bba_odBoxOk 3
      ⟨142, 143, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_15 :
    m7bblo_10bba_odBoxOk 3
      ⟨143, 144, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_16 :
    m7bblo_10bba_odBoxOk 3
      ⟨288, 289, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_17 :
    m7bblo_10bba_odBoxOk 3
      ⟨289, 290, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_18 :
    m7bblo_10bba_odBoxOk 3
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_19 :
    m7bblo_10bba_odBoxOk 3
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_20 :
    m7bblo_10bba_odBoxOk 3
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_21 :
    m7bblo_10bba_odBoxOk 3
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_22 :
    m7bblo_10bba_odBoxOk 3
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_23 :
    m7bblo_10bba_odBoxOk 3
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_24 :
    m7bblo_10bba_odBoxOk 3
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_25 :
    m7bblo_10bba_odBoxOk 3
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_26 :
    m7bblo_10bba_odBoxOk 3
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_27 :
    m7bblo_10bba_odBoxOk 3
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_28 :
    m7bblo_10bba_odBoxOk 3
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_29 :
    m7bblo_10bba_odBoxOk 3
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_30 :
    m7bblo_10bba_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_31 :
    m7bblo_10bba_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_32 :
    m7bblo_10bba_odBoxOk 3
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_33 :
    m7bblo_10bba_odBoxOk 3
      ⟨305, 306, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_34 :
    m7bblo_10bba_odBoxOk 3
      ⟨306, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_35 :
    m7bblo_10bba_odBoxOk 3
      ⟨307, 308, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_36 :
    m7bblo_10bba_odBoxOk 3
      ⟨308, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_37 :
    m7bblo_10bba_odBoxOk 3
      ⟨309, 310, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_38 :
    m7bblo_10bba_odBoxOk 3
      ⟨310, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_39 :
    m7bblo_10bba_odBoxOk 3
      ⟨311, 312, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_40 :
    m7bblo_10bba_odBoxOk 3
      ⟨312, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_41 :
    m7bblo_10bba_odBoxOk 3
      ⟨313, 314, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_42 :
    m7bblo_10bba_odBoxOk 3
      ⟨314, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_43 :
    m7bblo_10bba_odBoxOk 3
      ⟨315, 316, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_44 :
    m7bblo_10bba_odBoxOk 3
      ⟨316, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_45 :
    m7bblo_10bba_odBoxOk 3
      ⟨317, 318, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_46 :
    m7bblo_10bba_odBoxOk 3
      ⟨318, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_47 :
    m7bblo_10bba_odBoxOk 3
      ⟨319, 321, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_48 :
    m7bblo_10bba_odBoxOk 3
      ⟨321, 323, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_49 :
    m7bblo_10bba_odBoxOk 3
      ⟨323, 325, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_50 :
    m7bblo_10bba_odBoxOk 3
      ⟨325, 327, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_51 :
    m7bblo_10bba_odBoxOk 3
      ⟨327, 329, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_52 :
    m7bblo_10bba_odBoxOk 3
      ⟨329, 331, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_53 :
    m7bblo_10bba_odBoxOk 3
      ⟨331, 333, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_54 :
    m7bblo_10bba_odBoxOk 3
      ⟨333, 335, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_55 :
    m7bblo_10bba_odBoxOk 3
      ⟨335, 337, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_56 :
    m7bblo_10bba_odBoxOk 3
      ⟨337, 339, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_57 :
    m7bblo_10bba_odBoxOk 3
      ⟨339, 341, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_58 :
    m7bblo_10bba_odBoxOk 3
      ⟨341, 343, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_59 :
    m7bblo_10bba_odBoxOk 3
      ⟨343, 345, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_60 :
    m7bblo_10bba_odBoxOk 3
      ⟨345, 349, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_61 :
    m7bblo_10bba_odBoxOk 3
      ⟨349, 353, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_62 :
    m7bblo_10bba_odBoxOk 3
      ⟨353, 357, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_63 :
    m7bblo_10bba_odBoxOk 3
      ⟨357, 361, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_64 :
    m7bblo_10bba_odBoxOk 3
      ⟨361, 365, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_65 :
    m7bblo_10bba_odBoxOk 3
      ⟨365, 369, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_66 :
    m7bblo_10bba_odBoxOk 3
      ⟨369, 373, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_67 :
    m7bblo_10bba_odBoxOk 3
      ⟨373, 377, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_68 :
    m7bblo_10bba_odBoxOk 3
      ⟨377, 385, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_69 :
    m7bblo_10bba_odBoxOk 3
      ⟨385, 393, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_70 :
    m7bblo_10bba_odBoxOk 3
      ⟨393, 401, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_71 :
    m7bblo_10bba_odBoxOk 3
      ⟨401, 409, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_72 :
    m7bblo_10bba_odBoxOk 3
      ⟨409, 417, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_73 :
    m7bblo_10bba_odBoxOk 3
      ⟨417, 425, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_74 :
    m7bblo_10bba_odBoxOk 3
      ⟨425, 433, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_75 :
    m7bblo_10bba_odBoxOk 3
      ⟨433, 449, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_76 :
    m7bblo_10bba_odBoxOk 3
      ⟨449, 465, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_77 :
    m7bblo_10bba_odBoxOk 3
      ⟨465, 481, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_78 :
    m7bblo_10bba_odBoxOk 3
      ⟨481, 497, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_79 :
    m7bblo_10bba_odBoxOk 3
      ⟨497, 513, 64, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_80 :
    m7bblo_10bba_odBoxOk 3
      ⟨513, 529, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_81 :
    m7bblo_10bba_odBoxOk 3
      ⟨529, 545, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_82 :
    m7bblo_10bba_odBoxOk 3
      ⟨545, 561, 64, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_83 :
    m7bblo_10bba_odBoxOk 3
      ⟨561, 593, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_84 :
    m7bblo_10bba_odBoxOk 3
      ⟨593, 625, 64, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_85 :
    m7bblo_10bba_odBoxOk 3
      ⟨625, 657, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_86 :
    m7bblo_10bba_odBoxOk 3
      ⟨657, 689, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_87 :
    m7bblo_10bba_odBoxOk 3
      ⟨689, 721, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_88 :
    m7bblo_10bba_odBoxOk 3
      ⟨721, 753, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_89 :
    m7bblo_10bba_odBoxOk 3
      ⟨753, 785, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_90 :
    m7bblo_10bba_odBoxOk 3
      ⟨785, 817, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_91 :
    m7bblo_10bba_odBoxOk 3
      ⟨817, 881, 64, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_92 :
    m7bblo_10bba_odBoxOk 3
      ⟨881, 945, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_93 :
    m7bblo_10bba_odBoxOk 3
      ⟨945, 1009, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_94 :
    m7bblo_10bba_odBoxOk 3
      ⟨1009, 1073, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_95 :
    m7bblo_10bba_odBoxOk 3
      ⟨1073, 1137, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_96 :
    m7bblo_10bba_odBoxOk 3
      ⟨1137, 1201, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_97 :
    m7bblo_10bba_odBoxOk 3
      ⟨1201, 1265, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_98 :
    m7bblo_10bba_odBoxOk 3
      ⟨1265, 1329, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_99 :
    m7bblo_10bba_odBoxOk 3
      ⟨1329, 1457, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_100 :
    m7bblo_10bba_odBoxOk 3
      ⟨1457, 1585, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_101 :
    m7bblo_10bba_odBoxOk 3
      ⟨1585, 1713, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_102 :
    m7bblo_10bba_odBoxOk 3
      ⟨1713, 1841, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_103 :
    m7bblo_10bba_odBoxOk 3
      ⟨1841, 1969, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_104 :
    m7bblo_10bba_odBoxOk 3
      ⟨1969, 2097, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_105 :
    m7bblo_10bba_odBoxOk 3
      ⟨2097, 2225, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_106 :
    m7bblo_10bba_odBoxOk 3
      ⟨2225, 2481, 64, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_107 :
    m7bblo_10bba_odBoxOk 3
      ⟨2481, 2737, 64, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_108 :
    m7bblo_10bba_odBoxOk 3
      ⟨2737, 2993, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_109 :
    m7bblo_10bba_odBoxOk 3
      ⟨2993, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10bba_pPos m7bblo_10bba_pNeg m7bblo_10bba_pPosCol m7bblo_10bba_pNegCol
      8228 8240 21630 21645 16000 3
      48 1
      345 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10bba_pPos m7bblo_10bba_pNeg m7bblo_10bba_pPosCol m7bblo_10bba_pNegCol
      8228 8240 21630 21645 16000 3
      48 1
      4 1 (m7bblo_10bba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_59 <|
  hr
private theorem m7bblo_10bba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10bba_pPos m7bblo_10bba_pNeg m7bblo_10bba_pPosCol m7bblo_10bba_pNegCol
      8228 8240 21630 21645 16000 3
      48 1
      345 64 m7bblo_10bba_od3_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od3_109 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bblo_10bba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10bba_pPos m7bblo_10bba_pNeg m7bblo_10bba_pPosCol m7bblo_10bba_pNegCol
      8228 8240 21630 21645 16000 3
      48 1
      4 1 m7bblo_10bba_od3_boxes = true :=
  m7bblo_10bba_od3_ok_s0 <|
  m7bblo_10bba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
