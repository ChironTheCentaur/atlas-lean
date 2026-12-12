/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0800Core

/-!
# Mixed Odd Chunk 6 for `[0.515,0.516]x[1.398,1.3985]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9t08_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_00_od6_0 :
    m9t08_00_odBoxOk 6
      ⟨112, 113, 16, 53, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_1 :
    m9t08_00_odBoxOk 6
      ⟨113, 114, 16, 53, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_2 :
    m9t08_00_odBoxOk 6
      ⟨114, 115, 16, 53, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_3 :
    m9t08_00_odBoxOk 6
      ⟨115, 116, 16, 53, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_4 :
    m9t08_00_odBoxOk 6
      ⟨116, 117, 16, 53, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_5 :
    m9t08_00_odBoxOk 6
      ⟨117, 118, 16, 53, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_6 :
    m9t08_00_odBoxOk 6
      ⟨118, 119, 16, 53, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_7 :
    m9t08_00_odBoxOk 6
      ⟨119, 120, 16, 53, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_8 :
    m9t08_00_odBoxOk 6
      ⟨240, 241, 32, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_9 :
    m9t08_00_odBoxOk 6
      ⟨241, 242, 32, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_10 :
    m9t08_00_odBoxOk 6
      ⟨242, 243, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_11 :
    m9t08_00_odBoxOk 6
      ⟨243, 244, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_12 :
    m9t08_00_odBoxOk 6
      ⟨244, 245, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_13 :
    m9t08_00_odBoxOk 6
      ⟨245, 246, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_14 :
    m9t08_00_odBoxOk 6
      ⟨246, 247, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_15 :
    m9t08_00_odBoxOk 6
      ⟨247, 248, 32, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_16 :
    m9t08_00_odBoxOk 6
      ⟨248, 249, 32, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_17 :
    m9t08_00_odBoxOk 6
      ⟨249, 250, 32, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_18 :
    m9t08_00_odBoxOk 6
      ⟨250, 251, 32, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_19 :
    m9t08_00_odBoxOk 6
      ⟨502, 503, 64, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_20 :
    m9t08_00_odBoxOk 6
      ⟨503, 504, 64, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_21 :
    m9t08_00_odBoxOk 6
      ⟨504, 505, 64, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_22 :
    m9t08_00_odBoxOk 6
      ⟨505, 506, 64, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_23 :
    m9t08_00_odBoxOk 6
      ⟨506, 507, 64, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_24 :
    m9t08_00_odBoxOk 6
      ⟨1014, 1015, 128, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_25 :
    m9t08_00_odBoxOk 6
      ⟨1015, 1016, 128, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_26 :
    m9t08_00_odBoxOk 6
      ⟨1016, 1017, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_27 :
    m9t08_00_odBoxOk 6
      ⟨1017, 1018, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_28 :
    m9t08_00_odBoxOk 6
      ⟨1018, 1019, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_29 :
    m9t08_00_odBoxOk 6
      ⟨1019, 1020, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_30 :
    m9t08_00_odBoxOk 6
      ⟨1020, 1021, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_31 :
    m9t08_00_odBoxOk 6
      ⟨1021, 1022, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_32 :
    m9t08_00_odBoxOk 6
      ⟨1022, 1023, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_33 :
    m9t08_00_odBoxOk 6
      ⟨1023, 1024, 128, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_34 :
    m9t08_00_odBoxOk 6
      ⟨512, 513, 64, 52, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_35 :
    m9t08_00_odBoxOk 6
      ⟨513, 514, 64, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_36 :
    m9t08_00_odBoxOk 6
      ⟨514, 515, 64, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_37 :
    m9t08_00_odBoxOk 6
      ⟨515, 516, 64, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_38 :
    m9t08_00_odBoxOk 6
      ⟨516, 517, 64, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_39 :
    m9t08_00_odBoxOk 6
      ⟨517, 518, 64, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_40 :
    m9t08_00_odBoxOk 6
      ⟨259, 260, 32, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_41 :
    m9t08_00_odBoxOk 6
      ⟨260, 261, 32, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_42 :
    m9t08_00_odBoxOk 6
      ⟨261, 262, 32, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_43 :
    m9t08_00_odBoxOk 6
      ⟨262, 263, 32, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_44 :
    m9t08_00_odBoxOk 6
      ⟨263, 264, 32, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_45 :
    m9t08_00_odBoxOk 6
      ⟨264, 265, 32, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_46 :
    m9t08_00_odBoxOk 6
      ⟨265, 266, 32, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_47 :
    m9t08_00_odBoxOk 6
      ⟨266, 267, 32, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_48 :
    m9t08_00_odBoxOk 6
      ⟨267, 269, 32, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_49 :
    m9t08_00_odBoxOk 6
      ⟨269, 271, 32, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_50 :
    m9t08_00_odBoxOk 6
      ⟨271, 273, 32, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_51 :
    m9t08_00_odBoxOk 6
      ⟨273, 275, 32, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_52 :
    m9t08_00_odBoxOk 6
      ⟨275, 277, 32, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_53 :
    m9t08_00_odBoxOk 6
      ⟨277, 279, 32, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_54 :
    m9t08_00_odBoxOk 6
      ⟨279, 281, 32, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_55 :
    m9t08_00_odBoxOk 6
      ⟨281, 283, 32, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_56 :
    m9t08_00_odBoxOk 6
      ⟨283, 285, 32, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_57 :
    m9t08_00_odBoxOk 6
      ⟨285, 287, 32, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_58 :
    m9t08_00_odBoxOk 6
      ⟨287, 289, 32, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_59 :
    m9t08_00_odBoxOk 6
      ⟨289, 291, 32, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_60 :
    m9t08_00_odBoxOk 6
      ⟨291, 293, 32, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_61 :
    m9t08_00_odBoxOk 6
      ⟨293, 295, 32, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_62 :
    m9t08_00_odBoxOk 6
      ⟨295, 297, 32, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_63 :
    m9t08_00_odBoxOk 6
      ⟨297, 299, 32, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_64 :
    m9t08_00_odBoxOk 6
      ⟨299, 301, 32, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_65 :
    m9t08_00_odBoxOk 6
      ⟨301, 303, 32, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_66 :
    m9t08_00_odBoxOk 6
      ⟨303, 305, 32, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_67 :
    m9t08_00_odBoxOk 6
      ⟨305, 307, 32, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_68 :
    m9t08_00_odBoxOk 6
      ⟨307, 309, 32, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_69 :
    m9t08_00_odBoxOk 6
      ⟨309, 311, 32, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_70 :
    m9t08_00_odBoxOk 6
      ⟨311, 313, 32, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_71 :
    m9t08_00_odBoxOk 6
      ⟨313, 315, 32, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_72 :
    m9t08_00_odBoxOk 6
      ⟨315, 317, 32, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_73 :
    m9t08_00_odBoxOk 6
      ⟨317, 319, 32, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_74 :
    m9t08_00_odBoxOk 6
      ⟨319, 321, 32, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_75 :
    m9t08_00_odBoxOk 6
      ⟨321, 323, 32, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_76 :
    m9t08_00_odBoxOk 6
      ⟨323, 325, 32, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_77 :
    m9t08_00_odBoxOk 6
      ⟨325, 327, 32, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_78 :
    m9t08_00_odBoxOk 6
      ⟨327, 329, 32, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_79 :
    m9t08_00_odBoxOk 6
      ⟨329, 331, 32, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_80 :
    m9t08_00_odBoxOk 6
      ⟨331, 333, 32, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_81 :
    m9t08_00_odBoxOk 6
      ⟨333, 335, 32, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_82 :
    m9t08_00_odBoxOk 6
      ⟨335, 337, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_83 :
    m9t08_00_odBoxOk 6
      ⟨337, 339, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_84 :
    m9t08_00_odBoxOk 6
      ⟨339, 341, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_85 :
    m9t08_00_odBoxOk 6
      ⟨341, 343, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_86 :
    m9t08_00_odBoxOk 6
      ⟨343, 345, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_87 :
    m9t08_00_odBoxOk 6
      ⟨345, 347, 32, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_88 :
    m9t08_00_odBoxOk 6
      ⟨347, 349, 32, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_89 :
    m9t08_00_odBoxOk 6
      ⟨349, 350, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_90 :
    m9t08_00_odBoxOk 6
      ⟨350, 351, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_91 :
    m9t08_00_odBoxOk 6
      ⟨351, 352, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_92 :
    m9t08_00_odBoxOk 6
      ⟨352, 353, 32, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_93 :
    m9t08_00_odBoxOk 6
      ⟨353, 354, 32, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_94 :
    m9t08_00_odBoxOk 6
      ⟨354, 355, 32, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_95 :
    m9t08_00_odBoxOk 6
      ⟨355, 356, 32, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_96 :
    m9t08_00_odBoxOk 6
      ⟨356, 357, 32, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_97 :
    m9t08_00_odBoxOk 6
      ⟨357, 358, 32, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_98 :
    m9t08_00_odBoxOk 6
      ⟨358, 359, 32, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_99 :
    m9t08_00_odBoxOk 6
      ⟨359, 360, 32, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_100 :
    m9t08_00_odBoxOk 6
      ⟨360, 361, 32, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_101 :
    m9t08_00_odBoxOk 6
      ⟨361, 362, 32, 49, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_102 :
    m9t08_00_odBoxOk 6
      ⟨362, 363, 32, 49, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_103 :
    m9t08_00_odBoxOk 6
      ⟨363, 364, 32, 49, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_104 :
    m9t08_00_odBoxOk 6
      ⟨364, 365, 32, 49, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_105 :
    m9t08_00_odBoxOk 6
      ⟨365, 366, 32, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_106 :
    m9t08_00_odBoxOk 6
      ⟨366, 367, 32, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_107 :
    m9t08_00_odBoxOk 6
      ⟨367, 368, 32, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_108 :
    m9t08_00_odBoxOk 6
      ⟨368, 369, 32, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_109 :
    m9t08_00_odBoxOk 6
      ⟨369, 370, 32, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_110 :
    m9t08_00_odBoxOk 6
      ⟨370, 371, 32, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_111 :
    m9t08_00_odBoxOk 6
      ⟨371, 372, 32, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_112 :
    m9t08_00_odBoxOk 6
      ⟨372, 373, 32, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_113 :
    m9t08_00_odBoxOk 6
      ⟨373, 374, 32, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_114 :
    m9t08_00_odBoxOk 6
      ⟨374, 375, 32, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_115 :
    m9t08_00_odBoxOk 6
      ⟨375, 377, 32, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_116 :
    m9t08_00_odBoxOk 6
      ⟨377, 379, 32, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_117 :
    m9t08_00_odBoxOk 6
      ⟨379, 381, 32, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_118 :
    m9t08_00_odBoxOk 6
      ⟨381, 383, 32, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_119 :
    m9t08_00_odBoxOk 6
      ⟨383, 385, 32, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_120 :
    m9t08_00_odBoxOk 6
      ⟨385, 387, 32, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_121 :
    m9t08_00_odBoxOk 6
      ⟨387, 389, 32, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_122 :
    m9t08_00_odBoxOk 6
      ⟨389, 391, 32, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_123 :
    m9t08_00_odBoxOk 6
      ⟨391, 393, 32, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_124 :
    m9t08_00_odBoxOk 6
      ⟨393, 395, 32, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_125 :
    m9t08_00_odBoxOk 6
      ⟨395, 399, 32, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_126 :
    m9t08_00_odBoxOk 6
      ⟨399, 403, 32, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_127 :
    m9t08_00_odBoxOk 6
      ⟨403, 407, 32, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_128 :
    m9t08_00_odBoxOk 6
      ⟨407, 411, 32, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_129 :
    m9t08_00_odBoxOk 6
      ⟨411, 415, 32, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_130 :
    m9t08_00_odBoxOk 6
      ⟨415, 419, 32, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_131 :
    m9t08_00_odBoxOk 6
      ⟨419, 423, 32, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_132 :
    m9t08_00_odBoxOk 6
      ⟨423, 427, 32, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_133 :
    m9t08_00_odBoxOk 6
      ⟨427, 431, 32, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_134 :
    m9t08_00_odBoxOk 6
      ⟨431, 435, 32, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_135 :
    m9t08_00_odBoxOk 6
      ⟨435, 439, 32, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_136 :
    m9t08_00_odBoxOk 6
      ⟨439, 443, 32, 47, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_137 :
    m9t08_00_odBoxOk 6
      ⟨443, 451, 32, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_138 :
    m9t08_00_odBoxOk 6
      ⟨451, 459, 32, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_139 :
    m9t08_00_odBoxOk 6
      ⟨459, 467, 32, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_140 :
    m9t08_00_odBoxOk 6
      ⟨467, 475, 32, 46, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_141 :
    m9t08_00_odBoxOk 6
      ⟨475, 483, 32, 46, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_142 :
    m9t08_00_odBoxOk 6
      ⟨483, 491, 32, 45, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_143 :
    m9t08_00_odBoxOk 6
      ⟨491, 499, 32, 45, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_144 :
    m9t08_00_odBoxOk 6
      ⟨499, 507, 32, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_145 :
    m9t08_00_odBoxOk 6
      ⟨507, 515, 32, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_146 :
    m9t08_00_odBoxOk 6
      ⟨515, 523, 32, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_147 :
    m9t08_00_odBoxOk 6
      ⟨523, 531, 32, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_148 :
    m9t08_00_odBoxOk 6
      ⟨531, 539, 32, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_149 :
    m9t08_00_odBoxOk 6
      ⟨539, 547, 32, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_150 :
    m9t08_00_odBoxOk 6
      ⟨547, 563, 32, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_151 :
    m9t08_00_odBoxOk 6
      ⟨563, 579, 32, 43, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_152 :
    m9t08_00_odBoxOk 6
      ⟨579, 595, 32, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_153 :
    m9t08_00_odBoxOk 6
      ⟨595, 611, 32, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_154 :
    m9t08_00_odBoxOk 6
      ⟨611, 627, 32, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_155 :
    m9t08_00_odBoxOk 6
      ⟨627, 643, 32, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_156 :
    m9t08_00_odBoxOk 6
      ⟨643, 659, 32, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_157 :
    m9t08_00_odBoxOk 6
      ⟨659, 675, 32, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_158 :
    m9t08_00_odBoxOk 6
      ⟨675, 691, 32, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_159 :
    m9t08_00_odBoxOk 6
      ⟨691, 707, 32, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_160 :
    m9t08_00_odBoxOk 6
      ⟨707, 723, 32, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_161 :
    m9t08_00_odBoxOk 6
      ⟨723, 739, 32, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_162 :
    m9t08_00_odBoxOk 6
      ⟨739, 755, 32, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_163 :
    m9t08_00_odBoxOk 6
      ⟨755, 771, 32, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_164 :
    m9t08_00_odBoxOk 6
      ⟨771, 787, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_165 :
    m9t08_00_odBoxOk 6
      ⟨787, 819, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_166 :
    m9t08_00_odBoxOk 6
      ⟨819, 851, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_167 :
    m9t08_00_odBoxOk 6
      ⟨851, 883, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_168 :
    m9t08_00_odBoxOk 6
      ⟨883, 915, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_169 :
    m9t08_00_odBoxOk 6
      ⟨915, 947, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_170 :
    m9t08_00_odBoxOk 6
      ⟨947, 979, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_171 :
    m9t08_00_odBoxOk 6
      ⟨979, 1011, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_172 :
    m9t08_00_odBoxOk 6
      ⟨1011, 1043, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_173 :
    m9t08_00_odBoxOk 6
      ⟨1043, 1075, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_174 :
    m9t08_00_odBoxOk 6
      ⟨1075, 1107, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_175 :
    m9t08_00_odBoxOk 6
      ⟨1107, 1139, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_176 :
    m9t08_00_odBoxOk 6
      ⟨1139, 1171, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_177 :
    m9t08_00_odBoxOk 6
      ⟨1171, 1203, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_178 :
    m9t08_00_odBoxOk 6
      ⟨1203, 1235, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_179 :
    m9t08_00_odBoxOk 6
      ⟨1235, 1267, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_180 :
    m9t08_00_odBoxOk 6
      ⟨1267, 1299, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_181 :
    m9t08_00_odBoxOk 6
      ⟨1299, 1331, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_182 :
    m9t08_00_odBoxOk 6
      ⟨1331, 1363, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_183 :
    m9t08_00_odBoxOk 6
      ⟨1363, 1427, 32, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_184 :
    m9t08_00_odBoxOk 6
      ⟨1427, 1491, 32, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_185 :
    m9t08_00_odBoxOk 6
      ⟨1491, 1555, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_186 :
    m9t08_00_odBoxOk 6
      ⟨1555, 1619, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_187 :
    m9t08_00_odBoxOk 6
      ⟨1619, 1683, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_188 :
    m9t08_00_odBoxOk 6
      ⟨1683, 1747, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_189 :
    m9t08_00_odBoxOk 6
      ⟨1747, 1811, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_190 :
    m9t08_00_odBoxOk 6
      ⟨3622, 3731, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_191 :
    m9t08_00_odBoxOk 6
      ⟨3731, 3840, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_00_pPos m9t08_00_pNeg m9t08_00_pPosCol m9t08_00_pNegCol
      1030 1032 2796 2797 2000 6
      60 1
      291 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_00_pPos m9t08_00_pNeg m9t08_00_pPosCol m9t08_00_pNegCol
      1030 1032 2796 2797 2000 6
      60 1
      7 1 (m9t08_00_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_59 <|
  hr
private theorem m9t08_00_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_00_pPos m9t08_00_pNeg m9t08_00_pPosCol m9t08_00_pNegCol
      1030 1032 2796 2797 2000 6
      60 1
      385 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_00_pPos m9t08_00_pNeg m9t08_00_pPosCol m9t08_00_pNegCol
      1030 1032 2796 2797 2000 6
      60 1
      291 32 (m9t08_00_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_119 <|
  hr
private theorem m9t08_00_od6_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_00_pPos m9t08_00_pNeg m9t08_00_pPosCol m9t08_00_pNegCol
      1030 1032 2796 2797 2000 6
      60 1
      1267 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_00_pPos m9t08_00_pNeg m9t08_00_pPosCol m9t08_00_pNegCol
      1030 1032 2796 2797 2000 6
      60 1
      385 32 (m9t08_00_od6_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_179 <|
  hr
private theorem m9t08_00_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_00_pPos m9t08_00_pNeg m9t08_00_pPosCol m9t08_00_pNegCol
      1030 1032 2796 2797 2000 6
      60 1
      1267 32 m9t08_00_od6_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od6_191 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t08_00_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_00_pPos m9t08_00_pNeg m9t08_00_pPosCol m9t08_00_pNegCol
      1030 1032 2796 2797 2000 6
      60 1
      7 1 m9t08_00_od6_boxes = true :=
  m9t08_00_od6_ok_s0 <|
  m9t08_00_od6_ok_s1 <|
  m9t08_00_od6_ok_s2 <|
  m9t08_00_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
