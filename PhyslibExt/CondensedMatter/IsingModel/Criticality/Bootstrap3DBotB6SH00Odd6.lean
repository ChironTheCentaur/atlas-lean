/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH00Core

/-!
# Mixed Odd Chunk 6 for `[0.517,0.51735]x[1.397,1.39725]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b6sh_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sh_00_od6_0 :
    b6sh_00_odBoxOk 6
      ⟨112, 113, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_1 :
    b6sh_00_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_2 :
    b6sh_00_odBoxOk 6
      ⟨57, 58, 8, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_3 :
    b6sh_00_odBoxOk 6
      ⟨58, 59, 8, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_4 :
    b6sh_00_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_5 :
    b6sh_00_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_6 :
    b6sh_00_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_7 :
    b6sh_00_odBoxOk 6
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_8 :
    b6sh_00_odBoxOk 6
      ⟨122, 123, 16, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_9 :
    b6sh_00_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_10 :
    b6sh_00_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_11 :
    b6sh_00_odBoxOk 6
      ⟨248, 249, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_12 :
    b6sh_00_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_13 :
    b6sh_00_odBoxOk 6
      ⟨250, 251, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_14 :
    b6sh_00_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_15 :
    b6sh_00_odBoxOk 6
      ⟨503, 504, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_16 :
    b6sh_00_odBoxOk 6
      ⟨504, 505, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_17 :
    b6sh_00_odBoxOk 6
      ⟨505, 506, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_18 :
    b6sh_00_odBoxOk 6
      ⟨506, 507, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_19 :
    b6sh_00_odBoxOk 6
      ⟨1014, 1015, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_20 :
    b6sh_00_odBoxOk 6
      ⟨1015, 1016, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_21 :
    b6sh_00_odBoxOk 6
      ⟨1016, 1017, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_22 :
    b6sh_00_odBoxOk 6
      ⟨1017, 1018, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_23 :
    b6sh_00_odBoxOk 6
      ⟨1018, 1019, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_24 :
    b6sh_00_odBoxOk 6
      ⟨1019, 1020, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_25 :
    b6sh_00_odBoxOk 6
      ⟨510, 511, 64, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_26 :
    b6sh_00_odBoxOk 6
      ⟨511, 512, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_27 :
    b6sh_00_odBoxOk 6
      ⟨512, 513, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_28 :
    b6sh_00_odBoxOk 6
      ⟨513, 514, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_29 :
    b6sh_00_odBoxOk 6
      ⟨257, 258, 32, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_30 :
    b6sh_00_odBoxOk 6
      ⟨258, 259, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_31 :
    b6sh_00_odBoxOk 6
      ⟨259, 260, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_32 :
    b6sh_00_odBoxOk 6
      ⟨260, 261, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_33 :
    b6sh_00_odBoxOk 6
      ⟨261, 262, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_34 :
    b6sh_00_odBoxOk 6
      ⟨262, 263, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_35 :
    b6sh_00_odBoxOk 6
      ⟨263, 265, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_36 :
    b6sh_00_odBoxOk 6
      ⟨265, 267, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_37 :
    b6sh_00_odBoxOk 6
      ⟨267, 269, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_38 :
    b6sh_00_odBoxOk 6
      ⟨269, 271, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_39 :
    b6sh_00_odBoxOk 6
      ⟨271, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_40 :
    b6sh_00_odBoxOk 6
      ⟨273, 275, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_41 :
    b6sh_00_odBoxOk 6
      ⟨275, 277, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_42 :
    b6sh_00_odBoxOk 6
      ⟨277, 279, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_43 :
    b6sh_00_odBoxOk 6
      ⟨279, 281, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_44 :
    b6sh_00_odBoxOk 6
      ⟨281, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_45 :
    b6sh_00_odBoxOk 6
      ⟨283, 287, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_46 :
    b6sh_00_odBoxOk 6
      ⟨287, 291, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_47 :
    b6sh_00_odBoxOk 6
      ⟨291, 295, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_48 :
    b6sh_00_odBoxOk 6
      ⟨295, 299, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_49 :
    b6sh_00_odBoxOk 6
      ⟨299, 303, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_50 :
    b6sh_00_odBoxOk 6
      ⟨303, 307, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_51 :
    b6sh_00_odBoxOk 6
      ⟨307, 311, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_52 :
    b6sh_00_odBoxOk 6
      ⟨311, 315, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_53 :
    b6sh_00_odBoxOk 6
      ⟨315, 319, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_54 :
    b6sh_00_odBoxOk 6
      ⟨319, 323, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_55 :
    b6sh_00_odBoxOk 6
      ⟨323, 327, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_56 :
    b6sh_00_odBoxOk 6
      ⟨327, 331, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_57 :
    b6sh_00_odBoxOk 6
      ⟨331, 335, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_58 :
    b6sh_00_odBoxOk 6
      ⟨335, 339, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_59 :
    b6sh_00_odBoxOk 6
      ⟨339, 343, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_60 :
    b6sh_00_odBoxOk 6
      ⟨343, 347, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_61 :
    b6sh_00_odBoxOk 6
      ⟨347, 349, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_62 :
    b6sh_00_odBoxOk 6
      ⟨349, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_63 :
    b6sh_00_odBoxOk 6
      ⟨351, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_64 :
    b6sh_00_odBoxOk 6
      ⟨353, 355, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_65 :
    b6sh_00_odBoxOk 6
      ⟨355, 357, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_66 :
    b6sh_00_odBoxOk 6
      ⟨357, 359, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_67 :
    b6sh_00_odBoxOk 6
      ⟨359, 361, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_68 :
    b6sh_00_odBoxOk 6
      ⟨361, 363, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_69 :
    b6sh_00_odBoxOk 6
      ⟨363, 365, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_70 :
    b6sh_00_odBoxOk 6
      ⟨365, 367, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_71 :
    b6sh_00_odBoxOk 6
      ⟨367, 369, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_72 :
    b6sh_00_odBoxOk 6
      ⟨369, 371, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_73 :
    b6sh_00_odBoxOk 6
      ⟨371, 373, 32, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_74 :
    b6sh_00_odBoxOk 6
      ⟨373, 374, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_75 :
    b6sh_00_odBoxOk 6
      ⟨374, 375, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_76 :
    b6sh_00_odBoxOk 6
      ⟨375, 376, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_77 :
    b6sh_00_odBoxOk 6
      ⟨376, 377, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_78 :
    b6sh_00_odBoxOk 6
      ⟨377, 378, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_79 :
    b6sh_00_odBoxOk 6
      ⟨378, 379, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_80 :
    b6sh_00_odBoxOk 6
      ⟨379, 380, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_81 :
    b6sh_00_odBoxOk 6
      ⟨380, 381, 32, 37, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_82 :
    b6sh_00_odBoxOk 6
      ⟨762, 763, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_83 :
    b6sh_00_odBoxOk 6
      ⟨763, 764, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_84 :
    b6sh_00_odBoxOk 6
      ⟨764, 765, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_85 :
    b6sh_00_odBoxOk 6
      ⟨765, 766, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_86 :
    b6sh_00_odBoxOk 6
      ⟨766, 767, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_87 :
    b6sh_00_odBoxOk 6
      ⟨767, 768, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_88 :
    b6sh_00_odBoxOk 6
      ⟨768, 769, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_89 :
    b6sh_00_odBoxOk 6
      ⟨769, 770, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_90 :
    b6sh_00_odBoxOk 6
      ⟨770, 771, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_91 :
    b6sh_00_odBoxOk 6
      ⟨771, 772, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_92 :
    b6sh_00_odBoxOk 6
      ⟨772, 773, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_93 :
    b6sh_00_odBoxOk 6
      ⟨773, 775, 64, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_94 :
    b6sh_00_odBoxOk 6
      ⟨775, 777, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_95 :
    b6sh_00_odBoxOk 6
      ⟨777, 779, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_96 :
    b6sh_00_odBoxOk 6
      ⟨779, 781, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_97 :
    b6sh_00_odBoxOk 6
      ⟨781, 783, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_98 :
    b6sh_00_odBoxOk 6
      ⟨783, 785, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_99 :
    b6sh_00_odBoxOk 6
      ⟨785, 787, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_100 :
    b6sh_00_odBoxOk 6
      ⟨787, 791, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_101 :
    b6sh_00_odBoxOk 6
      ⟨791, 795, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_102 :
    b6sh_00_odBoxOk 6
      ⟨795, 799, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_103 :
    b6sh_00_odBoxOk 6
      ⟨799, 803, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_104 :
    b6sh_00_odBoxOk 6
      ⟨803, 807, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_105 :
    b6sh_00_odBoxOk 6
      ⟨807, 811, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_106 :
    b6sh_00_odBoxOk 6
      ⟨811, 815, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_107 :
    b6sh_00_odBoxOk 6
      ⟨815, 819, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_108 :
    b6sh_00_odBoxOk 6
      ⟨819, 827, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_109 :
    b6sh_00_odBoxOk 6
      ⟨827, 835, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_110 :
    b6sh_00_odBoxOk 6
      ⟨835, 843, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_111 :
    b6sh_00_odBoxOk 6
      ⟨843, 851, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_112 :
    b6sh_00_odBoxOk 6
      ⟨851, 859, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_113 :
    b6sh_00_odBoxOk 6
      ⟨859, 867, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_114 :
    b6sh_00_odBoxOk 6
      ⟨867, 875, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_115 :
    b6sh_00_odBoxOk 6
      ⟨875, 883, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_116 :
    b6sh_00_odBoxOk 6
      ⟨883, 891, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_117 :
    b6sh_00_odBoxOk 6
      ⟨891, 899, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_118 :
    b6sh_00_odBoxOk 6
      ⟨899, 915, 64, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_119 :
    b6sh_00_odBoxOk 6
      ⟨915, 931, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_120 :
    b6sh_00_odBoxOk 6
      ⟨931, 947, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_121 :
    b6sh_00_odBoxOk 6
      ⟨947, 963, 64, 34, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_122 :
    b6sh_00_odBoxOk 6
      ⟨963, 979, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_123 :
    b6sh_00_odBoxOk 6
      ⟨979, 995, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_124 :
    b6sh_00_odBoxOk 6
      ⟨995, 1011, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_125 :
    b6sh_00_odBoxOk 6
      ⟨1011, 1027, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_126 :
    b6sh_00_odBoxOk 6
      ⟨1027, 1043, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_127 :
    b6sh_00_odBoxOk 6
      ⟨1043, 1059, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_128 :
    b6sh_00_odBoxOk 6
      ⟨1059, 1075, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_129 :
    b6sh_00_odBoxOk 6
      ⟨1075, 1091, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_130 :
    b6sh_00_odBoxOk 6
      ⟨1091, 1123, 64, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_131 :
    b6sh_00_odBoxOk 6
      ⟨1123, 1155, 64, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_132 :
    b6sh_00_odBoxOk 6
      ⟨1155, 1187, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_133 :
    b6sh_00_odBoxOk 6
      ⟨1187, 1219, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_134 :
    b6sh_00_odBoxOk 6
      ⟨1219, 1251, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_135 :
    b6sh_00_odBoxOk 6
      ⟨1251, 1283, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_136 :
    b6sh_00_odBoxOk 6
      ⟨1283, 1315, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_137 :
    b6sh_00_odBoxOk 6
      ⟨1315, 1347, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_138 :
    b6sh_00_odBoxOk 6
      ⟨1347, 1379, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_139 :
    b6sh_00_odBoxOk 6
      ⟨1379, 1411, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_140 :
    b6sh_00_odBoxOk 6
      ⟨1411, 1443, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_141 :
    b6sh_00_odBoxOk 6
      ⟨1443, 1475, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_142 :
    b6sh_00_odBoxOk 6
      ⟨1475, 1507, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_143 :
    b6sh_00_odBoxOk 6
      ⟨1507, 1539, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_144 :
    b6sh_00_odBoxOk 6
      ⟨1539, 1603, 64, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_145 :
    b6sh_00_odBoxOk 6
      ⟨1603, 1667, 64, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_146 :
    b6sh_00_odBoxOk 6
      ⟨1667, 1731, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_147 :
    b6sh_00_odBoxOk 6
      ⟨1731, 1795, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_148 :
    b6sh_00_odBoxOk 6
      ⟨1795, 1859, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_149 :
    b6sh_00_odBoxOk 6
      ⟨1859, 1923, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_150 :
    b6sh_00_odBoxOk 6
      ⟨1923, 1987, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_151 :
    b6sh_00_odBoxOk 6
      ⟨1987, 2051, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_152 :
    b6sh_00_odBoxOk 6
      ⟨2051, 2115, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_153 :
    b6sh_00_odBoxOk 6
      ⟨2115, 2179, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_154 :
    b6sh_00_odBoxOk 6
      ⟨2179, 2243, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_155 :
    b6sh_00_odBoxOk 6
      ⟨2243, 2307, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_156 :
    b6sh_00_odBoxOk 6
      ⟨2307, 2371, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_157 :
    b6sh_00_odBoxOk 6
      ⟨2371, 2435, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_158 :
    b6sh_00_odBoxOk 6
      ⟨2435, 2499, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_159 :
    b6sh_00_odBoxOk 6
      ⟨2499, 2627, 64, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_160 :
    b6sh_00_odBoxOk 6
      ⟨2627, 2755, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_161 :
    b6sh_00_odBoxOk 6
      ⟨2755, 2883, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_162 :
    b6sh_00_odBoxOk 6
      ⟨5766, 5955, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_163 :
    b6sh_00_odBoxOk 6
      ⟨5955, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_00_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_00_pPos b6sh_00_pNeg b6sh_00_pPosCol b6sh_00_pNegCol
      10340 10347 27940 27945 20000 6
      48 1
      343 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_00_pPos b6sh_00_pNeg b6sh_00_pPosCol b6sh_00_pNegCol
      10340 10347 27940 27945 20000 6
      48 1
      7 1 (b6sh_00_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_59 <|
  hr
private theorem b6sh_00_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_00_pPos b6sh_00_pNeg b6sh_00_pPosCol b6sh_00_pNegCol
      10340 10347 27940 27945 20000 6
      48 1
      931 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_00_pPos b6sh_00_pNeg b6sh_00_pPosCol b6sh_00_pNegCol
      10340 10347 27940 27945 20000 6
      48 1
      343 32 (b6sh_00_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_119 <|
  hr
private theorem b6sh_00_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_00_pPos b6sh_00_pNeg b6sh_00_pPosCol b6sh_00_pNegCol
      10340 10347 27940 27945 20000 6
      48 1
      931 64 b6sh_00_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_00_od6_163 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6sh_00_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_00_pPos b6sh_00_pNeg b6sh_00_pPosCol b6sh_00_pNegCol
      10340 10347 27940 27945 20000 6
      48 1
      7 1 b6sh_00_od6_boxes = true :=
  b6sh_00_od6_ok_s0 <|
  b6sh_00_od6_ok_s1 <|
  b6sh_00_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
