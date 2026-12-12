/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A17bababCore

/-!
# Mixed Odd Chunk 1 for `[0.512,0.512375]x[1.289375,1.29]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m7a_17babab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_17babab_od1_0 :
    m7a_17babab_odBoxOk 1
      ⟨128, 129, 64, 46, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_1 :
    m7a_17babab_odBoxOk 1
      ⟨129, 131, 64, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_2 :
    m7a_17babab_odBoxOk 1
      ⟨131, 135, 64, 46, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_3 :
    m7a_17babab_odBoxOk 1
      ⟨135, 139, 64, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_4 :
    m7a_17babab_odBoxOk 1
      ⟨139, 143, 64, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_5 :
    m7a_17babab_odBoxOk 1
      ⟨143, 147, 64, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_6 :
    m7a_17babab_odBoxOk 1
      ⟨147, 151, 64, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_7 :
    m7a_17babab_odBoxOk 1
      ⟨151, 155, 64, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_8 :
    m7a_17babab_odBoxOk 1
      ⟨155, 163, 64, 46, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_9 :
    m7a_17babab_odBoxOk 1
      ⟨163, 167, 64, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_10 :
    m7a_17babab_odBoxOk 1
      ⟨167, 171, 64, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_11 :
    m7a_17babab_odBoxOk 1
      ⟨171, 175, 64, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_12 :
    m7a_17babab_odBoxOk 1
      ⟨175, 179, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_13 :
    m7a_17babab_odBoxOk 1
      ⟨179, 183, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_14 :
    m7a_17babab_odBoxOk 1
      ⟨183, 187, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_15 :
    m7a_17babab_odBoxOk 1
      ⟨187, 191, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_16 :
    m7a_17babab_odBoxOk 1
      ⟨191, 199, 64, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_17 :
    m7a_17babab_odBoxOk 1
      ⟨199, 207, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_18 :
    m7a_17babab_odBoxOk 1
      ⟨207, 215, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_19 :
    m7a_17babab_odBoxOk 1
      ⟨215, 223, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_20 :
    m7a_17babab_odBoxOk 1
      ⟨223, 231, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_21 :
    m7a_17babab_odBoxOk 1
      ⟨231, 239, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_22 :
    m7a_17babab_odBoxOk 1
      ⟨239, 247, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_23 :
    m7a_17babab_odBoxOk 1
      ⟨247, 255, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_24 :
    m7a_17babab_odBoxOk 1
      ⟨255, 263, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_25 :
    m7a_17babab_odBoxOk 1
      ⟨263, 271, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_26 :
    m7a_17babab_odBoxOk 1
      ⟨271, 279, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_27 :
    m7a_17babab_odBoxOk 1
      ⟨279, 287, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_28 :
    m7a_17babab_odBoxOk 1
      ⟨287, 295, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_29 :
    m7a_17babab_odBoxOk 1
      ⟨295, 303, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_30 :
    m7a_17babab_odBoxOk 1
      ⟨303, 311, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_31 :
    m7a_17babab_odBoxOk 1
      ⟨311, 319, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_32 :
    m7a_17babab_odBoxOk 1
      ⟨319, 327, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_33 :
    m7a_17babab_odBoxOk 1
      ⟨327, 335, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_34 :
    m7a_17babab_odBoxOk 1
      ⟨335, 343, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_35 :
    m7a_17babab_odBoxOk 1
      ⟨343, 351, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_36 :
    m7a_17babab_odBoxOk 1
      ⟨351, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_37 :
    m7a_17babab_odBoxOk 1
      ⟨359, 367, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_38 :
    m7a_17babab_odBoxOk 1
      ⟨367, 375, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_39 :
    m7a_17babab_odBoxOk 1
      ⟨375, 379, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_40 :
    m7a_17babab_odBoxOk 1
      ⟨379, 383, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_41 :
    m7a_17babab_odBoxOk 1
      ⟨383, 387, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_42 :
    m7a_17babab_odBoxOk 1
      ⟨387, 391, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_43 :
    m7a_17babab_odBoxOk 1
      ⟨391, 395, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_44 :
    m7a_17babab_odBoxOk 1
      ⟨395, 399, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_45 :
    m7a_17babab_odBoxOk 1
      ⟨399, 403, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_46 :
    m7a_17babab_odBoxOk 1
      ⟨403, 407, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_47 :
    m7a_17babab_odBoxOk 1
      ⟨407, 411, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_48 :
    m7a_17babab_odBoxOk 1
      ⟨411, 415, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_49 :
    m7a_17babab_odBoxOk 1
      ⟨415, 419, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_50 :
    m7a_17babab_odBoxOk 1
      ⟨419, 423, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_51 :
    m7a_17babab_odBoxOk 1
      ⟨423, 427, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_52 :
    m7a_17babab_odBoxOk 1
      ⟨427, 431, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_53 :
    m7a_17babab_odBoxOk 1
      ⟨431, 435, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_54 :
    m7a_17babab_odBoxOk 1
      ⟨435, 439, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_55 :
    m7a_17babab_odBoxOk 1
      ⟨439, 443, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_56 :
    m7a_17babab_odBoxOk 1
      ⟨443, 447, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_57 :
    m7a_17babab_odBoxOk 1
      ⟨447, 451, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_58 :
    m7a_17babab_odBoxOk 1
      ⟨451, 455, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_59 :
    m7a_17babab_odBoxOk 1
      ⟨455, 459, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_60 :
    m7a_17babab_odBoxOk 1
      ⟨459, 463, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_61 :
    m7a_17babab_odBoxOk 1
      ⟨463, 467, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_62 :
    m7a_17babab_odBoxOk 1
      ⟨467, 475, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_63 :
    m7a_17babab_odBoxOk 1
      ⟨475, 483, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_64 :
    m7a_17babab_odBoxOk 1
      ⟨483, 491, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_65 :
    m7a_17babab_odBoxOk 1
      ⟨491, 499, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_66 :
    m7a_17babab_odBoxOk 1
      ⟨499, 507, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_67 :
    m7a_17babab_odBoxOk 1
      ⟨507, 515, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_68 :
    m7a_17babab_odBoxOk 1
      ⟨515, 523, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_69 :
    m7a_17babab_odBoxOk 1
      ⟨523, 531, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_70 :
    m7a_17babab_odBoxOk 1
      ⟨531, 539, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_71 :
    m7a_17babab_odBoxOk 1
      ⟨539, 547, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_72 :
    m7a_17babab_odBoxOk 1
      ⟨547, 555, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_73 :
    m7a_17babab_odBoxOk 1
      ⟨555, 563, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_74 :
    m7a_17babab_odBoxOk 1
      ⟨563, 571, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_75 :
    m7a_17babab_odBoxOk 1
      ⟨571, 579, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_76 :
    m7a_17babab_odBoxOk 1
      ⟨579, 587, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_77 :
    m7a_17babab_odBoxOk 1
      ⟨587, 603, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_78 :
    m7a_17babab_odBoxOk 1
      ⟨603, 619, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_79 :
    m7a_17babab_odBoxOk 1
      ⟨619, 635, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_80 :
    m7a_17babab_odBoxOk 1
      ⟨635, 651, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_81 :
    m7a_17babab_odBoxOk 1
      ⟨651, 667, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_82 :
    m7a_17babab_odBoxOk 1
      ⟨667, 683, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_83 :
    m7a_17babab_odBoxOk 1
      ⟨683, 699, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_84 :
    m7a_17babab_odBoxOk 1
      ⟨699, 715, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_85 :
    m7a_17babab_odBoxOk 1
      ⟨715, 731, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_86 :
    m7a_17babab_odBoxOk 1
      ⟨731, 747, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_87 :
    m7a_17babab_odBoxOk 1
      ⟨747, 763, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_88 :
    m7a_17babab_odBoxOk 1
      ⟨763, 795, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_89 :
    m7a_17babab_odBoxOk 1
      ⟨795, 827, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_90 :
    m7a_17babab_odBoxOk 1
      ⟨827, 859, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_91 :
    m7a_17babab_odBoxOk 1
      ⟨859, 891, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_92 :
    m7a_17babab_odBoxOk 1
      ⟨891, 923, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_93 :
    m7a_17babab_odBoxOk 1
      ⟨923, 955, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_94 :
    m7a_17babab_odBoxOk 1
      ⟨955, 987, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_95 :
    m7a_17babab_odBoxOk 1
      ⟨987, 1019, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_96 :
    m7a_17babab_odBoxOk 1
      ⟨1019, 1051, 64, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_97 :
    m7a_17babab_odBoxOk 1
      ⟨1051, 1115, 64, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_98 :
    m7a_17babab_odBoxOk 1
      ⟨1115, 1179, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_99 :
    m7a_17babab_odBoxOk 1
      ⟨1179, 1243, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_100 :
    m7a_17babab_odBoxOk 1
      ⟨1243, 1307, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_101 :
    m7a_17babab_odBoxOk 1
      ⟨1307, 1371, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_102 :
    m7a_17babab_odBoxOk 1
      ⟨1371, 1435, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_103 :
    m7a_17babab_odBoxOk 1
      ⟨1435, 1499, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_104 :
    m7a_17babab_odBoxOk 1
      ⟨1499, 1563, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_105 :
    m7a_17babab_odBoxOk 1
      ⟨1563, 1627, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_106 :
    m7a_17babab_odBoxOk 1
      ⟨1627, 1755, 64, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_107 :
    m7a_17babab_odBoxOk 1
      ⟨1755, 1883, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_108 :
    m7a_17babab_odBoxOk 1
      ⟨1883, 2011, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_109 :
    m7a_17babab_odBoxOk 1
      ⟨2011, 2139, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_110 :
    m7a_17babab_odBoxOk 1
      ⟨2139, 2267, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_111 :
    m7a_17babab_odBoxOk 1
      ⟨2267, 2395, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_112 :
    m7a_17babab_odBoxOk 1
      ⟨2395, 2523, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_113 :
    m7a_17babab_odBoxOk 1
      ⟨2523, 2651, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_114 :
    m7a_17babab_odBoxOk 1
      ⟨2651, 2779, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_115 :
    m7a_17babab_odBoxOk 1
      ⟨2779, 3035, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_116 :
    m7a_17babab_odBoxOk 1
      ⟨3035, 3072, 64, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babab_pPos m7a_17babab_pNeg m7a_17babab_pPosCol m7a_17babab_pNegCol
      4096 4099 10315 10320 8000 1
      48 1
      459 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babab_pPos m7a_17babab_pNeg m7a_17babab_pPosCol m7a_17babab_pNegCol
      4096 4099 10315 10320 8000 1
      48 1
      2 1 (m7a_17babab_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_59 <|
  hr
private theorem m7a_17babab_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babab_pPos m7a_17babab_pNeg m7a_17babab_pPosCol m7a_17babab_pNegCol
      4096 4099 10315 10320 8000 1
      48 1
      459 64 m7a_17babab_od1_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od1_116 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_17babab_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babab_pPos m7a_17babab_pNeg m7a_17babab_pPosCol m7a_17babab_pNegCol
      4096 4099 10315 10320 8000 1
      48 1
      2 1 m7a_17babab_od1_boxes = true :=
  m7a_17babab_od1_ok_s0 <|
  m7a_17babab_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
