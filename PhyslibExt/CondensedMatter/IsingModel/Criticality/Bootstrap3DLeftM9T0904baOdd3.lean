/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904baCore

/-!
# Mixed Odd Chunk 3 for `[0.5165,0.51675]x[1.4,1.4005]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t09_04ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t09_04ba_od3_0 :
    m9t09_04ba_odBoxOk 3
      ⟨256, 257, 64, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_1 :
    m9t09_04ba_odBoxOk 3
      ⟨257, 259, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_2 :
    m9t09_04ba_odBoxOk 3
      ⟨259, 263, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_3 :
    m9t09_04ba_odBoxOk 3
      ⟨263, 267, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_4 :
    m9t09_04ba_odBoxOk 3
      ⟨267, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_5 :
    m9t09_04ba_odBoxOk 3
      ⟨271, 275, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_6 :
    m9t09_04ba_odBoxOk 3
      ⟨275, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_7 :
    m9t09_04ba_odBoxOk 3
      ⟨279, 281, 64, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_8 :
    m9t09_04ba_odBoxOk 3
      ⟨281, 283, 64, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_9 :
    m9t09_04ba_odBoxOk 3
      ⟨283, 285, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_10 :
    m9t09_04ba_odBoxOk 3
      ⟨285, 287, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_11 :
    m9t09_04ba_odBoxOk 3
      ⟨287, 289, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_12 :
    m9t09_04ba_odBoxOk 3
      ⟨289, 290, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_13 :
    m9t09_04ba_odBoxOk 3
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_14 :
    m9t09_04ba_odBoxOk 3
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_15 :
    m9t09_04ba_odBoxOk 3
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_16 :
    m9t09_04ba_odBoxOk 3
      ⟨293, 294, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_17 :
    m9t09_04ba_odBoxOk 3
      ⟨294, 295, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_18 :
    m9t09_04ba_odBoxOk 3
      ⟨295, 296, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_19 :
    m9t09_04ba_odBoxOk 3
      ⟨592, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_20 :
    m9t09_04ba_odBoxOk 3
      ⟨593, 594, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_21 :
    m9t09_04ba_odBoxOk 3
      ⟨594, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_22 :
    m9t09_04ba_odBoxOk 3
      ⟨595, 596, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_23 :
    m9t09_04ba_odBoxOk 3
      ⟨596, 597, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_24 :
    m9t09_04ba_odBoxOk 3
      ⟨597, 598, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_25 :
    m9t09_04ba_odBoxOk 3
      ⟨598, 599, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_26 :
    m9t09_04ba_odBoxOk 3
      ⟨599, 601, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_27 :
    m9t09_04ba_odBoxOk 3
      ⟨601, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_28 :
    m9t09_04ba_odBoxOk 3
      ⟨603, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_29 :
    m9t09_04ba_odBoxOk 3
      ⟨605, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_30 :
    m9t09_04ba_odBoxOk 3
      ⟨607, 609, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_31 :
    m9t09_04ba_odBoxOk 3
      ⟨609, 611, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_32 :
    m9t09_04ba_odBoxOk 3
      ⟨611, 615, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_33 :
    m9t09_04ba_odBoxOk 3
      ⟨615, 619, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_34 :
    m9t09_04ba_odBoxOk 3
      ⟨619, 623, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_35 :
    m9t09_04ba_odBoxOk 3
      ⟨623, 627, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_36 :
    m9t09_04ba_odBoxOk 3
      ⟨627, 631, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_37 :
    m9t09_04ba_odBoxOk 3
      ⟨631, 635, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_38 :
    m9t09_04ba_odBoxOk 3
      ⟨635, 643, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_39 :
    m9t09_04ba_odBoxOk 3
      ⟨643, 651, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_40 :
    m9t09_04ba_odBoxOk 3
      ⟨651, 659, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_41 :
    m9t09_04ba_odBoxOk 3
      ⟨659, 667, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_42 :
    m9t09_04ba_odBoxOk 3
      ⟨667, 675, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_43 :
    m9t09_04ba_odBoxOk 3
      ⟨675, 683, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_44 :
    m9t09_04ba_odBoxOk 3
      ⟨683, 691, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_45 :
    m9t09_04ba_odBoxOk 3
      ⟨691, 699, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_46 :
    m9t09_04ba_odBoxOk 3
      ⟨699, 715, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_47 :
    m9t09_04ba_odBoxOk 3
      ⟨715, 731, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_48 :
    m9t09_04ba_odBoxOk 3
      ⟨731, 747, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_49 :
    m9t09_04ba_odBoxOk 3
      ⟨747, 763, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_50 :
    m9t09_04ba_odBoxOk 3
      ⟨763, 779, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_51 :
    m9t09_04ba_odBoxOk 3
      ⟨779, 795, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_52 :
    m9t09_04ba_odBoxOk 3
      ⟨795, 811, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_53 :
    m9t09_04ba_odBoxOk 3
      ⟨811, 827, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_54 :
    m9t09_04ba_odBoxOk 3
      ⟨827, 843, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_55 :
    m9t09_04ba_odBoxOk 3
      ⟨843, 859, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_56 :
    m9t09_04ba_odBoxOk 3
      ⟨859, 875, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_57 :
    m9t09_04ba_odBoxOk 3
      ⟨875, 891, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_58 :
    m9t09_04ba_odBoxOk 3
      ⟨891, 907, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_59 :
    m9t09_04ba_odBoxOk 3
      ⟨907, 923, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_60 :
    m9t09_04ba_odBoxOk 3
      ⟨923, 955, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_61 :
    m9t09_04ba_odBoxOk 3
      ⟨955, 987, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_62 :
    m9t09_04ba_odBoxOk 3
      ⟨987, 1019, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_63 :
    m9t09_04ba_odBoxOk 3
      ⟨1019, 1051, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_64 :
    m9t09_04ba_odBoxOk 3
      ⟨1051, 1083, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_65 :
    m9t09_04ba_odBoxOk 3
      ⟨1083, 1115, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_66 :
    m9t09_04ba_odBoxOk 3
      ⟨1115, 1147, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_67 :
    m9t09_04ba_odBoxOk 3
      ⟨1147, 1179, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_68 :
    m9t09_04ba_odBoxOk 3
      ⟨1179, 1211, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_69 :
    m9t09_04ba_odBoxOk 3
      ⟨1211, 1243, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_70 :
    m9t09_04ba_odBoxOk 3
      ⟨1243, 1275, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_71 :
    m9t09_04ba_odBoxOk 3
      ⟨1275, 1307, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_72 :
    m9t09_04ba_odBoxOk 3
      ⟨1307, 1339, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_73 :
    m9t09_04ba_odBoxOk 3
      ⟨1339, 1371, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_74 :
    m9t09_04ba_odBoxOk 3
      ⟨1371, 1403, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_75 :
    m9t09_04ba_odBoxOk 3
      ⟨1403, 1435, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_76 :
    m9t09_04ba_odBoxOk 3
      ⟨1435, 1467, 128, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_77 :
    m9t09_04ba_odBoxOk 3
      ⟨1467, 1499, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_78 :
    m9t09_04ba_odBoxOk 3
      ⟨1499, 1531, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_79 :
    m9t09_04ba_odBoxOk 3
      ⟨1531, 1563, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_80 :
    m9t09_04ba_odBoxOk 3
      ⟨1563, 1595, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_81 :
    m9t09_04ba_odBoxOk 3
      ⟨1595, 1627, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_82 :
    m9t09_04ba_odBoxOk 3
      ⟨1627, 1659, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_83 :
    m9t09_04ba_odBoxOk 3
      ⟨1659, 1691, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_84 :
    m9t09_04ba_odBoxOk 3
      ⟨1691, 1723, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_85 :
    m9t09_04ba_odBoxOk 3
      ⟨1723, 1755, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_86 :
    m9t09_04ba_odBoxOk 3
      ⟨1755, 1787, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_87 :
    m9t09_04ba_odBoxOk 3
      ⟨1787, 1819, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_88 :
    m9t09_04ba_odBoxOk 3
      ⟨1819, 1851, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_89 :
    m9t09_04ba_odBoxOk 3
      ⟨1851, 1883, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_90 :
    m9t09_04ba_odBoxOk 3
      ⟨1883, 1947, 128, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_91 :
    m9t09_04ba_odBoxOk 3
      ⟨1947, 2011, 128, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_92 :
    m9t09_04ba_odBoxOk 3
      ⟨2011, 2075, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_93 :
    m9t09_04ba_odBoxOk 3
      ⟨2075, 2139, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_94 :
    m9t09_04ba_odBoxOk 3
      ⟨2139, 2203, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_95 :
    m9t09_04ba_odBoxOk 3
      ⟨2203, 2267, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_96 :
    m9t09_04ba_odBoxOk 3
      ⟨2267, 2331, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_97 :
    m9t09_04ba_odBoxOk 3
      ⟨2331, 2395, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_98 :
    m9t09_04ba_odBoxOk 3
      ⟨2395, 2459, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_99 :
    m9t09_04ba_odBoxOk 3
      ⟨2459, 2523, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_100 :
    m9t09_04ba_odBoxOk 3
      ⟨2523, 2587, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_101 :
    m9t09_04ba_odBoxOk 3
      ⟨2587, 2651, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_102 :
    m9t09_04ba_odBoxOk 3
      ⟨2651, 2715, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_103 :
    m9t09_04ba_odBoxOk 3
      ⟨2715, 2779, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_104 :
    m9t09_04ba_odBoxOk 3
      ⟨2779, 2907, 128, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_105 :
    m9t09_04ba_odBoxOk 3
      ⟨2907, 3035, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_106 :
    m9t09_04ba_odBoxOk 3
      ⟨3035, 3163, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_107 :
    m9t09_04ba_odBoxOk 3
      ⟨3163, 3291, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_108 :
    m9t09_04ba_odBoxOk 3
      ⟨3291, 3419, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_109 :
    m9t09_04ba_odBoxOk 3
      ⟨3419, 3547, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_110 :
    m9t09_04ba_odBoxOk 3
      ⟨3547, 3675, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_111 :
    m9t09_04ba_odBoxOk 3
      ⟨3675, 3803, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_112 :
    m9t09_04ba_odBoxOk 3
      ⟨3803, 3931, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_113 :
    m9t09_04ba_odBoxOk 3
      ⟨3931, 4059, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_114 :
    m9t09_04ba_odBoxOk 3
      ⟨4059, 4187, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_115 :
    m9t09_04ba_odBoxOk 3
      ⟨4187, 4315, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_116 :
    m9t09_04ba_odBoxOk 3
      ⟨4315, 4443, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_117 :
    m9t09_04ba_odBoxOk 3
      ⟨4443, 4571, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_118 :
    m9t09_04ba_odBoxOk 3
      ⟨4571, 4827, 128, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_119 :
    m9t09_04ba_odBoxOk 3
      ⟨4827, 5083, 128, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_120 :
    m9t09_04ba_odBoxOk 3
      ⟨5083, 5339, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_121 :
    m9t09_04ba_odBoxOk 3
      ⟨5339, 5595, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_122 :
    m9t09_04ba_odBoxOk 3
      ⟨5595, 5851, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_123 :
    m9t09_04ba_odBoxOk 3
      ⟨5851, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04ba_pPos m9t09_04ba_pNeg m9t09_04ba_pPosCol m9t09_04ba_pNegCol
      2066 2067 5600 5602 4000 3
      48 1
      923 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04ba_pPos m9t09_04ba_pNeg m9t09_04ba_pPosCol m9t09_04ba_pNegCol
      2066 2067 5600 5602 4000 3
      48 1
      4 1 (m9t09_04ba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_59 <|
  hr
private theorem m9t09_04ba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04ba_pPos m9t09_04ba_pNeg m9t09_04ba_pPosCol m9t09_04ba_pNegCol
      2066 2067 5600 5602 4000 3
      48 1
      5083 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04ba_pPos m9t09_04ba_pNeg m9t09_04ba_pPosCol m9t09_04ba_pNegCol
      2066 2067 5600 5602 4000 3
      48 1
      923 128 (m9t09_04ba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_119 <|
  hr
private theorem m9t09_04ba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04ba_pPos m9t09_04ba_pNeg m9t09_04ba_pPosCol m9t09_04ba_pNegCol
      2066 2067 5600 5602 4000 3
      48 1
      5083 128 m9t09_04ba_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od3_123 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t09_04ba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04ba_pPos m9t09_04ba_pNeg m9t09_04ba_pPosCol m9t09_04ba_pNegCol
      2066 2067 5600 5602 4000 3
      48 1
      4 1 m9t09_04ba_od3_boxes = true :=
  m9t09_04ba_od3_ok_s0 <|
  m9t09_04ba_od3_ok_s1 <|
  m9t09_04ba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
