/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbbbaCore

/-!
# Mixed Odd Chunk 1 for `[0.5177,0.51805]x[1.31925,1.32]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `b3b_09bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_09bbbba_od1_0 :
    b3b_09bbbba_odBoxOk 1
      ⟨256, 257, 128, 46, 18, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_1 :
    b3b_09bbbba_odBoxOk 1
      ⟨257, 259, 128, 46, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_2 :
    b3b_09bbbba_odBoxOk 1
      ⟨259, 263, 128, 46, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_3 :
    b3b_09bbbba_odBoxOk 1
      ⟨263, 267, 128, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_4 :
    b3b_09bbbba_odBoxOk 1
      ⟨267, 271, 128, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_5 :
    b3b_09bbbba_odBoxOk 1
      ⟨271, 275, 128, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_6 :
    b3b_09bbbba_odBoxOk 1
      ⟨275, 283, 128, 46, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_7 :
    b3b_09bbbba_odBoxOk 1
      ⟨283, 291, 128, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_8 :
    b3b_09bbbba_odBoxOk 1
      ⟨291, 299, 128, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_9 :
    b3b_09bbbba_odBoxOk 1
      ⟨299, 307, 128, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_10 :
    b3b_09bbbba_odBoxOk 1
      ⟨307, 315, 128, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_11 :
    b3b_09bbbba_odBoxOk 1
      ⟨315, 323, 128, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_12 :
    b3b_09bbbba_odBoxOk 1
      ⟨323, 331, 128, 46, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_13 :
    b3b_09bbbba_odBoxOk 1
      ⟨331, 339, 128, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_14 :
    b3b_09bbbba_odBoxOk 1
      ⟨339, 347, 128, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_15 :
    b3b_09bbbba_odBoxOk 1
      ⟨347, 355, 128, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_16 :
    b3b_09bbbba_odBoxOk 1
      ⟨355, 363, 128, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_17 :
    b3b_09bbbba_odBoxOk 1
      ⟨363, 371, 128, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_18 :
    b3b_09bbbba_odBoxOk 1
      ⟨371, 379, 128, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_19 :
    b3b_09bbbba_odBoxOk 1
      ⟨379, 387, 128, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_20 :
    b3b_09bbbba_odBoxOk 1
      ⟨387, 395, 128, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_21 :
    b3b_09bbbba_odBoxOk 1
      ⟨395, 403, 128, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_22 :
    b3b_09bbbba_odBoxOk 1
      ⟨403, 419, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_23 :
    b3b_09bbbba_odBoxOk 1
      ⟨419, 435, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_24 :
    b3b_09bbbba_odBoxOk 1
      ⟨435, 451, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_25 :
    b3b_09bbbba_odBoxOk 1
      ⟨451, 467, 128, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_26 :
    b3b_09bbbba_odBoxOk 1
      ⟨467, 483, 128, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_27 :
    b3b_09bbbba_odBoxOk 1
      ⟨483, 499, 128, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_28 :
    b3b_09bbbba_odBoxOk 1
      ⟨499, 515, 128, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_29 :
    b3b_09bbbba_odBoxOk 1
      ⟨515, 531, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_30 :
    b3b_09bbbba_odBoxOk 1
      ⟨531, 547, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_31 :
    b3b_09bbbba_odBoxOk 1
      ⟨547, 563, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_32 :
    b3b_09bbbba_odBoxOk 1
      ⟨563, 579, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_33 :
    b3b_09bbbba_odBoxOk 1
      ⟨579, 595, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_34 :
    b3b_09bbbba_odBoxOk 1
      ⟨595, 611, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_35 :
    b3b_09bbbba_odBoxOk 1
      ⟨611, 627, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_36 :
    b3b_09bbbba_odBoxOk 1
      ⟨627, 643, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_37 :
    b3b_09bbbba_odBoxOk 1
      ⟨643, 659, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_38 :
    b3b_09bbbba_odBoxOk 1
      ⟨659, 675, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_39 :
    b3b_09bbbba_odBoxOk 1
      ⟨675, 691, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_40 :
    b3b_09bbbba_odBoxOk 1
      ⟨691, 707, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_41 :
    b3b_09bbbba_odBoxOk 1
      ⟨707, 723, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_42 :
    b3b_09bbbba_odBoxOk 1
      ⟨723, 739, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_43 :
    b3b_09bbbba_odBoxOk 1
      ⟨739, 755, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_44 :
    b3b_09bbbba_odBoxOk 1
      ⟨755, 771, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_45 :
    b3b_09bbbba_odBoxOk 1
      ⟨771, 787, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_46 :
    b3b_09bbbba_odBoxOk 1
      ⟨787, 803, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_47 :
    b3b_09bbbba_odBoxOk 1
      ⟨803, 819, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_48 :
    b3b_09bbbba_odBoxOk 1
      ⟨819, 835, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_49 :
    b3b_09bbbba_odBoxOk 1
      ⟨835, 851, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_50 :
    b3b_09bbbba_odBoxOk 1
      ⟨851, 867, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_51 :
    b3b_09bbbba_odBoxOk 1
      ⟨867, 883, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_52 :
    b3b_09bbbba_odBoxOk 1
      ⟨883, 899, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_53 :
    b3b_09bbbba_odBoxOk 1
      ⟨899, 915, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_54 :
    b3b_09bbbba_odBoxOk 1
      ⟨915, 931, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_55 :
    b3b_09bbbba_odBoxOk 1
      ⟨931, 947, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_56 :
    b3b_09bbbba_odBoxOk 1
      ⟨947, 963, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_57 :
    b3b_09bbbba_odBoxOk 1
      ⟨963, 979, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_58 :
    b3b_09bbbba_odBoxOk 1
      ⟨979, 995, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_59 :
    b3b_09bbbba_odBoxOk 1
      ⟨995, 1011, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_60 :
    b3b_09bbbba_odBoxOk 1
      ⟨1011, 1027, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_61 :
    b3b_09bbbba_odBoxOk 1
      ⟨1027, 1043, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_62 :
    b3b_09bbbba_odBoxOk 1
      ⟨1043, 1059, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_63 :
    b3b_09bbbba_odBoxOk 1
      ⟨1059, 1075, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_64 :
    b3b_09bbbba_odBoxOk 1
      ⟨1075, 1091, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_65 :
    b3b_09bbbba_odBoxOk 1
      ⟨1091, 1107, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_66 :
    b3b_09bbbba_odBoxOk 1
      ⟨1107, 1123, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_67 :
    b3b_09bbbba_odBoxOk 1
      ⟨1123, 1139, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_68 :
    b3b_09bbbba_odBoxOk 1
      ⟨1139, 1155, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_69 :
    b3b_09bbbba_odBoxOk 1
      ⟨1155, 1171, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_70 :
    b3b_09bbbba_odBoxOk 1
      ⟨1171, 1187, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_71 :
    b3b_09bbbba_odBoxOk 1
      ⟨1187, 1203, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_72 :
    b3b_09bbbba_odBoxOk 1
      ⟨1203, 1219, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_73 :
    b3b_09bbbba_odBoxOk 1
      ⟨1219, 1251, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_74 :
    b3b_09bbbba_odBoxOk 1
      ⟨1251, 1283, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_75 :
    b3b_09bbbba_odBoxOk 1
      ⟨1283, 1315, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_76 :
    b3b_09bbbba_odBoxOk 1
      ⟨1315, 1347, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_77 :
    b3b_09bbbba_odBoxOk 1
      ⟨1347, 1379, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_78 :
    b3b_09bbbba_odBoxOk 1
      ⟨1379, 1411, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_79 :
    b3b_09bbbba_odBoxOk 1
      ⟨1411, 1443, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_80 :
    b3b_09bbbba_odBoxOk 1
      ⟨1443, 1475, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_81 :
    b3b_09bbbba_odBoxOk 1
      ⟨1475, 1507, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_82 :
    b3b_09bbbba_odBoxOk 1
      ⟨1507, 1539, 128, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_83 :
    b3b_09bbbba_odBoxOk 1
      ⟨1539, 1571, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_84 :
    b3b_09bbbba_odBoxOk 1
      ⟨1571, 1603, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_85 :
    b3b_09bbbba_odBoxOk 1
      ⟨1603, 1635, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_86 :
    b3b_09bbbba_odBoxOk 1
      ⟨1635, 1667, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_87 :
    b3b_09bbbba_odBoxOk 1
      ⟨1667, 1699, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_88 :
    b3b_09bbbba_odBoxOk 1
      ⟨1699, 1731, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_89 :
    b3b_09bbbba_odBoxOk 1
      ⟨1731, 1763, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_90 :
    b3b_09bbbba_odBoxOk 1
      ⟨1763, 1827, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_91 :
    b3b_09bbbba_odBoxOk 1
      ⟨1827, 1891, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_92 :
    b3b_09bbbba_odBoxOk 1
      ⟨1891, 1955, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_93 :
    b3b_09bbbba_odBoxOk 1
      ⟨1955, 2019, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_94 :
    b3b_09bbbba_odBoxOk 1
      ⟨2019, 2083, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_95 :
    b3b_09bbbba_odBoxOk 1
      ⟨2083, 2147, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_96 :
    b3b_09bbbba_odBoxOk 1
      ⟨2147, 2211, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_97 :
    b3b_09bbbba_odBoxOk 1
      ⟨2211, 2275, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_98 :
    b3b_09bbbba_odBoxOk 1
      ⟨2275, 2339, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_99 :
    b3b_09bbbba_odBoxOk 1
      ⟨2339, 2403, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_100 :
    b3b_09bbbba_odBoxOk 1
      ⟨2403, 2467, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_101 :
    b3b_09bbbba_odBoxOk 1
      ⟨2467, 2531, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_102 :
    b3b_09bbbba_odBoxOk 1
      ⟨2531, 2595, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_103 :
    b3b_09bbbba_odBoxOk 1
      ⟨2595, 2659, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_104 :
    b3b_09bbbba_odBoxOk 1
      ⟨2659, 2787, 128, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_105 :
    b3b_09bbbba_odBoxOk 1
      ⟨2787, 2915, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_106 :
    b3b_09bbbba_odBoxOk 1
      ⟨2915, 3043, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_107 :
    b3b_09bbbba_odBoxOk 1
      ⟨3043, 3171, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_108 :
    b3b_09bbbba_odBoxOk 1
      ⟨3171, 3299, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_109 :
    b3b_09bbbba_odBoxOk 1
      ⟨3299, 3427, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_110 :
    b3b_09bbbba_odBoxOk 1
      ⟨3427, 3555, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_111 :
    b3b_09bbbba_odBoxOk 1
      ⟨3555, 3683, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_112 :
    b3b_09bbbba_odBoxOk 1
      ⟨3683, 3811, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_113 :
    b3b_09bbbba_odBoxOk 1
      ⟨3811, 3939, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_114 :
    b3b_09bbbba_odBoxOk 1
      ⟨3939, 4067, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_115 :
    b3b_09bbbba_odBoxOk 1
      ⟨4067, 4195, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_116 :
    b3b_09bbbba_odBoxOk 1
      ⟨4195, 4323, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_117 :
    b3b_09bbbba_odBoxOk 1
      ⟨4323, 4579, 128, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_118 :
    b3b_09bbbba_odBoxOk 1
      ⟨4579, 4835, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_119 :
    b3b_09bbbba_odBoxOk 1
      ⟨4835, 5091, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_120 :
    b3b_09bbbba_odBoxOk 1
      ⟨5091, 5347, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_121 :
    b3b_09bbbba_odBoxOk 1
      ⟨5347, 5603, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_122 :
    b3b_09bbbba_odBoxOk 1
      ⟨5603, 5859, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_123 :
    b3b_09bbbba_odBoxOk 1
      ⟨5859, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbba_pPos b3b_09bbbba_pNeg b3b_09bbbba_pPosCol b3b_09bbbba_pNegCol
      10354 10361 26385 26400 20000 1
      48 1
      1011 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbba_pPos b3b_09bbbba_pNeg b3b_09bbbba_pPosCol b3b_09bbbba_pNegCol
      10354 10361 26385 26400 20000 1
      48 1
      2 1 (b3b_09bbbba_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_59 <|
  hr
private theorem b3b_09bbbba_od1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbba_pPos b3b_09bbbba_pNeg b3b_09bbbba_pPosCol b3b_09bbbba_pNegCol
      10354 10361 26385 26400 20000 1
      48 1
      5091 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbba_pPos b3b_09bbbba_pNeg b3b_09bbbba_pPosCol b3b_09bbbba_pNegCol
      10354 10361 26385 26400 20000 1
      48 1
      1011 128 (b3b_09bbbba_od1_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_119 <|
  hr
private theorem b3b_09bbbba_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbba_pPos b3b_09bbbba_pNeg b3b_09bbbba_pPosCol b3b_09bbbba_pNegCol
      10354 10361 26385 26400 20000 1
      48 1
      5091 128 b3b_09bbbba_od1_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od1_123 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3b_09bbbba_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbba_pPos b3b_09bbbba_pNeg b3b_09bbbba_pPosCol b3b_09bbbba_pNegCol
      10354 10361 26385 26400 20000 1
      48 1
      2 1 b3b_09bbbba_od1_boxes = true :=
  b3b_09bbbba_od1_ok_s0 <|
  b3b_09bbbba_od1_ok_s1 <|
  b3b_09bbbba_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
