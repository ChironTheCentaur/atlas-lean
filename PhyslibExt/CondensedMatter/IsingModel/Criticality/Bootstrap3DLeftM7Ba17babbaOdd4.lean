/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba17babbaCore

/-!
# Mixed Odd Chunk 4 for `[0.513875,0.51425]x[1.33375,1.334375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m7ba_17babba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_17babba_od4_0 :
    m7ba_17babba_odBoxOk 4
      ⟨40, 41, 8, 43, 10, 4, true⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_1 :
    m7ba_17babba_odBoxOk 4
      ⟨41, 42, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_2 :
    m7ba_17babba_odBoxOk 4
      ⟨42, 43, 8, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_3 :
    m7ba_17babba_odBoxOk 4
      ⟨43, 44, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_4 :
    m7ba_17babba_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_5 :
    m7ba_17babba_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_6 :
    m7ba_17babba_odBoxOk 4
      ⟨90, 91, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_7 :
    m7ba_17babba_odBoxOk 4
      ⟨91, 92, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_8 :
    m7ba_17babba_odBoxOk 4
      ⟨92, 93, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_9 :
    m7ba_17babba_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_10 :
    m7ba_17babba_odBoxOk 4
      ⟨187, 188, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_11 :
    m7ba_17babba_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_12 :
    m7ba_17babba_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_13 :
    m7ba_17babba_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_14 :
    m7ba_17babba_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_15 :
    m7ba_17babba_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_16 :
    m7ba_17babba_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_17 :
    m7ba_17babba_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_18 :
    m7ba_17babba_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_19 :
    m7ba_17babba_odBoxOk 4
      ⟨388, 389, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_20 :
    m7ba_17babba_odBoxOk 4
      ⟨389, 390, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_21 :
    m7ba_17babba_odBoxOk 4
      ⟨390, 391, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_22 :
    m7ba_17babba_odBoxOk 4
      ⟨391, 392, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_23 :
    m7ba_17babba_odBoxOk 4
      ⟨392, 393, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_24 :
    m7ba_17babba_odBoxOk 4
      ⟨393, 395, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_25 :
    m7ba_17babba_odBoxOk 4
      ⟨395, 397, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_26 :
    m7ba_17babba_odBoxOk 4
      ⟨397, 399, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_27 :
    m7ba_17babba_odBoxOk 4
      ⟨399, 401, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_28 :
    m7ba_17babba_odBoxOk 4
      ⟨401, 403, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_29 :
    m7ba_17babba_odBoxOk 4
      ⟨403, 407, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_30 :
    m7ba_17babba_odBoxOk 4
      ⟨407, 411, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_31 :
    m7ba_17babba_odBoxOk 4
      ⟨411, 415, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_32 :
    m7ba_17babba_odBoxOk 4
      ⟨415, 419, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_33 :
    m7ba_17babba_odBoxOk 4
      ⟨419, 423, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_34 :
    m7ba_17babba_odBoxOk 4
      ⟨423, 427, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_35 :
    m7ba_17babba_odBoxOk 4
      ⟨427, 431, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_36 :
    m7ba_17babba_odBoxOk 4
      ⟨431, 435, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_37 :
    m7ba_17babba_odBoxOk 4
      ⟨435, 443, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_38 :
    m7ba_17babba_odBoxOk 4
      ⟨443, 451, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_39 :
    m7ba_17babba_odBoxOk 4
      ⟨451, 459, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_40 :
    m7ba_17babba_odBoxOk 4
      ⟨459, 467, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_41 :
    m7ba_17babba_odBoxOk 4
      ⟨467, 475, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_42 :
    m7ba_17babba_odBoxOk 4
      ⟨475, 483, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_43 :
    m7ba_17babba_odBoxOk 4
      ⟨483, 491, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_44 :
    m7ba_17babba_odBoxOk 4
      ⟨491, 499, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_45 :
    m7ba_17babba_odBoxOk 4
      ⟨499, 507, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_46 :
    m7ba_17babba_odBoxOk 4
      ⟨507, 515, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_47 :
    m7ba_17babba_odBoxOk 4
      ⟨515, 523, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_48 :
    m7ba_17babba_odBoxOk 4
      ⟨523, 531, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_49 :
    m7ba_17babba_odBoxOk 4
      ⟨531, 539, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_50 :
    m7ba_17babba_odBoxOk 4
      ⟨539, 547, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_51 :
    m7ba_17babba_odBoxOk 4
      ⟨547, 555, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_52 :
    m7ba_17babba_odBoxOk 4
      ⟨555, 563, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_53 :
    m7ba_17babba_odBoxOk 4
      ⟨563, 571, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_54 :
    m7ba_17babba_odBoxOk 4
      ⟨571, 579, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_55 :
    m7ba_17babba_odBoxOk 4
      ⟨579, 587, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_56 :
    m7ba_17babba_odBoxOk 4
      ⟨587, 595, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_57 :
    m7ba_17babba_odBoxOk 4
      ⟨595, 603, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_58 :
    m7ba_17babba_odBoxOk 4
      ⟨603, 611, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_59 :
    m7ba_17babba_odBoxOk 4
      ⟨611, 619, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_60 :
    m7ba_17babba_odBoxOk 4
      ⟨619, 627, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_61 :
    m7ba_17babba_odBoxOk 4
      ⟨627, 635, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_62 :
    m7ba_17babba_odBoxOk 4
      ⟨635, 643, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_63 :
    m7ba_17babba_odBoxOk 4
      ⟨643, 651, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_64 :
    m7ba_17babba_odBoxOk 4
      ⟨651, 659, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_65 :
    m7ba_17babba_odBoxOk 4
      ⟨659, 667, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_66 :
    m7ba_17babba_odBoxOk 4
      ⟨667, 675, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_67 :
    m7ba_17babba_odBoxOk 4
      ⟨675, 691, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_68 :
    m7ba_17babba_odBoxOk 4
      ⟨691, 707, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_69 :
    m7ba_17babba_odBoxOk 4
      ⟨707, 723, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_70 :
    m7ba_17babba_odBoxOk 4
      ⟨723, 739, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_71 :
    m7ba_17babba_odBoxOk 4
      ⟨739, 755, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_72 :
    m7ba_17babba_odBoxOk 4
      ⟨755, 771, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_73 :
    m7ba_17babba_odBoxOk 4
      ⟨771, 787, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_74 :
    m7ba_17babba_odBoxOk 4
      ⟨787, 803, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_75 :
    m7ba_17babba_odBoxOk 4
      ⟨803, 819, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_76 :
    m7ba_17babba_odBoxOk 4
      ⟨819, 835, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_77 :
    m7ba_17babba_odBoxOk 4
      ⟨835, 851, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_78 :
    m7ba_17babba_odBoxOk 4
      ⟨851, 867, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_79 :
    m7ba_17babba_odBoxOk 4
      ⟨867, 883, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_80 :
    m7ba_17babba_odBoxOk 4
      ⟨883, 899, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_81 :
    m7ba_17babba_odBoxOk 4
      ⟨899, 915, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_82 :
    m7ba_17babba_odBoxOk 4
      ⟨915, 931, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_83 :
    m7ba_17babba_odBoxOk 4
      ⟨931, 947, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_84 :
    m7ba_17babba_odBoxOk 4
      ⟨947, 963, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_85 :
    m7ba_17babba_odBoxOk 4
      ⟨963, 995, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_86 :
    m7ba_17babba_odBoxOk 4
      ⟨995, 1027, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_87 :
    m7ba_17babba_odBoxOk 4
      ⟨1027, 1059, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_88 :
    m7ba_17babba_odBoxOk 4
      ⟨1059, 1091, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_89 :
    m7ba_17babba_odBoxOk 4
      ⟨1091, 1123, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_90 :
    m7ba_17babba_odBoxOk 4
      ⟨1123, 1155, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_91 :
    m7ba_17babba_odBoxOk 4
      ⟨1155, 1187, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_92 :
    m7ba_17babba_odBoxOk 4
      ⟨1187, 1219, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_93 :
    m7ba_17babba_odBoxOk 4
      ⟨1219, 1251, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_94 :
    m7ba_17babba_odBoxOk 4
      ⟨1251, 1283, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_95 :
    m7ba_17babba_odBoxOk 4
      ⟨1283, 1315, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_96 :
    m7ba_17babba_odBoxOk 4
      ⟨1315, 1347, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_97 :
    m7ba_17babba_odBoxOk 4
      ⟨1347, 1379, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_98 :
    m7ba_17babba_odBoxOk 4
      ⟨1379, 1443, 64, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_99 :
    m7ba_17babba_odBoxOk 4
      ⟨1443, 1507, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_100 :
    m7ba_17babba_odBoxOk 4
      ⟨1507, 1571, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_101 :
    m7ba_17babba_odBoxOk 4
      ⟨1571, 1635, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_102 :
    m7ba_17babba_odBoxOk 4
      ⟨1635, 1699, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_103 :
    m7ba_17babba_odBoxOk 4
      ⟨1699, 1763, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_104 :
    m7ba_17babba_odBoxOk 4
      ⟨1763, 1827, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_105 :
    m7ba_17babba_odBoxOk 4
      ⟨1827, 1891, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_106 :
    m7ba_17babba_odBoxOk 4
      ⟨1891, 1955, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_107 :
    m7ba_17babba_odBoxOk 4
      ⟨1955, 2019, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_108 :
    m7ba_17babba_odBoxOk 4
      ⟨2019, 2083, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_109 :
    m7ba_17babba_odBoxOk 4
      ⟨2083, 2147, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_110 :
    m7ba_17babba_odBoxOk 4
      ⟨2147, 2275, 64, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_111 :
    m7ba_17babba_odBoxOk 4
      ⟨2275, 2403, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_112 :
    m7ba_17babba_odBoxOk 4
      ⟨2403, 2531, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_113 :
    m7ba_17babba_odBoxOk 4
      ⟨2531, 2659, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_114 :
    m7ba_17babba_odBoxOk 4
      ⟨2659, 2787, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_115 :
    m7ba_17babba_odBoxOk 4
      ⟨2787, 2915, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_116 :
    m7ba_17babba_odBoxOk 4
      ⟨2915, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17babba_pPos m7ba_17babba_pNeg m7ba_17babba_pPosCol m7ba_17babba_pNegCol
      4111 4114 10670 10675 8000 4
      48 1
      619 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17babba_pPos m7ba_17babba_pNeg m7ba_17babba_pPosCol m7ba_17babba_pNegCol
      4111 4114 10670 10675 8000 4
      48 1
      5 1 (m7ba_17babba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_59 <|
  hr
private theorem m7ba_17babba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17babba_pPos m7ba_17babba_pNeg m7ba_17babba_pPosCol m7ba_17babba_pNegCol
      4111 4114 10670 10675 8000 4
      48 1
      619 64 m7ba_17babba_od4_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17babba_od4_116 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7ba_17babba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17babba_pPos m7ba_17babba_pNeg m7ba_17babba_pPosCol m7ba_17babba_pNegCol
      4111 4114 10670 10675 8000 4
      48 1
      5 1 m7ba_17babba_od4_boxes = true :=
  m7ba_17babba_od4_ok_s0 <|
  m7ba_17babba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
