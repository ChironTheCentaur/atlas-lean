/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo06abaCore

/-!
# Mixed Odd Chunk 8 for `[0.51425,0.515]x[1.335,1.335938]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m7bblo_06aba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bblo_06aba_od8_0 :
    m7bblo_06aba_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_1 :
    m7bblo_06aba_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_2 :
    m7bblo_06aba_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_3 :
    m7bblo_06aba_odBoxOk 8
      ⟨75, 76, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_4 :
    m7bblo_06aba_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_5 :
    m7bblo_06aba_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_6 :
    m7bblo_06aba_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_7 :
    m7bblo_06aba_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_8 :
    m7bblo_06aba_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_9 :
    m7bblo_06aba_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_10 :
    m7bblo_06aba_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_11 :
    m7bblo_06aba_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_12 :
    m7bblo_06aba_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_13 :
    m7bblo_06aba_odBoxOk 8
      ⟨319, 320, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_14 :
    m7bblo_06aba_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_15 :
    m7bblo_06aba_odBoxOk 8
      ⟨321, 322, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_16 :
    m7bblo_06aba_odBoxOk 8
      ⟨644, 645, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_17 :
    m7bblo_06aba_odBoxOk 8
      ⟨645, 646, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_18 :
    m7bblo_06aba_odBoxOk 8
      ⟨646, 647, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_19 :
    m7bblo_06aba_odBoxOk 8
      ⟨647, 648, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_20 :
    m7bblo_06aba_odBoxOk 8
      ⟨648, 649, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_21 :
    m7bblo_06aba_odBoxOk 8
      ⟨1298, 1299, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_22 :
    m7bblo_06aba_odBoxOk 8
      ⟨1299, 1300, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_23 :
    m7bblo_06aba_odBoxOk 8
      ⟨1300, 1301, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_24 :
    m7bblo_06aba_odBoxOk 8
      ⟨1301, 1302, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_25 :
    m7bblo_06aba_odBoxOk 8
      ⟨1302, 1303, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_26 :
    m7bblo_06aba_odBoxOk 8
      ⟨1303, 1304, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_27 :
    m7bblo_06aba_odBoxOk 8
      ⟨652, 653, 64, 38, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_28 :
    m7bblo_06aba_odBoxOk 8
      ⟨653, 654, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_29 :
    m7bblo_06aba_odBoxOk 8
      ⟨654, 655, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_30 :
    m7bblo_06aba_odBoxOk 8
      ⟨655, 656, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_31 :
    m7bblo_06aba_odBoxOk 8
      ⟨656, 657, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_32 :
    m7bblo_06aba_odBoxOk 8
      ⟨657, 659, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_33 :
    m7bblo_06aba_odBoxOk 8
      ⟨659, 661, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_34 :
    m7bblo_06aba_odBoxOk 8
      ⟨661, 663, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_35 :
    m7bblo_06aba_odBoxOk 8
      ⟨663, 665, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_36 :
    m7bblo_06aba_odBoxOk 8
      ⟨665, 667, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_37 :
    m7bblo_06aba_odBoxOk 8
      ⟨667, 669, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_38 :
    m7bblo_06aba_odBoxOk 8
      ⟨669, 671, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_39 :
    m7bblo_06aba_odBoxOk 8
      ⟨671, 675, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_40 :
    m7bblo_06aba_odBoxOk 8
      ⟨675, 679, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_41 :
    m7bblo_06aba_odBoxOk 8
      ⟨679, 683, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_42 :
    m7bblo_06aba_odBoxOk 8
      ⟨683, 687, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_43 :
    m7bblo_06aba_odBoxOk 8
      ⟨687, 691, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_44 :
    m7bblo_06aba_odBoxOk 8
      ⟨691, 695, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_45 :
    m7bblo_06aba_odBoxOk 8
      ⟨695, 699, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_46 :
    m7bblo_06aba_odBoxOk 8
      ⟨699, 703, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_47 :
    m7bblo_06aba_odBoxOk 8
      ⟨703, 707, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_48 :
    m7bblo_06aba_odBoxOk 8
      ⟨707, 711, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_49 :
    m7bblo_06aba_odBoxOk 8
      ⟨711, 715, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_50 :
    m7bblo_06aba_odBoxOk 8
      ⟨715, 719, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_51 :
    m7bblo_06aba_odBoxOk 8
      ⟨719, 723, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_52 :
    m7bblo_06aba_odBoxOk 8
      ⟨723, 731, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_53 :
    m7bblo_06aba_odBoxOk 8
      ⟨731, 739, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_54 :
    m7bblo_06aba_odBoxOk 8
      ⟨739, 747, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_55 :
    m7bblo_06aba_odBoxOk 8
      ⟨747, 755, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_56 :
    m7bblo_06aba_odBoxOk 8
      ⟨755, 763, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_57 :
    m7bblo_06aba_odBoxOk 8
      ⟨763, 771, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_58 :
    m7bblo_06aba_odBoxOk 8
      ⟨771, 779, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_59 :
    m7bblo_06aba_odBoxOk 8
      ⟨779, 787, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_60 :
    m7bblo_06aba_odBoxOk 8
      ⟨787, 795, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_61 :
    m7bblo_06aba_odBoxOk 8
      ⟨795, 803, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_62 :
    m7bblo_06aba_odBoxOk 8
      ⟨803, 811, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_63 :
    m7bblo_06aba_odBoxOk 8
      ⟨811, 819, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_64 :
    m7bblo_06aba_odBoxOk 8
      ⟨819, 827, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_65 :
    m7bblo_06aba_odBoxOk 8
      ⟨827, 835, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_66 :
    m7bblo_06aba_odBoxOk 8
      ⟨835, 843, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_67 :
    m7bblo_06aba_odBoxOk 8
      ⟨843, 851, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_68 :
    m7bblo_06aba_odBoxOk 8
      ⟨851, 859, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_69 :
    m7bblo_06aba_odBoxOk 8
      ⟨859, 867, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_70 :
    m7bblo_06aba_odBoxOk 8
      ⟨867, 875, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_71 :
    m7bblo_06aba_odBoxOk 8
      ⟨875, 883, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_72 :
    m7bblo_06aba_odBoxOk 8
      ⟨883, 891, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_73 :
    m7bblo_06aba_odBoxOk 8
      ⟨891, 899, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_74 :
    m7bblo_06aba_odBoxOk 8
      ⟨899, 907, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_75 :
    m7bblo_06aba_odBoxOk 8
      ⟨907, 915, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_76 :
    m7bblo_06aba_odBoxOk 8
      ⟨915, 931, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_77 :
    m7bblo_06aba_odBoxOk 8
      ⟨931, 947, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_78 :
    m7bblo_06aba_odBoxOk 8
      ⟨947, 963, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_79 :
    m7bblo_06aba_odBoxOk 8
      ⟨963, 979, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_80 :
    m7bblo_06aba_odBoxOk 8
      ⟨979, 995, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_81 :
    m7bblo_06aba_odBoxOk 8
      ⟨995, 1011, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_82 :
    m7bblo_06aba_odBoxOk 8
      ⟨1011, 1027, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_83 :
    m7bblo_06aba_odBoxOk 8
      ⟨1027, 1043, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_84 :
    m7bblo_06aba_odBoxOk 8
      ⟨1043, 1059, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_85 :
    m7bblo_06aba_odBoxOk 8
      ⟨1059, 1075, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_86 :
    m7bblo_06aba_odBoxOk 8
      ⟨1075, 1091, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_87 :
    m7bblo_06aba_odBoxOk 8
      ⟨1091, 1107, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_88 :
    m7bblo_06aba_odBoxOk 8
      ⟨1107, 1139, 64, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_89 :
    m7bblo_06aba_odBoxOk 8
      ⟨1139, 1171, 64, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_90 :
    m7bblo_06aba_odBoxOk 8
      ⟨1171, 1203, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_91 :
    m7bblo_06aba_odBoxOk 8
      ⟨1203, 1235, 64, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_92 :
    m7bblo_06aba_odBoxOk 8
      ⟨1235, 1267, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_93 :
    m7bblo_06aba_odBoxOk 8
      ⟨1267, 1299, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_94 :
    m7bblo_06aba_odBoxOk 8
      ⟨1299, 1331, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_95 :
    m7bblo_06aba_odBoxOk 8
      ⟨1331, 1363, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_96 :
    m7bblo_06aba_odBoxOk 8
      ⟨1363, 1395, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_97 :
    m7bblo_06aba_odBoxOk 8
      ⟨1395, 1427, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_98 :
    m7bblo_06aba_odBoxOk 8
      ⟨1427, 1459, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_99 :
    m7bblo_06aba_odBoxOk 8
      ⟨1459, 1523, 64, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_100 :
    m7bblo_06aba_odBoxOk 8
      ⟨1523, 1587, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_101 :
    m7bblo_06aba_odBoxOk 8
      ⟨1587, 1651, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_102 :
    m7bblo_06aba_odBoxOk 8
      ⟨1651, 1715, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_103 :
    m7bblo_06aba_odBoxOk 8
      ⟨1715, 1779, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_104 :
    m7bblo_06aba_odBoxOk 8
      ⟨1779, 1843, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_105 :
    m7bblo_06aba_odBoxOk 8
      ⟨1843, 1907, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_106 :
    m7bblo_06aba_odBoxOk 8
      ⟨1907, 1971, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_107 :
    m7bblo_06aba_odBoxOk 8
      ⟨1971, 2035, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_108 :
    m7bblo_06aba_odBoxOk 8
      ⟨2035, 2099, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_109 :
    m7bblo_06aba_odBoxOk 8
      ⟨2099, 2163, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_110 :
    m7bblo_06aba_odBoxOk 8
      ⟨2163, 2291, 64, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_111 :
    m7bblo_06aba_odBoxOk 8
      ⟨2291, 2419, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_112 :
    m7bblo_06aba_odBoxOk 8
      ⟨2419, 2547, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_113 :
    m7bblo_06aba_odBoxOk 8
      ⟨2547, 2675, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_114 :
    m7bblo_06aba_odBoxOk 8
      ⟨2675, 2803, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_115 :
    m7bblo_06aba_odBoxOk 8
      ⟨2803, 2931, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_116 :
    m7bblo_06aba_odBoxOk 8
      ⟨2931, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06aba_pPos m7bblo_06aba_pNeg m7bblo_06aba_pPosCol m7bblo_06aba_pNegCol
      8228 8240 21360 21375 16000 8
      48 1
      787 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06aba_pPos m7bblo_06aba_pNeg m7bblo_06aba_pPosCol m7bblo_06aba_pNegCol
      8228 8240 21360 21375 16000 8
      48 1
      9 1 (m7bblo_06aba_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_59 <|
  hr
private theorem m7bblo_06aba_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06aba_pPos m7bblo_06aba_pNeg m7bblo_06aba_pPosCol m7bblo_06aba_pNegCol
      8228 8240 21360 21375 16000 8
      48 1
      787 64 m7bblo_06aba_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od8_116 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bblo_06aba_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06aba_pPos m7bblo_06aba_pNeg m7bblo_06aba_pPosCol m7bblo_06aba_pNegCol
      8228 8240 21360 21375 16000 8
      48 1
      9 1 m7bblo_06aba_od8_boxes = true :=
  m7bblo_06aba_od8_ok_s0 <|
  m7bblo_06aba_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
