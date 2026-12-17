/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL06aCore

/-!
# Mixed Odd Chunk 8 for `[0.5177,0.51805]x[1.385375,1.386313]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `b5bl_06a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bl_06a_od8_0 :
    b5bl_06a_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_1 :
    b5bl_06a_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_2 :
    b5bl_06a_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_3 :
    b5bl_06a_odBoxOk 8
      ⟨150, 151, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_4 :
    b5bl_06a_odBoxOk 8
      ⟨151, 152, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_5 :
    b5bl_06a_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_6 :
    b5bl_06a_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_7 :
    b5bl_06a_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_8 :
    b5bl_06a_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_9 :
    b5bl_06a_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_10 :
    b5bl_06a_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_11 :
    b5bl_06a_odBoxOk 8
      ⟨316, 317, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_12 :
    b5bl_06a_odBoxOk 8
      ⟨317, 318, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_13 :
    b5bl_06a_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_14 :
    b5bl_06a_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_15 :
    b5bl_06a_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_16 :
    b5bl_06a_odBoxOk 8
      ⟨321, 322, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_17 :
    b5bl_06a_odBoxOk 8
      ⟨322, 323, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_18 :
    b5bl_06a_odBoxOk 8
      ⟨646, 647, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_19 :
    b5bl_06a_odBoxOk 8
      ⟨647, 648, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_20 :
    b5bl_06a_odBoxOk 8
      ⟨648, 649, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_21 :
    b5bl_06a_odBoxOk 8
      ⟨649, 650, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_22 :
    b5bl_06a_odBoxOk 8
      ⟨650, 651, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_23 :
    b5bl_06a_odBoxOk 8
      ⟨651, 652, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_24 :
    b5bl_06a_odBoxOk 8
      ⟨652, 653, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_25 :
    b5bl_06a_odBoxOk 8
      ⟨653, 654, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_26 :
    b5bl_06a_odBoxOk 8
      ⟨654, 655, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_27 :
    b5bl_06a_odBoxOk 8
      ⟨655, 656, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_28 :
    b5bl_06a_odBoxOk 8
      ⟨656, 657, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_29 :
    b5bl_06a_odBoxOk 8
      ⟨657, 658, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_30 :
    b5bl_06a_odBoxOk 8
      ⟨658, 659, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_31 :
    b5bl_06a_odBoxOk 8
      ⟨659, 660, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_32 :
    b5bl_06a_odBoxOk 8
      ⟨660, 661, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_33 :
    b5bl_06a_odBoxOk 8
      ⟨661, 663, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_34 :
    b5bl_06a_odBoxOk 8
      ⟨663, 665, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_35 :
    b5bl_06a_odBoxOk 8
      ⟨665, 667, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_36 :
    b5bl_06a_odBoxOk 8
      ⟨667, 669, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_37 :
    b5bl_06a_odBoxOk 8
      ⟨669, 671, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_38 :
    b5bl_06a_odBoxOk 8
      ⟨671, 673, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_39 :
    b5bl_06a_odBoxOk 8
      ⟨673, 675, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_40 :
    b5bl_06a_odBoxOk 8
      ⟨675, 677, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_41 :
    b5bl_06a_odBoxOk 8
      ⟨677, 681, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_42 :
    b5bl_06a_odBoxOk 8
      ⟨681, 685, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_43 :
    b5bl_06a_odBoxOk 8
      ⟨685, 689, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_44 :
    b5bl_06a_odBoxOk 8
      ⟨689, 693, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_45 :
    b5bl_06a_odBoxOk 8
      ⟨693, 697, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_46 :
    b5bl_06a_odBoxOk 8
      ⟨697, 701, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_47 :
    b5bl_06a_odBoxOk 8
      ⟨701, 705, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_48 :
    b5bl_06a_odBoxOk 8
      ⟨705, 709, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_49 :
    b5bl_06a_odBoxOk 8
      ⟨709, 713, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_50 :
    b5bl_06a_odBoxOk 8
      ⟨713, 717, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_51 :
    b5bl_06a_odBoxOk 8
      ⟨717, 721, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_52 :
    b5bl_06a_odBoxOk 8
      ⟨721, 725, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_53 :
    b5bl_06a_odBoxOk 8
      ⟨725, 729, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_54 :
    b5bl_06a_odBoxOk 8
      ⟨729, 737, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_55 :
    b5bl_06a_odBoxOk 8
      ⟨737, 745, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_56 :
    b5bl_06a_odBoxOk 8
      ⟨745, 753, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_57 :
    b5bl_06a_odBoxOk 8
      ⟨753, 761, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_58 :
    b5bl_06a_odBoxOk 8
      ⟨761, 769, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_59 :
    b5bl_06a_odBoxOk 8
      ⟨769, 777, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_60 :
    b5bl_06a_odBoxOk 8
      ⟨777, 785, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_61 :
    b5bl_06a_odBoxOk 8
      ⟨785, 793, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_62 :
    b5bl_06a_odBoxOk 8
      ⟨793, 801, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_63 :
    b5bl_06a_odBoxOk 8
      ⟨801, 809, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_64 :
    b5bl_06a_odBoxOk 8
      ⟨809, 817, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_65 :
    b5bl_06a_odBoxOk 8
      ⟨817, 825, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_66 :
    b5bl_06a_odBoxOk 8
      ⟨825, 833, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_67 :
    b5bl_06a_odBoxOk 8
      ⟨833, 841, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_68 :
    b5bl_06a_odBoxOk 8
      ⟨841, 849, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_69 :
    b5bl_06a_odBoxOk 8
      ⟨849, 857, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_70 :
    b5bl_06a_odBoxOk 8
      ⟨857, 865, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_71 :
    b5bl_06a_odBoxOk 8
      ⟨865, 873, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_72 :
    b5bl_06a_odBoxOk 8
      ⟨873, 881, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_73 :
    b5bl_06a_odBoxOk 8
      ⟨881, 889, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_74 :
    b5bl_06a_odBoxOk 8
      ⟨889, 897, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_75 :
    b5bl_06a_odBoxOk 8
      ⟨897, 905, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_76 :
    b5bl_06a_odBoxOk 8
      ⟨905, 921, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_77 :
    b5bl_06a_odBoxOk 8
      ⟨921, 937, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_78 :
    b5bl_06a_odBoxOk 8
      ⟨937, 953, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_79 :
    b5bl_06a_odBoxOk 8
      ⟨953, 969, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_80 :
    b5bl_06a_odBoxOk 8
      ⟨969, 985, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_81 :
    b5bl_06a_odBoxOk 8
      ⟨985, 1001, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_82 :
    b5bl_06a_odBoxOk 8
      ⟨1001, 1017, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_83 :
    b5bl_06a_odBoxOk 8
      ⟨1017, 1033, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_84 :
    b5bl_06a_odBoxOk 8
      ⟨1033, 1049, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_85 :
    b5bl_06a_odBoxOk 8
      ⟨1049, 1065, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_86 :
    b5bl_06a_odBoxOk 8
      ⟨1065, 1081, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_87 :
    b5bl_06a_odBoxOk 8
      ⟨1081, 1097, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_88 :
    b5bl_06a_odBoxOk 8
      ⟨1097, 1113, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_89 :
    b5bl_06a_odBoxOk 8
      ⟨1113, 1129, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_90 :
    b5bl_06a_odBoxOk 8
      ⟨1129, 1145, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_91 :
    b5bl_06a_odBoxOk 8
      ⟨1145, 1161, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_92 :
    b5bl_06a_odBoxOk 8
      ⟨1161, 1177, 64, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_93 :
    b5bl_06a_odBoxOk 8
      ⟨1177, 1193, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_94 :
    b5bl_06a_odBoxOk 8
      ⟨1193, 1209, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_95 :
    b5bl_06a_odBoxOk 8
      ⟨1209, 1225, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_96 :
    b5bl_06a_odBoxOk 8
      ⟨1225, 1257, 64, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_97 :
    b5bl_06a_odBoxOk 8
      ⟨1257, 1289, 64, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_98 :
    b5bl_06a_odBoxOk 8
      ⟨1289, 1321, 64, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_99 :
    b5bl_06a_odBoxOk 8
      ⟨1321, 1353, 64, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_100 :
    b5bl_06a_odBoxOk 8
      ⟨1353, 1385, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_101 :
    b5bl_06a_odBoxOk 8
      ⟨1385, 1417, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_102 :
    b5bl_06a_odBoxOk 8
      ⟨1417, 1449, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_103 :
    b5bl_06a_odBoxOk 8
      ⟨1449, 1481, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_104 :
    b5bl_06a_odBoxOk 8
      ⟨1481, 1513, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_105 :
    b5bl_06a_odBoxOk 8
      ⟨1513, 1545, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_106 :
    b5bl_06a_odBoxOk 8
      ⟨1545, 1577, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_107 :
    b5bl_06a_odBoxOk 8
      ⟨1577, 1609, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_108 :
    b5bl_06a_odBoxOk 8
      ⟨1609, 1641, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_109 :
    b5bl_06a_odBoxOk 8
      ⟨1641, 1673, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_110 :
    b5bl_06a_odBoxOk 8
      ⟨1673, 1705, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_111 :
    b5bl_06a_odBoxOk 8
      ⟨1705, 1737, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_112 :
    b5bl_06a_odBoxOk 8
      ⟨1737, 1769, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_113 :
    b5bl_06a_odBoxOk 8
      ⟨1769, 1833, 64, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_114 :
    b5bl_06a_odBoxOk 8
      ⟨1833, 1897, 64, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_115 :
    b5bl_06a_odBoxOk 8
      ⟨1897, 1961, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_116 :
    b5bl_06a_odBoxOk 8
      ⟨1961, 2025, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_117 :
    b5bl_06a_odBoxOk 8
      ⟨2025, 2089, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_118 :
    b5bl_06a_odBoxOk 8
      ⟨2089, 2153, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_119 :
    b5bl_06a_odBoxOk 8
      ⟨2153, 2217, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_120 :
    b5bl_06a_odBoxOk 8
      ⟨2217, 2281, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_121 :
    b5bl_06a_odBoxOk 8
      ⟨2281, 2345, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_122 :
    b5bl_06a_odBoxOk 8
      ⟨2345, 2409, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_123 :
    b5bl_06a_odBoxOk 8
      ⟨2409, 2473, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_124 :
    b5bl_06a_odBoxOk 8
      ⟨2473, 2537, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_125 :
    b5bl_06a_odBoxOk 8
      ⟨2537, 2601, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_126 :
    b5bl_06a_odBoxOk 8
      ⟨2601, 2665, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_127 :
    b5bl_06a_odBoxOk 8
      ⟨2665, 2729, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_128 :
    b5bl_06a_odBoxOk 8
      ⟨2729, 2793, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_129 :
    b5bl_06a_odBoxOk 8
      ⟨2793, 2857, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_130 :
    b5bl_06a_odBoxOk 8
      ⟨2857, 2985, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_131 :
    b5bl_06a_odBoxOk 8
      ⟨2985, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_06a_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_06a_pPos b5bl_06a_pNeg b5bl_06a_pPosCol b5bl_06a_pNegCol
      41416 41444 110830 110905 80000 8
      48 1
      777 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_06a_pPos b5bl_06a_pNeg b5bl_06a_pPosCol b5bl_06a_pNegCol
      41416 41444 110830 110905 80000 8
      48 1
      9 1 (b5bl_06a_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_59 <|
  hr
private theorem b5bl_06a_od8_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_06a_pPos b5bl_06a_pNeg b5bl_06a_pPosCol b5bl_06a_pNegCol
      41416 41444 110830 110905 80000 8
      48 1
      2217 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_06a_pPos b5bl_06a_pNeg b5bl_06a_pPosCol b5bl_06a_pNegCol
      41416 41444 110830 110905 80000 8
      48 1
      777 64 (b5bl_06a_od8_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_119 <|
  hr
private theorem b5bl_06a_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_06a_pPos b5bl_06a_pNeg b5bl_06a_pPosCol b5bl_06a_pNegCol
      41416 41444 110830 110905 80000 8
      48 1
      2217 64 b5bl_06a_od8_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_06a_od8_131 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bl_06a_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_06a_pPos b5bl_06a_pNeg b5bl_06a_pPosCol b5bl_06a_pNegCol
      41416 41444 110830 110905 80000 8
      48 1
      9 1 b5bl_06a_od8_boxes = true :=
  b5bl_06a_od8_ok_s0 <|
  b5bl_06a_od8_ok_s1 <|
  b5bl_06a_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
