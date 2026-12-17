/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B31bbaCore

/-!
# Mixed Odd Chunk 8 for `[0.516,0.5165]x[1.35875,1.36]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m8b_31bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_31bba_od8_0 :
    m8b_31bba_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_1 :
    m8b_31bba_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_2 :
    m8b_31bba_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_3 :
    m8b_31bba_odBoxOk 8
      ⟨150, 151, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_4 :
    m8b_31bba_odBoxOk 8
      ⟨151, 152, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_5 :
    m8b_31bba_odBoxOk 8
      ⟨152, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_6 :
    m8b_31bba_odBoxOk 8
      ⟨153, 154, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_7 :
    m8b_31bba_odBoxOk 8
      ⟨154, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_8 :
    m8b_31bba_odBoxOk 8
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_9 :
    m8b_31bba_odBoxOk 8
      ⟨156, 157, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_10 :
    m8b_31bba_odBoxOk 8
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_11 :
    m8b_31bba_odBoxOk 8
      ⟨158, 159, 16, 39, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_12 :
    m8b_31bba_odBoxOk 8
      ⟨318, 319, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_13 :
    m8b_31bba_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_14 :
    m8b_31bba_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_15 :
    m8b_31bba_odBoxOk 8
      ⟨321, 322, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_16 :
    m8b_31bba_odBoxOk 8
      ⟨322, 323, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_17 :
    m8b_31bba_odBoxOk 8
      ⟨646, 647, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_18 :
    m8b_31bba_odBoxOk 8
      ⟨647, 648, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_19 :
    m8b_31bba_odBoxOk 8
      ⟨648, 649, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_20 :
    m8b_31bba_odBoxOk 8
      ⟨649, 650, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_21 :
    m8b_31bba_odBoxOk 8
      ⟨650, 651, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_22 :
    m8b_31bba_odBoxOk 8
      ⟨651, 652, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_23 :
    m8b_31bba_odBoxOk 8
      ⟨652, 653, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_24 :
    m8b_31bba_odBoxOk 8
      ⟨653, 654, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_25 :
    m8b_31bba_odBoxOk 8
      ⟨654, 655, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_26 :
    m8b_31bba_odBoxOk 8
      ⟨655, 656, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_27 :
    m8b_31bba_odBoxOk 8
      ⟨656, 657, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_28 :
    m8b_31bba_odBoxOk 8
      ⟨657, 658, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_29 :
    m8b_31bba_odBoxOk 8
      ⟨658, 659, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_30 :
    m8b_31bba_odBoxOk 8
      ⟨659, 661, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_31 :
    m8b_31bba_odBoxOk 8
      ⟨661, 663, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_32 :
    m8b_31bba_odBoxOk 8
      ⟨663, 665, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_33 :
    m8b_31bba_odBoxOk 8
      ⟨665, 667, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_34 :
    m8b_31bba_odBoxOk 8
      ⟨667, 669, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_35 :
    m8b_31bba_odBoxOk 8
      ⟨669, 671, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_36 :
    m8b_31bba_odBoxOk 8
      ⟨671, 673, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_37 :
    m8b_31bba_odBoxOk 8
      ⟨673, 677, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_38 :
    m8b_31bba_odBoxOk 8
      ⟨677, 681, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_39 :
    m8b_31bba_odBoxOk 8
      ⟨681, 685, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_40 :
    m8b_31bba_odBoxOk 8
      ⟨685, 689, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_41 :
    m8b_31bba_odBoxOk 8
      ⟨689, 693, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_42 :
    m8b_31bba_odBoxOk 8
      ⟨693, 697, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_43 :
    m8b_31bba_odBoxOk 8
      ⟨697, 701, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_44 :
    m8b_31bba_odBoxOk 8
      ⟨701, 705, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_45 :
    m8b_31bba_odBoxOk 8
      ⟨705, 709, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_46 :
    m8b_31bba_odBoxOk 8
      ⟨709, 713, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_47 :
    m8b_31bba_odBoxOk 8
      ⟨713, 717, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_48 :
    m8b_31bba_odBoxOk 8
      ⟨717, 725, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_49 :
    m8b_31bba_odBoxOk 8
      ⟨725, 733, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_50 :
    m8b_31bba_odBoxOk 8
      ⟨733, 741, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_51 :
    m8b_31bba_odBoxOk 8
      ⟨741, 749, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_52 :
    m8b_31bba_odBoxOk 8
      ⟨749, 757, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_53 :
    m8b_31bba_odBoxOk 8
      ⟨757, 765, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_54 :
    m8b_31bba_odBoxOk 8
      ⟨765, 773, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_55 :
    m8b_31bba_odBoxOk 8
      ⟨773, 781, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_56 :
    m8b_31bba_odBoxOk 8
      ⟨781, 789, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_57 :
    m8b_31bba_odBoxOk 8
      ⟨789, 797, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_58 :
    m8b_31bba_odBoxOk 8
      ⟨797, 805, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_59 :
    m8b_31bba_odBoxOk 8
      ⟨805, 813, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_60 :
    m8b_31bba_odBoxOk 8
      ⟨813, 821, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_61 :
    m8b_31bba_odBoxOk 8
      ⟨821, 829, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_62 :
    m8b_31bba_odBoxOk 8
      ⟨829, 837, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_63 :
    m8b_31bba_odBoxOk 8
      ⟨837, 845, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_64 :
    m8b_31bba_odBoxOk 8
      ⟨845, 853, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_65 :
    m8b_31bba_odBoxOk 8
      ⟨853, 861, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_66 :
    m8b_31bba_odBoxOk 8
      ⟨861, 869, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_67 :
    m8b_31bba_odBoxOk 8
      ⟨869, 877, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_68 :
    m8b_31bba_odBoxOk 8
      ⟨877, 885, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_69 :
    m8b_31bba_odBoxOk 8
      ⟨885, 901, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_70 :
    m8b_31bba_odBoxOk 8
      ⟨901, 917, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_71 :
    m8b_31bba_odBoxOk 8
      ⟨917, 933, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_72 :
    m8b_31bba_odBoxOk 8
      ⟨933, 949, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_73 :
    m8b_31bba_odBoxOk 8
      ⟨949, 965, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_74 :
    m8b_31bba_odBoxOk 8
      ⟨965, 981, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_75 :
    m8b_31bba_odBoxOk 8
      ⟨981, 997, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_76 :
    m8b_31bba_odBoxOk 8
      ⟨997, 1013, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_77 :
    m8b_31bba_odBoxOk 8
      ⟨1013, 1029, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_78 :
    m8b_31bba_odBoxOk 8
      ⟨1029, 1045, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_79 :
    m8b_31bba_odBoxOk 8
      ⟨1045, 1061, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_80 :
    m8b_31bba_odBoxOk 8
      ⟨1061, 1077, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_81 :
    m8b_31bba_odBoxOk 8
      ⟨1077, 1093, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_82 :
    m8b_31bba_odBoxOk 8
      ⟨1093, 1109, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_83 :
    m8b_31bba_odBoxOk 8
      ⟨1109, 1125, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_84 :
    m8b_31bba_odBoxOk 8
      ⟨1125, 1141, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_85 :
    m8b_31bba_odBoxOk 8
      ⟨1141, 1157, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_86 :
    m8b_31bba_odBoxOk 8
      ⟨1157, 1173, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_87 :
    m8b_31bba_odBoxOk 8
      ⟨1173, 1189, 64, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_88 :
    m8b_31bba_odBoxOk 8
      ⟨1189, 1205, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_89 :
    m8b_31bba_odBoxOk 8
      ⟨1205, 1221, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_90 :
    m8b_31bba_odBoxOk 8
      ⟨1221, 1253, 64, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_91 :
    m8b_31bba_odBoxOk 8
      ⟨1253, 1285, 64, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_92 :
    m8b_31bba_odBoxOk 8
      ⟨1285, 1317, 64, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_93 :
    m8b_31bba_odBoxOk 8
      ⟨1317, 1349, 64, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_94 :
    m8b_31bba_odBoxOk 8
      ⟨1349, 1381, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_95 :
    m8b_31bba_odBoxOk 8
      ⟨1381, 1413, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_96 :
    m8b_31bba_odBoxOk 8
      ⟨1413, 1445, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_97 :
    m8b_31bba_odBoxOk 8
      ⟨1445, 1477, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_98 :
    m8b_31bba_odBoxOk 8
      ⟨1477, 1509, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_99 :
    m8b_31bba_odBoxOk 8
      ⟨1509, 1541, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_100 :
    m8b_31bba_odBoxOk 8
      ⟨1541, 1573, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_101 :
    m8b_31bba_odBoxOk 8
      ⟨1573, 1605, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_102 :
    m8b_31bba_odBoxOk 8
      ⟨1605, 1637, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_103 :
    m8b_31bba_odBoxOk 8
      ⟨1637, 1669, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_104 :
    m8b_31bba_odBoxOk 8
      ⟨1669, 1701, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_105 :
    m8b_31bba_odBoxOk 8
      ⟨1701, 1765, 64, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_106 :
    m8b_31bba_odBoxOk 8
      ⟨1765, 1829, 64, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_107 :
    m8b_31bba_odBoxOk 8
      ⟨1829, 1893, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_108 :
    m8b_31bba_odBoxOk 8
      ⟨1893, 1957, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_109 :
    m8b_31bba_odBoxOk 8
      ⟨1957, 2021, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_110 :
    m8b_31bba_odBoxOk 8
      ⟨2021, 2085, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_111 :
    m8b_31bba_odBoxOk 8
      ⟨2085, 2149, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_112 :
    m8b_31bba_odBoxOk 8
      ⟨2149, 2213, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_113 :
    m8b_31bba_odBoxOk 8
      ⟨2213, 2277, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_114 :
    m8b_31bba_odBoxOk 8
      ⟨2277, 2341, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_115 :
    m8b_31bba_odBoxOk 8
      ⟨2341, 2405, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_116 :
    m8b_31bba_odBoxOk 8
      ⟨2405, 2469, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_117 :
    m8b_31bba_odBoxOk 8
      ⟨2469, 2533, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_118 :
    m8b_31bba_odBoxOk 8
      ⟨2533, 2597, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_119 :
    m8b_31bba_odBoxOk 8
      ⟨2597, 2725, 64, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_120 :
    m8b_31bba_odBoxOk 8
      ⟨2725, 2853, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_121 :
    m8b_31bba_odBoxOk 8
      ⟨5706, 5925, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_122 :
    m8b_31bba_odBoxOk 8
      ⟨5925, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bba_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31bba_pPos m8b_31bba_pNeg m8b_31bba_pPosCol m8b_31bba_pNegCol
      2064 2066 5435 5440 4000 8
      48 1
      813 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31bba_pPos m8b_31bba_pNeg m8b_31bba_pPosCol m8b_31bba_pNegCol
      2064 2066 5435 5440 4000 8
      48 1
      9 1 (m8b_31bba_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_59 <|
  hr
private theorem m8b_31bba_od8_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31bba_pPos m8b_31bba_pNeg m8b_31bba_pPosCol m8b_31bba_pNegCol
      2064 2066 5435 5440 4000 8
      48 1
      2725 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31bba_pPos m8b_31bba_pNeg m8b_31bba_pPosCol m8b_31bba_pNegCol
      2064 2066 5435 5440 4000 8
      48 1
      813 64 (m8b_31bba_od8_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_119 <|
  hr
private theorem m8b_31bba_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31bba_pPos m8b_31bba_pNeg m8b_31bba_pPosCol m8b_31bba_pNegCol
      2064 2066 5435 5440 4000 8
      48 1
      2725 64 m8b_31bba_od8_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bba_od8_122 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_31bba_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31bba_pPos m8b_31bba_pNeg m8b_31bba_pPosCol m8b_31bba_pNegCol
      2064 2066 5435 5440 4000 8
      48 1
      9 1 m8b_31bba_od8_boxes = true :=
  m8b_31bba_od8_ok_s0 <|
  m8b_31bba_od8_ok_s1 <|
  m8b_31bba_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
