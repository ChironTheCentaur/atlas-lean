/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH04bCore

/-!
# Mixed Odd Chunk 8 for `[0.51805,0.5184]x[1.38825,1.389063]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `b5bh_04b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bh_04b_od8_0 :
    b5bh_04b_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_1 :
    b5bh_04b_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_2 :
    b5bh_04b_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_3 :
    b5bh_04b_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_4 :
    b5bh_04b_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_5 :
    b5bh_04b_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_6 :
    b5bh_04b_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_7 :
    b5bh_04b_odBoxOk 8
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_8 :
    b5bh_04b_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_9 :
    b5bh_04b_odBoxOk 8
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_10 :
    b5bh_04b_odBoxOk 8
      ⟨158, 159, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_11 :
    b5bh_04b_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_12 :
    b5bh_04b_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_13 :
    b5bh_04b_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_14 :
    b5bh_04b_odBoxOk 8
      ⟨321, 322, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_15 :
    b5bh_04b_odBoxOk 8
      ⟨322, 323, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_16 :
    b5bh_04b_odBoxOk 8
      ⟨646, 647, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_17 :
    b5bh_04b_odBoxOk 8
      ⟨647, 648, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_18 :
    b5bh_04b_odBoxOk 8
      ⟨648, 649, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_19 :
    b5bh_04b_odBoxOk 8
      ⟨649, 650, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_20 :
    b5bh_04b_odBoxOk 8
      ⟨650, 651, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_21 :
    b5bh_04b_odBoxOk 8
      ⟨651, 652, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_22 :
    b5bh_04b_odBoxOk 8
      ⟨652, 653, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_23 :
    b5bh_04b_odBoxOk 8
      ⟨653, 654, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_24 :
    b5bh_04b_odBoxOk 8
      ⟨654, 655, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_25 :
    b5bh_04b_odBoxOk 8
      ⟨655, 656, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_26 :
    b5bh_04b_odBoxOk 8
      ⟨656, 657, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_27 :
    b5bh_04b_odBoxOk 8
      ⟨657, 658, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_28 :
    b5bh_04b_odBoxOk 8
      ⟨658, 659, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_29 :
    b5bh_04b_odBoxOk 8
      ⟨659, 661, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_30 :
    b5bh_04b_odBoxOk 8
      ⟨661, 663, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_31 :
    b5bh_04b_odBoxOk 8
      ⟨663, 665, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_32 :
    b5bh_04b_odBoxOk 8
      ⟨665, 667, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_33 :
    b5bh_04b_odBoxOk 8
      ⟨667, 669, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_34 :
    b5bh_04b_odBoxOk 8
      ⟨669, 671, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_35 :
    b5bh_04b_odBoxOk 8
      ⟨671, 673, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_36 :
    b5bh_04b_odBoxOk 8
      ⟨673, 677, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_37 :
    b5bh_04b_odBoxOk 8
      ⟨677, 681, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_38 :
    b5bh_04b_odBoxOk 8
      ⟨681, 685, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_39 :
    b5bh_04b_odBoxOk 8
      ⟨685, 689, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_40 :
    b5bh_04b_odBoxOk 8
      ⟨689, 693, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_41 :
    b5bh_04b_odBoxOk 8
      ⟨693, 697, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_42 :
    b5bh_04b_odBoxOk 8
      ⟨697, 701, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_43 :
    b5bh_04b_odBoxOk 8
      ⟨701, 705, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_44 :
    b5bh_04b_odBoxOk 8
      ⟨705, 709, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_45 :
    b5bh_04b_odBoxOk 8
      ⟨709, 713, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_46 :
    b5bh_04b_odBoxOk 8
      ⟨713, 717, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_47 :
    b5bh_04b_odBoxOk 8
      ⟨717, 725, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_48 :
    b5bh_04b_odBoxOk 8
      ⟨725, 733, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_49 :
    b5bh_04b_odBoxOk 8
      ⟨733, 741, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_50 :
    b5bh_04b_odBoxOk 8
      ⟨741, 749, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_51 :
    b5bh_04b_odBoxOk 8
      ⟨749, 757, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_52 :
    b5bh_04b_odBoxOk 8
      ⟨757, 765, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_53 :
    b5bh_04b_odBoxOk 8
      ⟨765, 773, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_54 :
    b5bh_04b_odBoxOk 8
      ⟨773, 781, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_55 :
    b5bh_04b_odBoxOk 8
      ⟨781, 789, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_56 :
    b5bh_04b_odBoxOk 8
      ⟨789, 797, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_57 :
    b5bh_04b_odBoxOk 8
      ⟨797, 805, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_58 :
    b5bh_04b_odBoxOk 8
      ⟨805, 813, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_59 :
    b5bh_04b_odBoxOk 8
      ⟨813, 821, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_60 :
    b5bh_04b_odBoxOk 8
      ⟨821, 829, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_61 :
    b5bh_04b_odBoxOk 8
      ⟨829, 837, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_62 :
    b5bh_04b_odBoxOk 8
      ⟨837, 845, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_63 :
    b5bh_04b_odBoxOk 8
      ⟨845, 853, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_64 :
    b5bh_04b_odBoxOk 8
      ⟨853, 861, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_65 :
    b5bh_04b_odBoxOk 8
      ⟨861, 869, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_66 :
    b5bh_04b_odBoxOk 8
      ⟨869, 885, 64, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_67 :
    b5bh_04b_odBoxOk 8
      ⟨885, 901, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_68 :
    b5bh_04b_odBoxOk 8
      ⟨901, 917, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_69 :
    b5bh_04b_odBoxOk 8
      ⟨917, 933, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_70 :
    b5bh_04b_odBoxOk 8
      ⟨933, 949, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_71 :
    b5bh_04b_odBoxOk 8
      ⟨949, 965, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_72 :
    b5bh_04b_odBoxOk 8
      ⟨965, 981, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_73 :
    b5bh_04b_odBoxOk 8
      ⟨981, 997, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_74 :
    b5bh_04b_odBoxOk 8
      ⟨997, 1013, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_75 :
    b5bh_04b_odBoxOk 8
      ⟨1013, 1029, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_76 :
    b5bh_04b_odBoxOk 8
      ⟨1029, 1045, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_77 :
    b5bh_04b_odBoxOk 8
      ⟨1045, 1061, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_78 :
    b5bh_04b_odBoxOk 8
      ⟨1061, 1077, 64, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_79 :
    b5bh_04b_odBoxOk 8
      ⟨1077, 1093, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_80 :
    b5bh_04b_odBoxOk 8
      ⟨1093, 1109, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_81 :
    b5bh_04b_odBoxOk 8
      ⟨1109, 1125, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_82 :
    b5bh_04b_odBoxOk 8
      ⟨1125, 1141, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_83 :
    b5bh_04b_odBoxOk 8
      ⟨1141, 1173, 64, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_84 :
    b5bh_04b_odBoxOk 8
      ⟨1173, 1205, 64, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_85 :
    b5bh_04b_odBoxOk 8
      ⟨1205, 1237, 64, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_86 :
    b5bh_04b_odBoxOk 8
      ⟨1237, 1269, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_87 :
    b5bh_04b_odBoxOk 8
      ⟨1269, 1301, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_88 :
    b5bh_04b_odBoxOk 8
      ⟨1301, 1333, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_89 :
    b5bh_04b_odBoxOk 8
      ⟨1333, 1365, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_90 :
    b5bh_04b_odBoxOk 8
      ⟨1365, 1397, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_91 :
    b5bh_04b_odBoxOk 8
      ⟨1397, 1429, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_92 :
    b5bh_04b_odBoxOk 8
      ⟨1429, 1461, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_93 :
    b5bh_04b_odBoxOk 8
      ⟨1461, 1493, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_94 :
    b5bh_04b_odBoxOk 8
      ⟨1493, 1525, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_95 :
    b5bh_04b_odBoxOk 8
      ⟨1525, 1557, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_96 :
    b5bh_04b_odBoxOk 8
      ⟨1557, 1589, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_97 :
    b5bh_04b_odBoxOk 8
      ⟨1589, 1621, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_98 :
    b5bh_04b_odBoxOk 8
      ⟨1621, 1685, 64, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_99 :
    b5bh_04b_odBoxOk 8
      ⟨1685, 1749, 64, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_100 :
    b5bh_04b_odBoxOk 8
      ⟨1749, 1813, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_101 :
    b5bh_04b_odBoxOk 8
      ⟨1813, 1877, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_102 :
    b5bh_04b_odBoxOk 8
      ⟨1877, 1941, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_103 :
    b5bh_04b_odBoxOk 8
      ⟨1941, 2005, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_104 :
    b5bh_04b_odBoxOk 8
      ⟨2005, 2069, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_105 :
    b5bh_04b_odBoxOk 8
      ⟨2069, 2133, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_106 :
    b5bh_04b_odBoxOk 8
      ⟨2133, 2197, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_107 :
    b5bh_04b_odBoxOk 8
      ⟨2197, 2261, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_108 :
    b5bh_04b_odBoxOk 8
      ⟨2261, 2325, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_109 :
    b5bh_04b_odBoxOk 8
      ⟨2325, 2389, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_110 :
    b5bh_04b_odBoxOk 8
      ⟨2389, 2453, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_111 :
    b5bh_04b_odBoxOk 8
      ⟨2453, 2517, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_112 :
    b5bh_04b_odBoxOk 8
      ⟨2517, 2581, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_113 :
    b5bh_04b_odBoxOk 8
      ⟨2581, 2645, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_114 :
    b5bh_04b_odBoxOk 8
      ⟨2645, 2773, 64, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_115 :
    b5bh_04b_odBoxOk 8
      ⟨2773, 2901, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_116 :
    b5bh_04b_odBoxOk 8
      ⟨5802, 5973, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_117 :
    b5bh_04b_odBoxOk 8
      ⟨5973, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_04b_pPos b5bh_04b_pNeg b5bh_04b_pPosCol b5bh_04b_pNegCol
      41444 41472 111060 111125 80000 8
      48 1
      821 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_04b_pPos b5bh_04b_pNeg b5bh_04b_pPosCol b5bh_04b_pNegCol
      41444 41472 111060 111125 80000 8
      48 1
      9 1 (b5bh_04b_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_59 <|
  hr
private theorem b5bh_04b_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_04b_pPos b5bh_04b_pNeg b5bh_04b_pPosCol b5bh_04b_pNegCol
      41444 41472 111060 111125 80000 8
      48 1
      821 64 b5bh_04b_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od8_117 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bh_04b_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_04b_pPos b5bh_04b_pNeg b5bh_04b_pPosCol b5bh_04b_pNegCol
      41444 41472 111060 111125 80000 8
      48 1
      9 1 b5bh_04b_od8_boxes = true :=
  b5bh_04b_od8_ok_s0 <|
  b5bh_04b_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
