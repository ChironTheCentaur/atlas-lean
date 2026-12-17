/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbbbaCore

/-!
# Mixed Odd Chunk 8 for `[0.517656,0.5177]x[1.397875,1.397938]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `b6sh_07bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sh_07bbbba_od8_0 :
    b6sh_07bbbba_odBoxOk 8
      ⟨72, 73, 8, 39, 11, 0, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_1 :
    b6sh_07bbbba_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_2 :
    b6sh_07bbbba_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_3 :
    b6sh_07bbbba_odBoxOk 8
      ⟨75, 76, 8, 39, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_4 :
    b6sh_07bbbba_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_5 :
    b6sh_07bbbba_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_6 :
    b6sh_07bbbba_odBoxOk 8
      ⟨154, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_7 :
    b6sh_07bbbba_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_8 :
    b6sh_07bbbba_odBoxOk 8
      ⟨156, 157, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_9 :
    b6sh_07bbbba_odBoxOk 8
      ⟨314, 315, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_10 :
    b6sh_07bbbba_odBoxOk 8
      ⟨315, 316, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_11 :
    b6sh_07bbbba_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_12 :
    b6sh_07bbbba_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_13 :
    b6sh_07bbbba_odBoxOk 8
      ⟨318, 319, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_14 :
    b6sh_07bbbba_odBoxOk 8
      ⟨319, 320, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_15 :
    b6sh_07bbbba_odBoxOk 8
      ⟨320, 321, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_16 :
    b6sh_07bbbba_odBoxOk 8
      ⟨642, 643, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_17 :
    b6sh_07bbbba_odBoxOk 8
      ⟨643, 644, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_18 :
    b6sh_07bbbba_odBoxOk 8
      ⟨644, 645, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_19 :
    b6sh_07bbbba_odBoxOk 8
      ⟨645, 646, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_20 :
    b6sh_07bbbba_odBoxOk 8
      ⟨646, 647, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_21 :
    b6sh_07bbbba_odBoxOk 8
      ⟨647, 648, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_22 :
    b6sh_07bbbba_odBoxOk 8
      ⟨648, 649, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_23 :
    b6sh_07bbbba_odBoxOk 8
      ⟨649, 650, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_24 :
    b6sh_07bbbba_odBoxOk 8
      ⟨650, 651, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_25 :
    b6sh_07bbbba_odBoxOk 8
      ⟨651, 652, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_26 :
    b6sh_07bbbba_odBoxOk 8
      ⟨652, 653, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_27 :
    b6sh_07bbbba_odBoxOk 8
      ⟨653, 654, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_28 :
    b6sh_07bbbba_odBoxOk 8
      ⟨654, 655, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_29 :
    b6sh_07bbbba_odBoxOk 8
      ⟨655, 657, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_30 :
    b6sh_07bbbba_odBoxOk 8
      ⟨657, 659, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_31 :
    b6sh_07bbbba_odBoxOk 8
      ⟨659, 661, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_32 :
    b6sh_07bbbba_odBoxOk 8
      ⟨661, 663, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_33 :
    b6sh_07bbbba_odBoxOk 8
      ⟨663, 665, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_34 :
    b6sh_07bbbba_odBoxOk 8
      ⟨665, 667, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_35 :
    b6sh_07bbbba_odBoxOk 8
      ⟨667, 669, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_36 :
    b6sh_07bbbba_odBoxOk 8
      ⟨669, 673, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_37 :
    b6sh_07bbbba_odBoxOk 8
      ⟨673, 677, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_38 :
    b6sh_07bbbba_odBoxOk 8
      ⟨677, 681, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_39 :
    b6sh_07bbbba_odBoxOk 8
      ⟨681, 685, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_40 :
    b6sh_07bbbba_odBoxOk 8
      ⟨685, 689, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_41 :
    b6sh_07bbbba_odBoxOk 8
      ⟨689, 693, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_42 :
    b6sh_07bbbba_odBoxOk 8
      ⟨693, 697, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_43 :
    b6sh_07bbbba_odBoxOk 8
      ⟨697, 701, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_44 :
    b6sh_07bbbba_odBoxOk 8
      ⟨701, 705, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_45 :
    b6sh_07bbbba_odBoxOk 8
      ⟨705, 709, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_46 :
    b6sh_07bbbba_odBoxOk 8
      ⟨709, 713, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_47 :
    b6sh_07bbbba_odBoxOk 8
      ⟨713, 717, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_48 :
    b6sh_07bbbba_odBoxOk 8
      ⟨717, 721, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_49 :
    b6sh_07bbbba_odBoxOk 8
      ⟨721, 725, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_50 :
    b6sh_07bbbba_odBoxOk 8
      ⟨725, 729, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_51 :
    b6sh_07bbbba_odBoxOk 8
      ⟨729, 733, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_52 :
    b6sh_07bbbba_odBoxOk 8
      ⟨733, 741, 64, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_53 :
    b6sh_07bbbba_odBoxOk 8
      ⟨741, 749, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_54 :
    b6sh_07bbbba_odBoxOk 8
      ⟨749, 757, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_55 :
    b6sh_07bbbba_odBoxOk 8
      ⟨757, 765, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_56 :
    b6sh_07bbbba_odBoxOk 8
      ⟨765, 773, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_57 :
    b6sh_07bbbba_odBoxOk 8
      ⟨773, 781, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_58 :
    b6sh_07bbbba_odBoxOk 8
      ⟨781, 789, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_59 :
    b6sh_07bbbba_odBoxOk 8
      ⟨789, 797, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_60 :
    b6sh_07bbbba_odBoxOk 8
      ⟨797, 805, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_61 :
    b6sh_07bbbba_odBoxOk 8
      ⟨805, 813, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_62 :
    b6sh_07bbbba_odBoxOk 8
      ⟨813, 821, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_63 :
    b6sh_07bbbba_odBoxOk 8
      ⟨821, 829, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_64 :
    b6sh_07bbbba_odBoxOk 8
      ⟨829, 837, 64, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_65 :
    b6sh_07bbbba_odBoxOk 8
      ⟨837, 845, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_66 :
    b6sh_07bbbba_odBoxOk 8
      ⟨845, 853, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_67 :
    b6sh_07bbbba_odBoxOk 8
      ⟨853, 861, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_68 :
    b6sh_07bbbba_odBoxOk 8
      ⟨861, 869, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_69 :
    b6sh_07bbbba_odBoxOk 8
      ⟨869, 877, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_70 :
    b6sh_07bbbba_odBoxOk 8
      ⟨877, 885, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_71 :
    b6sh_07bbbba_odBoxOk 8
      ⟨885, 893, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_72 :
    b6sh_07bbbba_odBoxOk 8
      ⟨893, 901, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_73 :
    b6sh_07bbbba_odBoxOk 8
      ⟨901, 909, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_74 :
    b6sh_07bbbba_odBoxOk 8
      ⟨909, 917, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_75 :
    b6sh_07bbbba_odBoxOk 8
      ⟨917, 933, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_76 :
    b6sh_07bbbba_odBoxOk 8
      ⟨933, 949, 64, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_77 :
    b6sh_07bbbba_odBoxOk 8
      ⟨949, 965, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_78 :
    b6sh_07bbbba_odBoxOk 8
      ⟨965, 981, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_79 :
    b6sh_07bbbba_odBoxOk 8
      ⟨981, 997, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_80 :
    b6sh_07bbbba_odBoxOk 8
      ⟨997, 1013, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_81 :
    b6sh_07bbbba_odBoxOk 8
      ⟨1013, 1029, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_82 :
    b6sh_07bbbba_odBoxOk 8
      ⟨1029, 1045, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_83 :
    b6sh_07bbbba_odBoxOk 8
      ⟨1045, 1061, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_84 :
    b6sh_07bbbba_odBoxOk 8
      ⟨1061, 1077, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_85 :
    b6sh_07bbbba_odBoxOk 8
      ⟨1077, 1093, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_86 :
    b6sh_07bbbba_odBoxOk 8
      ⟨1093, 1109, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_87 :
    b6sh_07bbbba_odBoxOk 8
      ⟨1109, 1125, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_88 :
    b6sh_07bbbba_odBoxOk 8
      ⟨1125, 1157, 64, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_89 :
    b6sh_07bbbba_odBoxOk 8
      ⟨1157, 1189, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_90 :
    b6sh_07bbbba_odBoxOk 8
      ⟨1189, 1221, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_91 :
    b6sh_07bbbba_odBoxOk 8
      ⟨1221, 1253, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_92 :
    b6sh_07bbbba_odBoxOk 8
      ⟨1253, 1285, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_93 :
    b6sh_07bbbba_odBoxOk 8
      ⟨1285, 1317, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_94 :
    b6sh_07bbbba_odBoxOk 8
      ⟨1317, 1349, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_95 :
    b6sh_07bbbba_odBoxOk 8
      ⟨1349, 1381, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_96 :
    b6sh_07bbbba_odBoxOk 8
      ⟨1381, 1413, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_97 :
    b6sh_07bbbba_odBoxOk 8
      ⟨1413, 1445, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_98 :
    b6sh_07bbbba_odBoxOk 8
      ⟨1445, 1477, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_99 :
    b6sh_07bbbba_odBoxOk 8
      ⟨1477, 1509, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_100 :
    b6sh_07bbbba_odBoxOk 8
      ⟨1509, 1541, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_101 :
    b6sh_07bbbba_odBoxOk 8
      ⟨1541, 1605, 64, 24, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_102 :
    b6sh_07bbbba_odBoxOk 8
      ⟨1605, 1669, 64, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_103 :
    b6sh_07bbbba_odBoxOk 8
      ⟨1669, 1733, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_104 :
    b6sh_07bbbba_odBoxOk 8
      ⟨1733, 1797, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_105 :
    b6sh_07bbbba_odBoxOk 8
      ⟨1797, 1861, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_106 :
    b6sh_07bbbba_odBoxOk 8
      ⟨1861, 1925, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_107 :
    b6sh_07bbbba_odBoxOk 8
      ⟨1925, 1989, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_108 :
    b6sh_07bbbba_odBoxOk 8
      ⟨1989, 2053, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_109 :
    b6sh_07bbbba_odBoxOk 8
      ⟨2053, 2117, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_110 :
    b6sh_07bbbba_odBoxOk 8
      ⟨2117, 2181, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_111 :
    b6sh_07bbbba_odBoxOk 8
      ⟨2181, 2245, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_112 :
    b6sh_07bbbba_odBoxOk 8
      ⟨2245, 2309, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_113 :
    b6sh_07bbbba_odBoxOk 8
      ⟨2309, 2373, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_114 :
    b6sh_07bbbba_odBoxOk 8
      ⟨2373, 2437, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_115 :
    b6sh_07bbbba_odBoxOk 8
      ⟨2437, 2501, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_116 :
    b6sh_07bbbba_odBoxOk 8
      ⟨2501, 2629, 64, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_117 :
    b6sh_07bbbba_odBoxOk 8
      ⟨2629, 2757, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_118 :
    b6sh_07bbbba_odBoxOk 8
      ⟨2757, 2885, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_119 :
    b6sh_07bbbba_odBoxOk 8
      ⟨5770, 5957, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_120 :
    b6sh_07bbbba_odBoxOk 8
      ⟨5957, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 8
      48 1
      797 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 8
      48 1
      9 1 (b6sh_07bbbba_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_59 <|
  hr
private theorem b6sh_07bbbba_od8_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 8
      48 1
      5957 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 8
      48 1
      797 64 (b6sh_07bbbba_od8_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_119 <|
  hr
private theorem b6sh_07bbbba_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 8
      48 1
      5957 128 b6sh_07bbbba_od8_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od8_120 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6sh_07bbbba_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 8
      48 1
      9 1 b6sh_07bbbba_od8_boxes = true :=
  b6sh_07bbbba_od8_ok_s0 <|
  b6sh_07bbbba_od8_ok_s1 <|
  b6sh_07bbbba_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
