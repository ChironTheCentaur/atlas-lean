/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T06U01bbbaCore

/-!
# Mixed Odd Chunk 8 for `[0.51675,0.516875]x[1.39625,1.3965]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9t06u_01bbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06u_01bbba_od8_0 :
    m9t06u_01bbba_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_1 :
    m9t06u_01bbba_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_2 :
    m9t06u_01bbba_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_3 :
    m9t06u_01bbba_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_4 :
    m9t06u_01bbba_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_5 :
    m9t06u_01bbba_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_6 :
    m9t06u_01bbba_odBoxOk 8
      ⟨154, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_7 :
    m9t06u_01bbba_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_8 :
    m9t06u_01bbba_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_9 :
    m9t06u_01bbba_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_10 :
    m9t06u_01bbba_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_11 :
    m9t06u_01bbba_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_12 :
    m9t06u_01bbba_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_13 :
    m9t06u_01bbba_odBoxOk 8
      ⟨319, 320, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_14 :
    m9t06u_01bbba_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_15 :
    m9t06u_01bbba_odBoxOk 8
      ⟨321, 322, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_16 :
    m9t06u_01bbba_odBoxOk 8
      ⟨322, 323, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_17 :
    m9t06u_01bbba_odBoxOk 8
      ⟨646, 647, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_18 :
    m9t06u_01bbba_odBoxOk 8
      ⟨647, 648, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_19 :
    m9t06u_01bbba_odBoxOk 8
      ⟨648, 649, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_20 :
    m9t06u_01bbba_odBoxOk 8
      ⟨649, 650, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_21 :
    m9t06u_01bbba_odBoxOk 8
      ⟨650, 651, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_22 :
    m9t06u_01bbba_odBoxOk 8
      ⟨651, 653, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_23 :
    m9t06u_01bbba_odBoxOk 8
      ⟨653, 655, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_24 :
    m9t06u_01bbba_odBoxOk 8
      ⟨655, 657, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_25 :
    m9t06u_01bbba_odBoxOk 8
      ⟨657, 659, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_26 :
    m9t06u_01bbba_odBoxOk 8
      ⟨659, 661, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_27 :
    m9t06u_01bbba_odBoxOk 8
      ⟨661, 663, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_28 :
    m9t06u_01bbba_odBoxOk 8
      ⟨663, 665, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_29 :
    m9t06u_01bbba_odBoxOk 8
      ⟨665, 669, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_30 :
    m9t06u_01bbba_odBoxOk 8
      ⟨669, 673, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_31 :
    m9t06u_01bbba_odBoxOk 8
      ⟨673, 677, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_32 :
    m9t06u_01bbba_odBoxOk 8
      ⟨677, 681, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_33 :
    m9t06u_01bbba_odBoxOk 8
      ⟨681, 685, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_34 :
    m9t06u_01bbba_odBoxOk 8
      ⟨685, 689, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_35 :
    m9t06u_01bbba_odBoxOk 8
      ⟨689, 693, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_36 :
    m9t06u_01bbba_odBoxOk 8
      ⟨693, 697, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_37 :
    m9t06u_01bbba_odBoxOk 8
      ⟨697, 701, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_38 :
    m9t06u_01bbba_odBoxOk 8
      ⟨701, 705, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_39 :
    m9t06u_01bbba_odBoxOk 8
      ⟨705, 709, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_40 :
    m9t06u_01bbba_odBoxOk 8
      ⟨709, 717, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_41 :
    m9t06u_01bbba_odBoxOk 8
      ⟨717, 725, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_42 :
    m9t06u_01bbba_odBoxOk 8
      ⟨725, 733, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_43 :
    m9t06u_01bbba_odBoxOk 8
      ⟨733, 741, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_44 :
    m9t06u_01bbba_odBoxOk 8
      ⟨741, 749, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_45 :
    m9t06u_01bbba_odBoxOk 8
      ⟨749, 757, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_46 :
    m9t06u_01bbba_odBoxOk 8
      ⟨757, 765, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_47 :
    m9t06u_01bbba_odBoxOk 8
      ⟨765, 773, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_48 :
    m9t06u_01bbba_odBoxOk 8
      ⟨773, 781, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_49 :
    m9t06u_01bbba_odBoxOk 8
      ⟨781, 789, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_50 :
    m9t06u_01bbba_odBoxOk 8
      ⟨789, 797, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_51 :
    m9t06u_01bbba_odBoxOk 8
      ⟨797, 805, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_52 :
    m9t06u_01bbba_odBoxOk 8
      ⟨805, 813, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_53 :
    m9t06u_01bbba_odBoxOk 8
      ⟨813, 821, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_54 :
    m9t06u_01bbba_odBoxOk 8
      ⟨821, 829, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_55 :
    m9t06u_01bbba_odBoxOk 8
      ⟨829, 837, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_56 :
    m9t06u_01bbba_odBoxOk 8
      ⟨837, 845, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_57 :
    m9t06u_01bbba_odBoxOk 8
      ⟨845, 853, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_58 :
    m9t06u_01bbba_odBoxOk 8
      ⟨853, 861, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_59 :
    m9t06u_01bbba_odBoxOk 8
      ⟨861, 869, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_60 :
    m9t06u_01bbba_odBoxOk 8
      ⟨869, 877, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_61 :
    m9t06u_01bbba_odBoxOk 8
      ⟨877, 885, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_62 :
    m9t06u_01bbba_odBoxOk 8
      ⟨885, 893, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_63 :
    m9t06u_01bbba_odBoxOk 8
      ⟨893, 901, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_64 :
    m9t06u_01bbba_odBoxOk 8
      ⟨901, 909, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_65 :
    m9t06u_01bbba_odBoxOk 8
      ⟨909, 917, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_66 :
    m9t06u_01bbba_odBoxOk 8
      ⟨917, 925, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_67 :
    m9t06u_01bbba_odBoxOk 8
      ⟨925, 941, 64, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_68 :
    m9t06u_01bbba_odBoxOk 8
      ⟨941, 957, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_69 :
    m9t06u_01bbba_odBoxOk 8
      ⟨957, 973, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_70 :
    m9t06u_01bbba_odBoxOk 8
      ⟨973, 989, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_71 :
    m9t06u_01bbba_odBoxOk 8
      ⟨989, 1005, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_72 :
    m9t06u_01bbba_odBoxOk 8
      ⟨1005, 1021, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_73 :
    m9t06u_01bbba_odBoxOk 8
      ⟨1021, 1037, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_74 :
    m9t06u_01bbba_odBoxOk 8
      ⟨1037, 1053, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_75 :
    m9t06u_01bbba_odBoxOk 8
      ⟨1053, 1069, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_76 :
    m9t06u_01bbba_odBoxOk 8
      ⟨1069, 1085, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_77 :
    m9t06u_01bbba_odBoxOk 8
      ⟨1085, 1101, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_78 :
    m9t06u_01bbba_odBoxOk 8
      ⟨1101, 1117, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_79 :
    m9t06u_01bbba_odBoxOk 8
      ⟨1117, 1133, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_80 :
    m9t06u_01bbba_odBoxOk 8
      ⟨1133, 1165, 64, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_81 :
    m9t06u_01bbba_odBoxOk 8
      ⟨1165, 1197, 64, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_82 :
    m9t06u_01bbba_odBoxOk 8
      ⟨1197, 1229, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_83 :
    m9t06u_01bbba_odBoxOk 8
      ⟨1229, 1261, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_84 :
    m9t06u_01bbba_odBoxOk 8
      ⟨1261, 1293, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_85 :
    m9t06u_01bbba_odBoxOk 8
      ⟨1293, 1325, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_86 :
    m9t06u_01bbba_odBoxOk 8
      ⟨1325, 1357, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_87 :
    m9t06u_01bbba_odBoxOk 8
      ⟨1357, 1389, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_88 :
    m9t06u_01bbba_odBoxOk 8
      ⟨1389, 1421, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_89 :
    m9t06u_01bbba_odBoxOk 8
      ⟨1421, 1453, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_90 :
    m9t06u_01bbba_odBoxOk 8
      ⟨1453, 1485, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_91 :
    m9t06u_01bbba_odBoxOk 8
      ⟨1485, 1517, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_92 :
    m9t06u_01bbba_odBoxOk 8
      ⟨1517, 1549, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_93 :
    m9t06u_01bbba_odBoxOk 8
      ⟨1549, 1613, 64, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_94 :
    m9t06u_01bbba_odBoxOk 8
      ⟨1613, 1677, 64, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_95 :
    m9t06u_01bbba_odBoxOk 8
      ⟨1677, 1741, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_96 :
    m9t06u_01bbba_odBoxOk 8
      ⟨1741, 1805, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_97 :
    m9t06u_01bbba_odBoxOk 8
      ⟨1805, 1869, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_98 :
    m9t06u_01bbba_odBoxOk 8
      ⟨1869, 1933, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_99 :
    m9t06u_01bbba_odBoxOk 8
      ⟨1933, 1997, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_100 :
    m9t06u_01bbba_odBoxOk 8
      ⟨1997, 2061, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_101 :
    m9t06u_01bbba_odBoxOk 8
      ⟨2061, 2125, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_102 :
    m9t06u_01bbba_odBoxOk 8
      ⟨2125, 2189, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_103 :
    m9t06u_01bbba_odBoxOk 8
      ⟨2189, 2253, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_104 :
    m9t06u_01bbba_odBoxOk 8
      ⟨2253, 2317, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_105 :
    m9t06u_01bbba_odBoxOk 8
      ⟨2317, 2381, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_106 :
    m9t06u_01bbba_odBoxOk 8
      ⟨2381, 2445, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_107 :
    m9t06u_01bbba_odBoxOk 8
      ⟨2445, 2509, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_108 :
    m9t06u_01bbba_odBoxOk 8
      ⟨2509, 2573, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_109 :
    m9t06u_01bbba_odBoxOk 8
      ⟨2573, 2701, 64, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_110 :
    m9t06u_01bbba_odBoxOk 8
      ⟨2701, 2829, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_111 :
    m9t06u_01bbba_odBoxOk 8
      ⟨5658, 5901, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_112 :
    m9t06u_01bbba_odBoxOk 8
      ⟨5901, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbba_pPos m9t06u_01bbba_pNeg m9t06u_01bbba_pPosCol m9t06u_01bbba_pNegCol
      4134 4135 11170 11172 8000 8
      48 1
      869 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbba_pPos m9t06u_01bbba_pNeg m9t06u_01bbba_pPosCol m9t06u_01bbba_pNegCol
      4134 4135 11170 11172 8000 8
      48 1
      9 1 (m9t06u_01bbba_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_59 <|
  hr
private theorem m9t06u_01bbba_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbba_pPos m9t06u_01bbba_pNeg m9t06u_01bbba_pPosCol m9t06u_01bbba_pNegCol
      4134 4135 11170 11172 8000 8
      48 1
      869 64 m9t06u_01bbba_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od8_112 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t06u_01bbba_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbba_pPos m9t06u_01bbba_pNeg m9t06u_01bbba_pPosCol m9t06u_01bbba_pNegCol
      4134 4135 11170 11172 8000 8
      48 1
      9 1 m9t06u_01bbba_od8_boxes = true :=
  m9t06u_01bbba_od8_ok_s0 <|
  m9t06u_01bbba_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
