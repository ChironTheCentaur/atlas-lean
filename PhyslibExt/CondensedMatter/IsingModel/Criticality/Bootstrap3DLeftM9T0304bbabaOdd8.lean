/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0304bbabaCore

/-!
# Mixed Odd Chunk 8 for `[0.516875,0.517]x[1.388,1.388125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9t03_04bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t03_04bbaba_od8_0 :
    m9t03_04bbaba_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_1 :
    m9t03_04bbaba_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_2 :
    m9t03_04bbaba_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_3 :
    m9t03_04bbaba_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_4 :
    m9t03_04bbaba_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_5 :
    m9t03_04bbaba_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_6 :
    m9t03_04bbaba_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_7 :
    m9t03_04bbaba_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_8 :
    m9t03_04bbaba_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_9 :
    m9t03_04bbaba_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_10 :
    m9t03_04bbaba_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_11 :
    m9t03_04bbaba_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_12 :
    m9t03_04bbaba_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_13 :
    m9t03_04bbaba_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_14 :
    m9t03_04bbaba_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_15 :
    m9t03_04bbaba_odBoxOk 8
      ⟨321, 322, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_16 :
    m9t03_04bbaba_odBoxOk 8
      ⟨644, 645, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_17 :
    m9t03_04bbaba_odBoxOk 8
      ⟨645, 646, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_18 :
    m9t03_04bbaba_odBoxOk 8
      ⟨646, 647, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_19 :
    m9t03_04bbaba_odBoxOk 8
      ⟨647, 648, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_20 :
    m9t03_04bbaba_odBoxOk 8
      ⟨648, 649, 64, 38, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_21 :
    m9t03_04bbaba_odBoxOk 8
      ⟨1298, 1299, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_22 :
    m9t03_04bbaba_odBoxOk 8
      ⟨1299, 1300, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_23 :
    m9t03_04bbaba_odBoxOk 8
      ⟨1300, 1301, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_24 :
    m9t03_04bbaba_odBoxOk 8
      ⟨1301, 1302, 128, 38, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_25 :
    m9t03_04bbaba_odBoxOk 8
      ⟨1302, 1303, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_26 :
    m9t03_04bbaba_odBoxOk 8
      ⟨1303, 1304, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_27 :
    m9t03_04bbaba_odBoxOk 8
      ⟨1304, 1305, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_28 :
    m9t03_04bbaba_odBoxOk 8
      ⟨1305, 1306, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_29 :
    m9t03_04bbaba_odBoxOk 8
      ⟨653, 654, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_30 :
    m9t03_04bbaba_odBoxOk 8
      ⟨654, 655, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_31 :
    m9t03_04bbaba_odBoxOk 8
      ⟨655, 656, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_32 :
    m9t03_04bbaba_odBoxOk 8
      ⟨656, 657, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_33 :
    m9t03_04bbaba_odBoxOk 8
      ⟨657, 659, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_34 :
    m9t03_04bbaba_odBoxOk 8
      ⟨659, 661, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_35 :
    m9t03_04bbaba_odBoxOk 8
      ⟨661, 663, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_36 :
    m9t03_04bbaba_odBoxOk 8
      ⟨663, 665, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_37 :
    m9t03_04bbaba_odBoxOk 8
      ⟨665, 667, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_38 :
    m9t03_04bbaba_odBoxOk 8
      ⟨667, 669, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_39 :
    m9t03_04bbaba_odBoxOk 8
      ⟨669, 673, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_40 :
    m9t03_04bbaba_odBoxOk 8
      ⟨673, 677, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_41 :
    m9t03_04bbaba_odBoxOk 8
      ⟨677, 681, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_42 :
    m9t03_04bbaba_odBoxOk 8
      ⟨681, 685, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_43 :
    m9t03_04bbaba_odBoxOk 8
      ⟨685, 689, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_44 :
    m9t03_04bbaba_odBoxOk 8
      ⟨689, 693, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_45 :
    m9t03_04bbaba_odBoxOk 8
      ⟨693, 697, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_46 :
    m9t03_04bbaba_odBoxOk 8
      ⟨697, 701, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_47 :
    m9t03_04bbaba_odBoxOk 8
      ⟨701, 705, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_48 :
    m9t03_04bbaba_odBoxOk 8
      ⟨705, 709, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_49 :
    m9t03_04bbaba_odBoxOk 8
      ⟨709, 713, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_50 :
    m9t03_04bbaba_odBoxOk 8
      ⟨713, 717, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_51 :
    m9t03_04bbaba_odBoxOk 8
      ⟨717, 725, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_52 :
    m9t03_04bbaba_odBoxOk 8
      ⟨725, 733, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_53 :
    m9t03_04bbaba_odBoxOk 8
      ⟨733, 741, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_54 :
    m9t03_04bbaba_odBoxOk 8
      ⟨741, 749, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_55 :
    m9t03_04bbaba_odBoxOk 8
      ⟨749, 757, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_56 :
    m9t03_04bbaba_odBoxOk 8
      ⟨757, 765, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_57 :
    m9t03_04bbaba_odBoxOk 8
      ⟨765, 773, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_58 :
    m9t03_04bbaba_odBoxOk 8
      ⟨773, 781, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_59 :
    m9t03_04bbaba_odBoxOk 8
      ⟨781, 789, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_60 :
    m9t03_04bbaba_odBoxOk 8
      ⟨789, 797, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_61 :
    m9t03_04bbaba_odBoxOk 8
      ⟨797, 805, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_62 :
    m9t03_04bbaba_odBoxOk 8
      ⟨805, 813, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_63 :
    m9t03_04bbaba_odBoxOk 8
      ⟨813, 821, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_64 :
    m9t03_04bbaba_odBoxOk 8
      ⟨821, 829, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_65 :
    m9t03_04bbaba_odBoxOk 8
      ⟨829, 837, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_66 :
    m9t03_04bbaba_odBoxOk 8
      ⟨837, 845, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_67 :
    m9t03_04bbaba_odBoxOk 8
      ⟨845, 853, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_68 :
    m9t03_04bbaba_odBoxOk 8
      ⟨853, 861, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_69 :
    m9t03_04bbaba_odBoxOk 8
      ⟨861, 869, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_70 :
    m9t03_04bbaba_odBoxOk 8
      ⟨869, 885, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_71 :
    m9t03_04bbaba_odBoxOk 8
      ⟨885, 901, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_72 :
    m9t03_04bbaba_odBoxOk 8
      ⟨901, 917, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_73 :
    m9t03_04bbaba_odBoxOk 8
      ⟨917, 933, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_74 :
    m9t03_04bbaba_odBoxOk 8
      ⟨933, 949, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_75 :
    m9t03_04bbaba_odBoxOk 8
      ⟨949, 965, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_76 :
    m9t03_04bbaba_odBoxOk 8
      ⟨965, 981, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_77 :
    m9t03_04bbaba_odBoxOk 8
      ⟨981, 997, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_78 :
    m9t03_04bbaba_odBoxOk 8
      ⟨997, 1013, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_79 :
    m9t03_04bbaba_odBoxOk 8
      ⟨1013, 1029, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_80 :
    m9t03_04bbaba_odBoxOk 8
      ⟨1029, 1045, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_81 :
    m9t03_04bbaba_odBoxOk 8
      ⟨1045, 1061, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_82 :
    m9t03_04bbaba_odBoxOk 8
      ⟨1061, 1077, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_83 :
    m9t03_04bbaba_odBoxOk 8
      ⟨1077, 1109, 64, 32, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_84 :
    m9t03_04bbaba_odBoxOk 8
      ⟨1109, 1141, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_85 :
    m9t03_04bbaba_odBoxOk 8
      ⟨1141, 1173, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_86 :
    m9t03_04bbaba_odBoxOk 8
      ⟨1173, 1205, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_87 :
    m9t03_04bbaba_odBoxOk 8
      ⟨1205, 1237, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_88 :
    m9t03_04bbaba_odBoxOk 8
      ⟨1237, 1269, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_89 :
    m9t03_04bbaba_odBoxOk 8
      ⟨1269, 1301, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_90 :
    m9t03_04bbaba_odBoxOk 8
      ⟨1301, 1333, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_91 :
    m9t03_04bbaba_odBoxOk 8
      ⟨1333, 1365, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_92 :
    m9t03_04bbaba_odBoxOk 8
      ⟨1365, 1397, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_93 :
    m9t03_04bbaba_odBoxOk 8
      ⟨1397, 1429, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_94 :
    m9t03_04bbaba_odBoxOk 8
      ⟨1429, 1461, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_95 :
    m9t03_04bbaba_odBoxOk 8
      ⟨1461, 1493, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_96 :
    m9t03_04bbaba_odBoxOk 8
      ⟨1493, 1557, 64, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_97 :
    m9t03_04bbaba_odBoxOk 8
      ⟨1557, 1621, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_98 :
    m9t03_04bbaba_odBoxOk 8
      ⟨1621, 1685, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_99 :
    m9t03_04bbaba_odBoxOk 8
      ⟨1685, 1749, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_100 :
    m9t03_04bbaba_odBoxOk 8
      ⟨1749, 1813, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_101 :
    m9t03_04bbaba_odBoxOk 8
      ⟨1813, 1877, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_102 :
    m9t03_04bbaba_odBoxOk 8
      ⟨1877, 1941, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_103 :
    m9t03_04bbaba_odBoxOk 8
      ⟨1941, 2005, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_104 :
    m9t03_04bbaba_odBoxOk 8
      ⟨2005, 2069, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_105 :
    m9t03_04bbaba_odBoxOk 8
      ⟨2069, 2133, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_106 :
    m9t03_04bbaba_odBoxOk 8
      ⟨2133, 2197, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_107 :
    m9t03_04bbaba_odBoxOk 8
      ⟨2197, 2261, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_108 :
    m9t03_04bbaba_odBoxOk 8
      ⟨2261, 2325, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_109 :
    m9t03_04bbaba_odBoxOk 8
      ⟨2325, 2389, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_110 :
    m9t03_04bbaba_odBoxOk 8
      ⟨2389, 2517, 64, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_111 :
    m9t03_04bbaba_odBoxOk 8
      ⟨2517, 2645, 64, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_112 :
    m9t03_04bbaba_odBoxOk 8
      ⟨2645, 2773, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_113 :
    m9t03_04bbaba_odBoxOk 8
      ⟨2773, 2901, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_114 :
    m9t03_04bbaba_odBoxOk 8
      ⟨5802, 5973, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_115 :
    m9t03_04bbaba_odBoxOk 8
      ⟨5973, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbaba_pPos m9t03_04bbaba_pNeg m9t03_04bbaba_pPosCol m9t03_04bbaba_pNegCol
      4135 4136 11104 11105 8000 8
      48 1
      789 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbaba_pPos m9t03_04bbaba_pNeg m9t03_04bbaba_pPosCol m9t03_04bbaba_pNegCol
      4135 4136 11104 11105 8000 8
      48 1
      9 1 (m9t03_04bbaba_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_59 <|
  hr
private theorem m9t03_04bbaba_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbaba_pPos m9t03_04bbaba_pNeg m9t03_04bbaba_pPosCol m9t03_04bbaba_pNegCol
      4135 4136 11104 11105 8000 8
      48 1
      789 64 m9t03_04bbaba_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od8_115 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t03_04bbaba_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbaba_pPos m9t03_04bbaba_pNeg m9t03_04bbaba_pPosCol m9t03_04bbaba_pNegCol
      4135 4136 11104 11105 8000 8
      48 1
      9 1 m9t03_04bbaba_od8_boxes = true :=
  m9t03_04bbaba_od8_ok_s0 <|
  m9t03_04bbaba_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
