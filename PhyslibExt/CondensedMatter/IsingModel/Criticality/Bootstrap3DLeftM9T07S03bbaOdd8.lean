/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07S03bbaCore

/-!
# Mixed Odd Chunk 8 for `[0.516875,0.517]x[1.39775,1.397875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9t07s_03bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07s_03bba_od8_0 :
    m9t07s_03bba_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_1 :
    m9t07s_03bba_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_2 :
    m9t07s_03bba_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_3 :
    m9t07s_03bba_odBoxOk 8
      ⟨150, 151, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_4 :
    m9t07s_03bba_odBoxOk 8
      ⟨151, 152, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_5 :
    m9t07s_03bba_odBoxOk 8
      ⟨152, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_6 :
    m9t07s_03bba_odBoxOk 8
      ⟨153, 154, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_7 :
    m9t07s_03bba_odBoxOk 8
      ⟨154, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_8 :
    m9t07s_03bba_odBoxOk 8
      ⟨155, 156, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_9 :
    m9t07s_03bba_odBoxOk 8
      ⟨156, 157, 16, 39, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_10 :
    m9t07s_03bba_odBoxOk 8
      ⟨314, 315, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_11 :
    m9t07s_03bba_odBoxOk 8
      ⟨315, 316, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_12 :
    m9t07s_03bba_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_13 :
    m9t07s_03bba_odBoxOk 8
      ⟨317, 318, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_14 :
    m9t07s_03bba_odBoxOk 8
      ⟨318, 319, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_15 :
    m9t07s_03bba_odBoxOk 8
      ⟨319, 320, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_16 :
    m9t07s_03bba_odBoxOk 8
      ⟨640, 641, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_17 :
    m9t07s_03bba_odBoxOk 8
      ⟨641, 642, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_18 :
    m9t07s_03bba_odBoxOk 8
      ⟨642, 643, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_19 :
    m9t07s_03bba_odBoxOk 8
      ⟨643, 644, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_20 :
    m9t07s_03bba_odBoxOk 8
      ⟨644, 645, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_21 :
    m9t07s_03bba_odBoxOk 8
      ⟨645, 646, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_22 :
    m9t07s_03bba_odBoxOk 8
      ⟨646, 647, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_23 :
    m9t07s_03bba_odBoxOk 8
      ⟨647, 648, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_24 :
    m9t07s_03bba_odBoxOk 8
      ⟨648, 649, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_25 :
    m9t07s_03bba_odBoxOk 8
      ⟨649, 650, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_26 :
    m9t07s_03bba_odBoxOk 8
      ⟨650, 651, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_27 :
    m9t07s_03bba_odBoxOk 8
      ⟨651, 652, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_28 :
    m9t07s_03bba_odBoxOk 8
      ⟨652, 653, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_29 :
    m9t07s_03bba_odBoxOk 8
      ⟨653, 654, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_30 :
    m9t07s_03bba_odBoxOk 8
      ⟨654, 655, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_31 :
    m9t07s_03bba_odBoxOk 8
      ⟨655, 656, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_32 :
    m9t07s_03bba_odBoxOk 8
      ⟨656, 657, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_33 :
    m9t07s_03bba_odBoxOk 8
      ⟨657, 659, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_34 :
    m9t07s_03bba_odBoxOk 8
      ⟨659, 661, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_35 :
    m9t07s_03bba_odBoxOk 8
      ⟨661, 663, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_36 :
    m9t07s_03bba_odBoxOk 8
      ⟨663, 665, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_37 :
    m9t07s_03bba_odBoxOk 8
      ⟨665, 667, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_38 :
    m9t07s_03bba_odBoxOk 8
      ⟨667, 669, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_39 :
    m9t07s_03bba_odBoxOk 8
      ⟨669, 671, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_40 :
    m9t07s_03bba_odBoxOk 8
      ⟨671, 673, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_41 :
    m9t07s_03bba_odBoxOk 8
      ⟨673, 675, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_42 :
    m9t07s_03bba_odBoxOk 8
      ⟨675, 677, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_43 :
    m9t07s_03bba_odBoxOk 8
      ⟨677, 681, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_44 :
    m9t07s_03bba_odBoxOk 8
      ⟨681, 685, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_45 :
    m9t07s_03bba_odBoxOk 8
      ⟨685, 689, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_46 :
    m9t07s_03bba_odBoxOk 8
      ⟨689, 693, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_47 :
    m9t07s_03bba_odBoxOk 8
      ⟨693, 697, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_48 :
    m9t07s_03bba_odBoxOk 8
      ⟨697, 701, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_49 :
    m9t07s_03bba_odBoxOk 8
      ⟨701, 705, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_50 :
    m9t07s_03bba_odBoxOk 8
      ⟨705, 709, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_51 :
    m9t07s_03bba_odBoxOk 8
      ⟨709, 713, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_52 :
    m9t07s_03bba_odBoxOk 8
      ⟨713, 717, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_53 :
    m9t07s_03bba_odBoxOk 8
      ⟨717, 721, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_54 :
    m9t07s_03bba_odBoxOk 8
      ⟨721, 725, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_55 :
    m9t07s_03bba_odBoxOk 8
      ⟨725, 729, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_56 :
    m9t07s_03bba_odBoxOk 8
      ⟨729, 733, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_57 :
    m9t07s_03bba_odBoxOk 8
      ⟨733, 737, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_58 :
    m9t07s_03bba_odBoxOk 8
      ⟨737, 741, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_59 :
    m9t07s_03bba_odBoxOk 8
      ⟨741, 745, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_60 :
    m9t07s_03bba_odBoxOk 8
      ⟨745, 749, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_61 :
    m9t07s_03bba_odBoxOk 8
      ⟨749, 753, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_62 :
    m9t07s_03bba_odBoxOk 8
      ⟨753, 761, 64, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_63 :
    m9t07s_03bba_odBoxOk 8
      ⟨761, 769, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_64 :
    m9t07s_03bba_odBoxOk 8
      ⟨769, 777, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_65 :
    m9t07s_03bba_odBoxOk 8
      ⟨777, 785, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_66 :
    m9t07s_03bba_odBoxOk 8
      ⟨785, 793, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_67 :
    m9t07s_03bba_odBoxOk 8
      ⟨793, 801, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_68 :
    m9t07s_03bba_odBoxOk 8
      ⟨801, 809, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_69 :
    m9t07s_03bba_odBoxOk 8
      ⟨809, 817, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_70 :
    m9t07s_03bba_odBoxOk 8
      ⟨817, 825, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_71 :
    m9t07s_03bba_odBoxOk 8
      ⟨825, 833, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_72 :
    m9t07s_03bba_odBoxOk 8
      ⟨833, 841, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_73 :
    m9t07s_03bba_odBoxOk 8
      ⟨841, 849, 64, 35, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_74 :
    m9t07s_03bba_odBoxOk 8
      ⟨849, 857, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_75 :
    m9t07s_03bba_odBoxOk 8
      ⟨857, 865, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_76 :
    m9t07s_03bba_odBoxOk 8
      ⟨865, 873, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_77 :
    m9t07s_03bba_odBoxOk 8
      ⟨873, 881, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_78 :
    m9t07s_03bba_odBoxOk 8
      ⟨881, 889, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_79 :
    m9t07s_03bba_odBoxOk 8
      ⟨889, 905, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_80 :
    m9t07s_03bba_odBoxOk 8
      ⟨905, 921, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_81 :
    m9t07s_03bba_odBoxOk 8
      ⟨921, 937, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_82 :
    m9t07s_03bba_odBoxOk 8
      ⟨937, 953, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_83 :
    m9t07s_03bba_odBoxOk 8
      ⟨953, 969, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_84 :
    m9t07s_03bba_odBoxOk 8
      ⟨969, 985, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_85 :
    m9t07s_03bba_odBoxOk 8
      ⟨985, 1001, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_86 :
    m9t07s_03bba_odBoxOk 8
      ⟨1001, 1017, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_87 :
    m9t07s_03bba_odBoxOk 8
      ⟨1017, 1033, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_88 :
    m9t07s_03bba_odBoxOk 8
      ⟨1033, 1049, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_89 :
    m9t07s_03bba_odBoxOk 8
      ⟨1049, 1065, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_90 :
    m9t07s_03bba_odBoxOk 8
      ⟨1065, 1081, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_91 :
    m9t07s_03bba_odBoxOk 8
      ⟨1081, 1097, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_92 :
    m9t07s_03bba_odBoxOk 8
      ⟨1097, 1129, 64, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_93 :
    m9t07s_03bba_odBoxOk 8
      ⟨1129, 1161, 64, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_94 :
    m9t07s_03bba_odBoxOk 8
      ⟨1161, 1193, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_95 :
    m9t07s_03bba_odBoxOk 8
      ⟨1193, 1225, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_96 :
    m9t07s_03bba_odBoxOk 8
      ⟨1225, 1257, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_97 :
    m9t07s_03bba_odBoxOk 8
      ⟨1257, 1289, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_98 :
    m9t07s_03bba_odBoxOk 8
      ⟨1289, 1321, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_99 :
    m9t07s_03bba_odBoxOk 8
      ⟨1321, 1353, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_100 :
    m9t07s_03bba_odBoxOk 8
      ⟨1353, 1385, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_101 :
    m9t07s_03bba_odBoxOk 8
      ⟨1385, 1417, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_102 :
    m9t07s_03bba_odBoxOk 8
      ⟨1417, 1449, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_103 :
    m9t07s_03bba_odBoxOk 8
      ⟨1449, 1481, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_104 :
    m9t07s_03bba_odBoxOk 8
      ⟨1481, 1513, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_105 :
    m9t07s_03bba_odBoxOk 8
      ⟨1513, 1545, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_106 :
    m9t07s_03bba_odBoxOk 8
      ⟨1545, 1609, 64, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_107 :
    m9t07s_03bba_odBoxOk 8
      ⟨1609, 1673, 64, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_108 :
    m9t07s_03bba_odBoxOk 8
      ⟨1673, 1737, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_109 :
    m9t07s_03bba_odBoxOk 8
      ⟨1737, 1801, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_110 :
    m9t07s_03bba_odBoxOk 8
      ⟨1801, 1865, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_111 :
    m9t07s_03bba_odBoxOk 8
      ⟨1865, 1929, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_112 :
    m9t07s_03bba_odBoxOk 8
      ⟨1929, 1993, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_113 :
    m9t07s_03bba_odBoxOk 8
      ⟨1993, 2057, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_114 :
    m9t07s_03bba_odBoxOk 8
      ⟨2057, 2121, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_115 :
    m9t07s_03bba_odBoxOk 8
      ⟨2121, 2185, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_116 :
    m9t07s_03bba_odBoxOk 8
      ⟨2185, 2249, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_117 :
    m9t07s_03bba_odBoxOk 8
      ⟨2249, 2313, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_118 :
    m9t07s_03bba_odBoxOk 8
      ⟨2313, 2377, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_119 :
    m9t07s_03bba_odBoxOk 8
      ⟨2377, 2441, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_120 :
    m9t07s_03bba_odBoxOk 8
      ⟨2441, 2505, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_121 :
    m9t07s_03bba_odBoxOk 8
      ⟨2505, 2633, 64, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_122 :
    m9t07s_03bba_odBoxOk 8
      ⟨2633, 2761, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_123 :
    m9t07s_03bba_odBoxOk 8
      ⟨2761, 2889, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_124 :
    m9t07s_03bba_odBoxOk 8
      ⟨5778, 5961, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_125 :
    m9t07s_03bba_odBoxOk 8
      ⟨5961, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 8
      48 1
      745 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 8
      48 1
      9 1 (m9t07s_03bba_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_59 <|
  hr
private theorem m9t07s_03bba_od8_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 8
      48 1
      2441 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 8
      48 1
      745 64 (m9t07s_03bba_od8_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_119 <|
  hr
private theorem m9t07s_03bba_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 8
      48 1
      2441 64 m9t07s_03bba_od8_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od8_125 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07s_03bba_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 8
      48 1
      9 1 m9t07s_03bba_od8_boxes = true :=
  m9t07s_03bba_od8_ok_s0 <|
  m9t07s_03bba_od8_ok_s1 <|
  m9t07s_03bba_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
