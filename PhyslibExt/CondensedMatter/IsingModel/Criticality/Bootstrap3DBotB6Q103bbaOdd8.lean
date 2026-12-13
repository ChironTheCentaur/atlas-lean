/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103bbaCore

/-!
# Mixed Odd Chunk 8 for `[0.518225,0.5184]x[1.396,1.39625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `b6q1_03bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6q1_03bba_od8_0 :
    b6q1_03bba_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_1 :
    b6q1_03bba_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_2 :
    b6q1_03bba_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_3 :
    b6q1_03bba_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_4 :
    b6q1_03bba_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_5 :
    b6q1_03bba_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_6 :
    b6q1_03bba_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_7 :
    b6q1_03bba_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_8 :
    b6q1_03bba_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_9 :
    b6q1_03bba_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_10 :
    b6q1_03bba_odBoxOk 8
      ⟨316, 317, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_11 :
    b6q1_03bba_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_12 :
    b6q1_03bba_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_13 :
    b6q1_03bba_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_14 :
    b6q1_03bba_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_15 :
    b6q1_03bba_odBoxOk 8
      ⟨321, 322, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_16 :
    b6q1_03bba_odBoxOk 8
      ⟨644, 645, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_17 :
    b6q1_03bba_odBoxOk 8
      ⟨645, 646, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_18 :
    b6q1_03bba_odBoxOk 8
      ⟨646, 647, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_19 :
    b6q1_03bba_odBoxOk 8
      ⟨647, 648, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_20 :
    b6q1_03bba_odBoxOk 8
      ⟨648, 649, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_21 :
    b6q1_03bba_odBoxOk 8
      ⟨649, 650, 64, 38, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_22 :
    b6q1_03bba_odBoxOk 8
      ⟨1300, 1301, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_23 :
    b6q1_03bba_odBoxOk 8
      ⟨1301, 1302, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_24 :
    b6q1_03bba_odBoxOk 8
      ⟨1302, 1303, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_25 :
    b6q1_03bba_odBoxOk 8
      ⟨1303, 1304, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_26 :
    b6q1_03bba_odBoxOk 8
      ⟨652, 653, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_27 :
    b6q1_03bba_odBoxOk 8
      ⟨653, 654, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_28 :
    b6q1_03bba_odBoxOk 8
      ⟨654, 655, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_29 :
    b6q1_03bba_odBoxOk 8
      ⟨655, 656, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_30 :
    b6q1_03bba_odBoxOk 8
      ⟨656, 657, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_31 :
    b6q1_03bba_odBoxOk 8
      ⟨657, 659, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_32 :
    b6q1_03bba_odBoxOk 8
      ⟨659, 661, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_33 :
    b6q1_03bba_odBoxOk 8
      ⟨661, 663, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_34 :
    b6q1_03bba_odBoxOk 8
      ⟨663, 665, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_35 :
    b6q1_03bba_odBoxOk 8
      ⟨665, 667, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_36 :
    b6q1_03bba_odBoxOk 8
      ⟨667, 669, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_37 :
    b6q1_03bba_odBoxOk 8
      ⟨669, 673, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_38 :
    b6q1_03bba_odBoxOk 8
      ⟨673, 677, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_39 :
    b6q1_03bba_odBoxOk 8
      ⟨677, 681, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_40 :
    b6q1_03bba_odBoxOk 8
      ⟨681, 685, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_41 :
    b6q1_03bba_odBoxOk 8
      ⟨685, 689, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_42 :
    b6q1_03bba_odBoxOk 8
      ⟨689, 693, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_43 :
    b6q1_03bba_odBoxOk 8
      ⟨693, 697, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_44 :
    b6q1_03bba_odBoxOk 8
      ⟨697, 701, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_45 :
    b6q1_03bba_odBoxOk 8
      ⟨701, 705, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_46 :
    b6q1_03bba_odBoxOk 8
      ⟨705, 709, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_47 :
    b6q1_03bba_odBoxOk 8
      ⟨709, 713, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_48 :
    b6q1_03bba_odBoxOk 8
      ⟨713, 717, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_49 :
    b6q1_03bba_odBoxOk 8
      ⟨717, 721, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_50 :
    b6q1_03bba_odBoxOk 8
      ⟨721, 729, 64, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_51 :
    b6q1_03bba_odBoxOk 8
      ⟨729, 737, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_52 :
    b6q1_03bba_odBoxOk 8
      ⟨737, 745, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_53 :
    b6q1_03bba_odBoxOk 8
      ⟨745, 753, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_54 :
    b6q1_03bba_odBoxOk 8
      ⟨753, 761, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_55 :
    b6q1_03bba_odBoxOk 8
      ⟨761, 769, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_56 :
    b6q1_03bba_odBoxOk 8
      ⟨769, 777, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_57 :
    b6q1_03bba_odBoxOk 8
      ⟨777, 785, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_58 :
    b6q1_03bba_odBoxOk 8
      ⟨785, 793, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_59 :
    b6q1_03bba_odBoxOk 8
      ⟨793, 801, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_60 :
    b6q1_03bba_odBoxOk 8
      ⟨801, 809, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_61 :
    b6q1_03bba_odBoxOk 8
      ⟨809, 817, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_62 :
    b6q1_03bba_odBoxOk 8
      ⟨817, 825, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_63 :
    b6q1_03bba_odBoxOk 8
      ⟨825, 833, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_64 :
    b6q1_03bba_odBoxOk 8
      ⟨833, 841, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_65 :
    b6q1_03bba_odBoxOk 8
      ⟨841, 849, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_66 :
    b6q1_03bba_odBoxOk 8
      ⟨849, 857, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_67 :
    b6q1_03bba_odBoxOk 8
      ⟨857, 865, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_68 :
    b6q1_03bba_odBoxOk 8
      ⟨865, 873, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_69 :
    b6q1_03bba_odBoxOk 8
      ⟨873, 881, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_70 :
    b6q1_03bba_odBoxOk 8
      ⟨881, 889, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_71 :
    b6q1_03bba_odBoxOk 8
      ⟨889, 897, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_72 :
    b6q1_03bba_odBoxOk 8
      ⟨897, 905, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_73 :
    b6q1_03bba_odBoxOk 8
      ⟨905, 913, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_74 :
    b6q1_03bba_odBoxOk 8
      ⟨913, 929, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_75 :
    b6q1_03bba_odBoxOk 8
      ⟨929, 945, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_76 :
    b6q1_03bba_odBoxOk 8
      ⟨945, 961, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_77 :
    b6q1_03bba_odBoxOk 8
      ⟨961, 977, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_78 :
    b6q1_03bba_odBoxOk 8
      ⟨977, 993, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_79 :
    b6q1_03bba_odBoxOk 8
      ⟨993, 1009, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_80 :
    b6q1_03bba_odBoxOk 8
      ⟨1009, 1025, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_81 :
    b6q1_03bba_odBoxOk 8
      ⟨1025, 1041, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_82 :
    b6q1_03bba_odBoxOk 8
      ⟨1041, 1057, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_83 :
    b6q1_03bba_odBoxOk 8
      ⟨1057, 1073, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_84 :
    b6q1_03bba_odBoxOk 8
      ⟨1073, 1089, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_85 :
    b6q1_03bba_odBoxOk 8
      ⟨1089, 1105, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_86 :
    b6q1_03bba_odBoxOk 8
      ⟨1105, 1121, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_87 :
    b6q1_03bba_odBoxOk 8
      ⟨1121, 1153, 64, 31, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_88 :
    b6q1_03bba_odBoxOk 8
      ⟨1153, 1185, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_89 :
    b6q1_03bba_odBoxOk 8
      ⟨1185, 1217, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_90 :
    b6q1_03bba_odBoxOk 8
      ⟨1217, 1249, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_91 :
    b6q1_03bba_odBoxOk 8
      ⟨1249, 1281, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_92 :
    b6q1_03bba_odBoxOk 8
      ⟨1281, 1313, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_93 :
    b6q1_03bba_odBoxOk 8
      ⟨1313, 1345, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_94 :
    b6q1_03bba_odBoxOk 8
      ⟨1345, 1377, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_95 :
    b6q1_03bba_odBoxOk 8
      ⟨1377, 1409, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_96 :
    b6q1_03bba_odBoxOk 8
      ⟨1409, 1441, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_97 :
    b6q1_03bba_odBoxOk 8
      ⟨1441, 1473, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_98 :
    b6q1_03bba_odBoxOk 8
      ⟨1473, 1505, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_99 :
    b6q1_03bba_odBoxOk 8
      ⟨1505, 1569, 64, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_100 :
    b6q1_03bba_odBoxOk 8
      ⟨1569, 1633, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_101 :
    b6q1_03bba_odBoxOk 8
      ⟨1633, 1697, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_102 :
    b6q1_03bba_odBoxOk 8
      ⟨1697, 1761, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_103 :
    b6q1_03bba_odBoxOk 8
      ⟨1761, 1825, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_104 :
    b6q1_03bba_odBoxOk 8
      ⟨1825, 1889, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_105 :
    b6q1_03bba_odBoxOk 8
      ⟨1889, 1953, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_106 :
    b6q1_03bba_odBoxOk 8
      ⟨1953, 2017, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_107 :
    b6q1_03bba_odBoxOk 8
      ⟨2017, 2081, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_108 :
    b6q1_03bba_odBoxOk 8
      ⟨2081, 2145, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_109 :
    b6q1_03bba_odBoxOk 8
      ⟨2145, 2209, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_110 :
    b6q1_03bba_odBoxOk 8
      ⟨2209, 2273, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_111 :
    b6q1_03bba_odBoxOk 8
      ⟨2273, 2337, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_112 :
    b6q1_03bba_odBoxOk 8
      ⟨2337, 2401, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_113 :
    b6q1_03bba_odBoxOk 8
      ⟨2401, 2529, 64, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_114 :
    b6q1_03bba_odBoxOk 8
      ⟨2529, 2657, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_115 :
    b6q1_03bba_odBoxOk 8
      ⟨2657, 2785, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_116 :
    b6q1_03bba_odBoxOk 8
      ⟨2785, 2913, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_117 :
    b6q1_03bba_odBoxOk 8
      ⟨2913, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 8
      48 1
      801 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 8
      48 1
      9 1 (b6q1_03bba_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_59 <|
  hr
private theorem b6q1_03bba_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 8
      48 1
      801 64 b6q1_03bba_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od8_117 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6q1_03bba_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 8
      48 1
      9 1 b6q1_03bba_od8_boxes = true :=
  b6q1_03bba_od8_ok_s0 <|
  b6q1_03bba_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
