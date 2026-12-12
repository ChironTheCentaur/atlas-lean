/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B31baaCore

/-!
# Mixed Odd Chunk 8 for `[0.516,0.5165]x[1.3575,1.35875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m8b_31baa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_31baa_od8_0 :
    m8b_31baa_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_1 :
    m8b_31baa_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_2 :
    m8b_31baa_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_3 :
    m8b_31baa_odBoxOk 8
      ⟨150, 151, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_4 :
    m8b_31baa_odBoxOk 8
      ⟨151, 152, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_5 :
    m8b_31baa_odBoxOk 8
      ⟨152, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_6 :
    m8b_31baa_odBoxOk 8
      ⟨153, 154, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_7 :
    m8b_31baa_odBoxOk 8
      ⟨154, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_8 :
    m8b_31baa_odBoxOk 8
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_9 :
    m8b_31baa_odBoxOk 8
      ⟨156, 157, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_10 :
    m8b_31baa_odBoxOk 8
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_11 :
    m8b_31baa_odBoxOk 8
      ⟨158, 159, 16, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_12 :
    m8b_31baa_odBoxOk 8
      ⟨318, 319, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_13 :
    m8b_31baa_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_14 :
    m8b_31baa_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_15 :
    m8b_31baa_odBoxOk 8
      ⟨321, 322, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_16 :
    m8b_31baa_odBoxOk 8
      ⟨322, 323, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_17 :
    m8b_31baa_odBoxOk 8
      ⟨646, 647, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_18 :
    m8b_31baa_odBoxOk 8
      ⟨647, 648, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_19 :
    m8b_31baa_odBoxOk 8
      ⟨648, 649, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_20 :
    m8b_31baa_odBoxOk 8
      ⟨649, 650, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_21 :
    m8b_31baa_odBoxOk 8
      ⟨650, 651, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_22 :
    m8b_31baa_odBoxOk 8
      ⟨651, 652, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_23 :
    m8b_31baa_odBoxOk 8
      ⟨652, 653, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_24 :
    m8b_31baa_odBoxOk 8
      ⟨653, 654, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_25 :
    m8b_31baa_odBoxOk 8
      ⟨654, 655, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_26 :
    m8b_31baa_odBoxOk 8
      ⟨655, 656, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_27 :
    m8b_31baa_odBoxOk 8
      ⟨656, 657, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_28 :
    m8b_31baa_odBoxOk 8
      ⟨657, 658, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_29 :
    m8b_31baa_odBoxOk 8
      ⟨658, 659, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_30 :
    m8b_31baa_odBoxOk 8
      ⟨659, 661, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_31 :
    m8b_31baa_odBoxOk 8
      ⟨661, 663, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_32 :
    m8b_31baa_odBoxOk 8
      ⟨663, 665, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_33 :
    m8b_31baa_odBoxOk 8
      ⟨665, 667, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_34 :
    m8b_31baa_odBoxOk 8
      ⟨667, 669, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_35 :
    m8b_31baa_odBoxOk 8
      ⟨669, 671, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_36 :
    m8b_31baa_odBoxOk 8
      ⟨671, 673, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_37 :
    m8b_31baa_odBoxOk 8
      ⟨673, 677, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_38 :
    m8b_31baa_odBoxOk 8
      ⟨677, 681, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_39 :
    m8b_31baa_odBoxOk 8
      ⟨681, 685, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_40 :
    m8b_31baa_odBoxOk 8
      ⟨685, 689, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_41 :
    m8b_31baa_odBoxOk 8
      ⟨689, 693, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_42 :
    m8b_31baa_odBoxOk 8
      ⟨693, 697, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_43 :
    m8b_31baa_odBoxOk 8
      ⟨697, 701, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_44 :
    m8b_31baa_odBoxOk 8
      ⟨701, 705, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_45 :
    m8b_31baa_odBoxOk 8
      ⟨705, 709, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_46 :
    m8b_31baa_odBoxOk 8
      ⟨709, 713, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_47 :
    m8b_31baa_odBoxOk 8
      ⟨713, 721, 64, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_48 :
    m8b_31baa_odBoxOk 8
      ⟨721, 729, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_49 :
    m8b_31baa_odBoxOk 8
      ⟨729, 737, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_50 :
    m8b_31baa_odBoxOk 8
      ⟨737, 745, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_51 :
    m8b_31baa_odBoxOk 8
      ⟨745, 753, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_52 :
    m8b_31baa_odBoxOk 8
      ⟨753, 761, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_53 :
    m8b_31baa_odBoxOk 8
      ⟨761, 769, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_54 :
    m8b_31baa_odBoxOk 8
      ⟨769, 777, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_55 :
    m8b_31baa_odBoxOk 8
      ⟨777, 785, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_56 :
    m8b_31baa_odBoxOk 8
      ⟨785, 793, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_57 :
    m8b_31baa_odBoxOk 8
      ⟨793, 801, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_58 :
    m8b_31baa_odBoxOk 8
      ⟨801, 809, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_59 :
    m8b_31baa_odBoxOk 8
      ⟨809, 817, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_60 :
    m8b_31baa_odBoxOk 8
      ⟨817, 825, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_61 :
    m8b_31baa_odBoxOk 8
      ⟨825, 833, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_62 :
    m8b_31baa_odBoxOk 8
      ⟨833, 841, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_63 :
    m8b_31baa_odBoxOk 8
      ⟨841, 849, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_64 :
    m8b_31baa_odBoxOk 8
      ⟨849, 857, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_65 :
    m8b_31baa_odBoxOk 8
      ⟨857, 865, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_66 :
    m8b_31baa_odBoxOk 8
      ⟨865, 873, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_67 :
    m8b_31baa_odBoxOk 8
      ⟨873, 881, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_68 :
    m8b_31baa_odBoxOk 8
      ⟨881, 897, 64, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_69 :
    m8b_31baa_odBoxOk 8
      ⟨897, 913, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_70 :
    m8b_31baa_odBoxOk 8
      ⟨913, 929, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_71 :
    m8b_31baa_odBoxOk 8
      ⟨929, 945, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_72 :
    m8b_31baa_odBoxOk 8
      ⟨945, 961, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_73 :
    m8b_31baa_odBoxOk 8
      ⟨961, 977, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_74 :
    m8b_31baa_odBoxOk 8
      ⟨977, 993, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_75 :
    m8b_31baa_odBoxOk 8
      ⟨993, 1009, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_76 :
    m8b_31baa_odBoxOk 8
      ⟨1009, 1025, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_77 :
    m8b_31baa_odBoxOk 8
      ⟨1025, 1041, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_78 :
    m8b_31baa_odBoxOk 8
      ⟨1041, 1057, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_79 :
    m8b_31baa_odBoxOk 8
      ⟨1057, 1073, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_80 :
    m8b_31baa_odBoxOk 8
      ⟨1073, 1089, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_81 :
    m8b_31baa_odBoxOk 8
      ⟨1089, 1105, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_82 :
    m8b_31baa_odBoxOk 8
      ⟨1105, 1121, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_83 :
    m8b_31baa_odBoxOk 8
      ⟨1121, 1137, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_84 :
    m8b_31baa_odBoxOk 8
      ⟨1137, 1153, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_85 :
    m8b_31baa_odBoxOk 8
      ⟨1153, 1169, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_86 :
    m8b_31baa_odBoxOk 8
      ⟨1169, 1185, 64, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_87 :
    m8b_31baa_odBoxOk 8
      ⟨1185, 1201, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_88 :
    m8b_31baa_odBoxOk 8
      ⟨1201, 1217, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_89 :
    m8b_31baa_odBoxOk 8
      ⟨1217, 1249, 64, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_90 :
    m8b_31baa_odBoxOk 8
      ⟨1249, 1281, 64, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_91 :
    m8b_31baa_odBoxOk 8
      ⟨1281, 1313, 64, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_92 :
    m8b_31baa_odBoxOk 8
      ⟨1313, 1345, 64, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_93 :
    m8b_31baa_odBoxOk 8
      ⟨1345, 1377, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_94 :
    m8b_31baa_odBoxOk 8
      ⟨1377, 1409, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_95 :
    m8b_31baa_odBoxOk 8
      ⟨1409, 1441, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_96 :
    m8b_31baa_odBoxOk 8
      ⟨1441, 1473, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_97 :
    m8b_31baa_odBoxOk 8
      ⟨1473, 1505, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_98 :
    m8b_31baa_odBoxOk 8
      ⟨1505, 1537, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_99 :
    m8b_31baa_odBoxOk 8
      ⟨1537, 1569, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_100 :
    m8b_31baa_odBoxOk 8
      ⟨1569, 1601, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_101 :
    m8b_31baa_odBoxOk 8
      ⟨1601, 1633, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_102 :
    m8b_31baa_odBoxOk 8
      ⟨1633, 1665, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_103 :
    m8b_31baa_odBoxOk 8
      ⟨1665, 1697, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_104 :
    m8b_31baa_odBoxOk 8
      ⟨1697, 1761, 64, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_105 :
    m8b_31baa_odBoxOk 8
      ⟨1761, 1825, 64, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_106 :
    m8b_31baa_odBoxOk 8
      ⟨1825, 1889, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_107 :
    m8b_31baa_odBoxOk 8
      ⟨1889, 1953, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_108 :
    m8b_31baa_odBoxOk 8
      ⟨1953, 2017, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_109 :
    m8b_31baa_odBoxOk 8
      ⟨2017, 2081, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_110 :
    m8b_31baa_odBoxOk 8
      ⟨2081, 2145, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_111 :
    m8b_31baa_odBoxOk 8
      ⟨2145, 2209, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_112 :
    m8b_31baa_odBoxOk 8
      ⟨2209, 2273, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_113 :
    m8b_31baa_odBoxOk 8
      ⟨2273, 2337, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_114 :
    m8b_31baa_odBoxOk 8
      ⟨2337, 2401, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_115 :
    m8b_31baa_odBoxOk 8
      ⟨2401, 2465, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_116 :
    m8b_31baa_odBoxOk 8
      ⟨2465, 2529, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_117 :
    m8b_31baa_odBoxOk 8
      ⟨2529, 2593, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_118 :
    m8b_31baa_odBoxOk 8
      ⟨2593, 2721, 64, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_119 :
    m8b_31baa_odBoxOk 8
      ⟨2721, 2849, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_120 :
    m8b_31baa_odBoxOk 8
      ⟨5698, 5921, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_121 :
    m8b_31baa_odBoxOk 8
      ⟨5921, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31baa_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31baa_pPos m8b_31baa_pNeg m8b_31baa_pPosCol m8b_31baa_pNegCol
      2064 2066 5430 5435 4000 8
      48 1
      817 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31baa_pPos m8b_31baa_pNeg m8b_31baa_pPosCol m8b_31baa_pNegCol
      2064 2066 5430 5435 4000 8
      48 1
      9 1 (m8b_31baa_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_59 <|
  hr
private theorem m8b_31baa_od8_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31baa_pPos m8b_31baa_pNeg m8b_31baa_pPosCol m8b_31baa_pNegCol
      2064 2066 5430 5435 4000 8
      48 1
      2849 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31baa_pPos m8b_31baa_pNeg m8b_31baa_pPosCol m8b_31baa_pNegCol
      2064 2066 5430 5435 4000 8
      48 1
      817 64 (m8b_31baa_od8_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_119 <|
  hr
private theorem m8b_31baa_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31baa_pPos m8b_31baa_pNeg m8b_31baa_pPosCol m8b_31baa_pNegCol
      2064 2066 5430 5435 4000 8
      48 1
      2849 64 m8b_31baa_od8_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31baa_od8_121 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_31baa_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31baa_pPos m8b_31baa_pNeg m8b_31baa_pPosCol m8b_31baa_pNegCol
      2064 2066 5430 5435 4000 8
      48 1
      9 1 m8b_31baa_od8_boxes = true :=
  m8b_31baa_od8_ok_s0 <|
  m8b_31baa_od8_ok_s1 <|
  m8b_31baa_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
