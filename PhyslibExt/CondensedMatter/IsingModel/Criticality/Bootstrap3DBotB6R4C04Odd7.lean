/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C04Core

/-!
# Mixed Odd Chunk 7 for `[0.51735,0.5177]x[1.3988,1.399]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b6r4c_04` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4c_04_od7_0 :
    b6r4c_04_odBoxOk 7
      ⟨128, 129, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_1 :
    b6r4c_04_odBoxOk 7
      ⟨129, 130, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_2 :
    b6r4c_04_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_3 :
    b6r4c_04_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_4 :
    b6r4c_04_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_5 :
    b6r4c_04_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_6 :
    b6r4c_04_odBoxOk 7
      ⟨134, 135, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_7 :
    b6r4c_04_odBoxOk 7
      ⟨135, 136, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_8 :
    b6r4c_04_odBoxOk 7
      ⟨272, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_9 :
    b6r4c_04_odBoxOk 7
      ⟨273, 274, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_10 :
    b6r4c_04_odBoxOk 7
      ⟨274, 275, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_11 :
    b6r4c_04_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_12 :
    b6r4c_04_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_13 :
    b6r4c_04_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_14 :
    b6r4c_04_odBoxOk 7
      ⟨278, 279, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_15 :
    b6r4c_04_odBoxOk 7
      ⟨279, 280, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_16 :
    b6r4c_04_odBoxOk 7
      ⟨560, 561, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_17 :
    b6r4c_04_odBoxOk 7
      ⟨561, 562, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_18 :
    b6r4c_04_odBoxOk 7
      ⟨562, 563, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_19 :
    b6r4c_04_odBoxOk 7
      ⟨563, 564, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_20 :
    b6r4c_04_odBoxOk 7
      ⟨1128, 1129, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_21 :
    b6r4c_04_odBoxOk 7
      ⟨1129, 1130, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_22 :
    b6r4c_04_odBoxOk 7
      ⟨1130, 1131, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_23 :
    b6r4c_04_odBoxOk 7
      ⟨1131, 1132, 128, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_24 :
    b6r4c_04_odBoxOk 7
      ⟨2264, 2265, 256, 46, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_25 :
    b6r4c_04_odBoxOk 7
      ⟨2265, 2266, 256, 46, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_26 :
    b6r4c_04_odBoxOk 7
      ⟨2266, 2267, 256, 46, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_27 :
    b6r4c_04_odBoxOk 7
      ⟨2267, 2268, 256, 46, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_28 :
    b6r4c_04_odBoxOk 7
      ⟨1134, 1135, 128, 40, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_29 :
    b6r4c_04_odBoxOk 7
      ⟨1135, 1136, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_30 :
    b6r4c_04_odBoxOk 7
      ⟨1136, 1137, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_31 :
    b6r4c_04_odBoxOk 7
      ⟨1137, 1138, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_32 :
    b6r4c_04_odBoxOk 7
      ⟨569, 570, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_33 :
    b6r4c_04_odBoxOk 7
      ⟨570, 571, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_34 :
    b6r4c_04_odBoxOk 7
      ⟨571, 572, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_35 :
    b6r4c_04_odBoxOk 7
      ⟨572, 573, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_36 :
    b6r4c_04_odBoxOk 7
      ⟨573, 575, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_37 :
    b6r4c_04_odBoxOk 7
      ⟨575, 577, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_38 :
    b6r4c_04_odBoxOk 7
      ⟨577, 579, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_39 :
    b6r4c_04_odBoxOk 7
      ⟨579, 581, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_40 :
    b6r4c_04_odBoxOk 7
      ⟨581, 583, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_41 :
    b6r4c_04_odBoxOk 7
      ⟨583, 585, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_42 :
    b6r4c_04_odBoxOk 7
      ⟨585, 589, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_43 :
    b6r4c_04_odBoxOk 7
      ⟨589, 593, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_44 :
    b6r4c_04_odBoxOk 7
      ⟨593, 597, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_45 :
    b6r4c_04_odBoxOk 7
      ⟨597, 601, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_46 :
    b6r4c_04_odBoxOk 7
      ⟨601, 605, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_47 :
    b6r4c_04_odBoxOk 7
      ⟨605, 609, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_48 :
    b6r4c_04_odBoxOk 7
      ⟨609, 613, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_49 :
    b6r4c_04_odBoxOk 7
      ⟨613, 617, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_50 :
    b6r4c_04_odBoxOk 7
      ⟨617, 625, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_51 :
    b6r4c_04_odBoxOk 7
      ⟨625, 633, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_52 :
    b6r4c_04_odBoxOk 7
      ⟨633, 641, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_53 :
    b6r4c_04_odBoxOk 7
      ⟨641, 649, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_54 :
    b6r4c_04_odBoxOk 7
      ⟨649, 657, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_55 :
    b6r4c_04_odBoxOk 7
      ⟨657, 665, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_56 :
    b6r4c_04_odBoxOk 7
      ⟨665, 673, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_57 :
    b6r4c_04_odBoxOk 7
      ⟨673, 681, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_58 :
    b6r4c_04_odBoxOk 7
      ⟨681, 689, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_59 :
    b6r4c_04_odBoxOk 7
      ⟨689, 697, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_60 :
    b6r4c_04_odBoxOk 7
      ⟨697, 705, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_61 :
    b6r4c_04_odBoxOk 7
      ⟨705, 713, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_62 :
    b6r4c_04_odBoxOk 7
      ⟨713, 729, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_63 :
    b6r4c_04_odBoxOk 7
      ⟨729, 745, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_64 :
    b6r4c_04_odBoxOk 7
      ⟨745, 761, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_65 :
    b6r4c_04_odBoxOk 7
      ⟨761, 777, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_66 :
    b6r4c_04_odBoxOk 7
      ⟨777, 793, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_67 :
    b6r4c_04_odBoxOk 7
      ⟨793, 809, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_68 :
    b6r4c_04_odBoxOk 7
      ⟨809, 825, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_69 :
    b6r4c_04_odBoxOk 7
      ⟨825, 841, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_70 :
    b6r4c_04_odBoxOk 7
      ⟨841, 857, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_71 :
    b6r4c_04_odBoxOk 7
      ⟨857, 873, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_72 :
    b6r4c_04_odBoxOk 7
      ⟨873, 889, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_73 :
    b6r4c_04_odBoxOk 7
      ⟨889, 905, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_74 :
    b6r4c_04_odBoxOk 7
      ⟨905, 921, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_75 :
    b6r4c_04_odBoxOk 7
      ⟨921, 937, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_76 :
    b6r4c_04_odBoxOk 7
      ⟨937, 953, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_77 :
    b6r4c_04_odBoxOk 7
      ⟨953, 969, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_78 :
    b6r4c_04_odBoxOk 7
      ⟨969, 985, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_79 :
    b6r4c_04_odBoxOk 7
      ⟨985, 1001, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_80 :
    b6r4c_04_odBoxOk 7
      ⟨1001, 1017, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_81 :
    b6r4c_04_odBoxOk 7
      ⟨1017, 1033, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_82 :
    b6r4c_04_odBoxOk 7
      ⟨1033, 1049, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_83 :
    b6r4c_04_odBoxOk 7
      ⟨1049, 1081, 64, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_84 :
    b6r4c_04_odBoxOk 7
      ⟨1081, 1113, 64, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_85 :
    b6r4c_04_odBoxOk 7
      ⟨1113, 1145, 64, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_86 :
    b6r4c_04_odBoxOk 7
      ⟨1145, 1177, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_87 :
    b6r4c_04_odBoxOk 7
      ⟨1177, 1209, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_88 :
    b6r4c_04_odBoxOk 7
      ⟨1209, 1241, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_89 :
    b6r4c_04_odBoxOk 7
      ⟨1241, 1273, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_90 :
    b6r4c_04_odBoxOk 7
      ⟨1273, 1305, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_91 :
    b6r4c_04_odBoxOk 7
      ⟨1305, 1337, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_92 :
    b6r4c_04_odBoxOk 7
      ⟨1337, 1369, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_93 :
    b6r4c_04_odBoxOk 7
      ⟨1369, 1401, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_94 :
    b6r4c_04_odBoxOk 7
      ⟨1401, 1433, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_95 :
    b6r4c_04_odBoxOk 7
      ⟨1433, 1465, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_96 :
    b6r4c_04_odBoxOk 7
      ⟨1465, 1497, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_97 :
    b6r4c_04_odBoxOk 7
      ⟨1497, 1529, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_98 :
    b6r4c_04_odBoxOk 7
      ⟨1529, 1561, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_99 :
    b6r4c_04_odBoxOk 7
      ⟨1561, 1593, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_100 :
    b6r4c_04_odBoxOk 7
      ⟨1593, 1625, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_101 :
    b6r4c_04_odBoxOk 7
      ⟨1625, 1657, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_102 :
    b6r4c_04_odBoxOk 7
      ⟨1657, 1689, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_103 :
    b6r4c_04_odBoxOk 7
      ⟨1689, 1753, 64, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_104 :
    b6r4c_04_odBoxOk 7
      ⟨1753, 1817, 64, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_105 :
    b6r4c_04_odBoxOk 7
      ⟨1817, 1881, 64, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_106 :
    b6r4c_04_odBoxOk 7
      ⟨1881, 1945, 64, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_107 :
    b6r4c_04_odBoxOk 7
      ⟨1945, 2009, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_108 :
    b6r4c_04_odBoxOk 7
      ⟨2009, 2073, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_109 :
    b6r4c_04_odBoxOk 7
      ⟨2073, 2137, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_110 :
    b6r4c_04_odBoxOk 7
      ⟨2137, 2201, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_111 :
    b6r4c_04_odBoxOk 7
      ⟨2201, 2265, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_112 :
    b6r4c_04_odBoxOk 7
      ⟨2265, 2329, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_113 :
    b6r4c_04_odBoxOk 7
      ⟨2329, 2393, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_114 :
    b6r4c_04_odBoxOk 7
      ⟨2393, 2457, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_115 :
    b6r4c_04_odBoxOk 7
      ⟨2457, 2521, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_116 :
    b6r4c_04_odBoxOk 7
      ⟨2521, 2585, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_117 :
    b6r4c_04_odBoxOk 7
      ⟨2585, 2649, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_118 :
    b6r4c_04_odBoxOk 7
      ⟨2649, 2713, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_119 :
    b6r4c_04_odBoxOk 7
      ⟨2713, 2777, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_120 :
    b6r4c_04_odBoxOk 7
      ⟨2777, 2841, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_121 :
    b6r4c_04_odBoxOk 7
      ⟨2841, 2969, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_122 :
    b6r4c_04_odBoxOk 7
      ⟨2969, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_pPos b6r4c_04_pNeg b6r4c_04_pPosCol b6r4c_04_pNegCol
      10347 10354 27976 27980 20000 7
      48 1
      697 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_pPos b6r4c_04_pNeg b6r4c_04_pPosCol b6r4c_04_pNegCol
      10347 10354 27976 27980 20000 7
      48 1
      8 1 (b6r4c_04_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_59 <|
  hr
private theorem b6r4c_04_od7_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_pPos b6r4c_04_pNeg b6r4c_04_pPosCol b6r4c_04_pNegCol
      10347 10354 27976 27980 20000 7
      48 1
      2777 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_pPos b6r4c_04_pNeg b6r4c_04_pPosCol b6r4c_04_pNegCol
      10347 10354 27976 27980 20000 7
      48 1
      697 64 (b6r4c_04_od7_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_119 <|
  hr
private theorem b6r4c_04_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_pPos b6r4c_04_pNeg b6r4c_04_pPosCol b6r4c_04_pNegCol
      10347 10354 27976 27980 20000 7
      48 1
      2777 64 b6r4c_04_od7_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od7_122 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r4c_04_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_pPos b6r4c_04_pNeg b6r4c_04_pPosCol b6r4c_04_pNegCol
      10347 10354 27976 27980 20000 7
      48 1
      8 1 b6r4c_04_od7_boxes = true :=
  b6r4c_04_od7_ok_s0 <|
  b6r4c_04_od7_ok_s1 <|
  b6r4c_04_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
