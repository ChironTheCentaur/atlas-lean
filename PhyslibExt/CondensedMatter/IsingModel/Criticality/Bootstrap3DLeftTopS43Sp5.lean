/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS43Core

/-!
# Single Spin Chunk 5 for `[0.51125, 0.51185] x [1.33, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `ltS43` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS43_sp12_0 :
    ltS43_boxOk 12 ⟨1664, 1665, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_1 :
    ltS43_boxOk 12 ⟨1665, 1666, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_2 :
    ltS43_boxOk 12 ⟨1666, 1667, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_3 :
    ltS43_boxOk 12 ⟨1667, 1668, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_4 :
    ltS43_boxOk 12 ⟨1668, 1669, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_5 :
    ltS43_boxOk 12 ⟨1669, 1670, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_6 :
    ltS43_boxOk 12 ⟨1670, 1671, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_7 :
    ltS43_boxOk 12 ⟨1671, 1672, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_8 :
    ltS43_boxOk 12 ⟨1672, 1673, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_9 :
    ltS43_boxOk 12 ⟨1673, 1674, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_10 :
    ltS43_boxOk 12 ⟨1674, 1675, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_11 :
    ltS43_boxOk 12 ⟨1675, 1676, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_12 :
    ltS43_boxOk 12 ⟨1676, 1677, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_13 :
    ltS43_boxOk 12 ⟨1677, 1678, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_14 :
    ltS43_boxOk 12 ⟨1678, 1679, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_15 :
    ltS43_boxOk 12 ⟨1679, 1680, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_16 :
    ltS43_boxOk 12 ⟨1680, 1681, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_17 :
    ltS43_boxOk 12 ⟨1681, 1682, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_18 :
    ltS43_boxOk 12 ⟨1682, 1683, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_19 :
    ltS43_boxOk 12 ⟨1683, 1684, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_20 :
    ltS43_boxOk 12 ⟨1684, 1685, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_21 :
    ltS43_boxOk 12 ⟨1685, 1686, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_22 :
    ltS43_boxOk 12 ⟨1686, 1687, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_23 :
    ltS43_boxOk 12 ⟨1687, 1688, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_24 :
    ltS43_boxOk 12 ⟨1688, 1689, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_25 :
    ltS43_boxOk 12 ⟨1689, 1690, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_26 :
    ltS43_boxOk 12 ⟨1690, 1691, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_27 :
    ltS43_boxOk 12 ⟨1691, 1692, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_28 :
    ltS43_boxOk 12 ⟨1692, 1693, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_29 :
    ltS43_boxOk 12 ⟨1693, 1694, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_30 :
    ltS43_boxOk 12 ⟨847, 848, 64, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_31 :
    ltS43_boxOk 12 ⟨848, 849, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_32 :
    ltS43_boxOk 12 ⟨849, 850, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_33 :
    ltS43_boxOk 12 ⟨850, 851, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_34 :
    ltS43_boxOk 12 ⟨851, 852, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_35 :
    ltS43_boxOk 12 ⟨852, 853, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_36 :
    ltS43_boxOk 12 ⟨853, 854, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_37 :
    ltS43_boxOk 12 ⟨854, 855, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_38 :
    ltS43_boxOk 12 ⟨855, 856, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_39 :
    ltS43_boxOk 12 ⟨856, 857, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_40 :
    ltS43_boxOk 12 ⟨857, 858, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_41 :
    ltS43_boxOk 12 ⟨858, 859, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_42 :
    ltS43_boxOk 12 ⟨859, 860, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_43 :
    ltS43_boxOk 12 ⟨860, 861, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_44 :
    ltS43_boxOk 12 ⟨861, 862, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_45 :
    ltS43_boxOk 12 ⟨862, 863, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_46 :
    ltS43_boxOk 12 ⟨863, 864, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_47 :
    ltS43_boxOk 12 ⟨864, 865, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_48 :
    ltS43_boxOk 12 ⟨865, 867, 64, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_49 :
    ltS43_boxOk 12 ⟨867, 869, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_50 :
    ltS43_boxOk 12 ⟨869, 871, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_51 :
    ltS43_boxOk 12 ⟨871, 873, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_52 :
    ltS43_boxOk 12 ⟨873, 875, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_53 :
    ltS43_boxOk 12 ⟨875, 877, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_54 :
    ltS43_boxOk 12 ⟨877, 879, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_55 :
    ltS43_boxOk 12 ⟨879, 881, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_56 :
    ltS43_boxOk 12 ⟨881, 883, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_57 :
    ltS43_boxOk 12 ⟨883, 885, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_58 :
    ltS43_boxOk 12 ⟨885, 887, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_59 :
    ltS43_boxOk 12 ⟨887, 889, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_60 :
    ltS43_boxOk 12 ⟨889, 891, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_61 :
    ltS43_boxOk 12 ⟨891, 893, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_62 :
    ltS43_boxOk 12 ⟨893, 895, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_63 :
    ltS43_boxOk 12 ⟨895, 897, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_64 :
    ltS43_boxOk 12 ⟨897, 901, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_65 :
    ltS43_boxOk 12 ⟨901, 905, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_66 :
    ltS43_boxOk 12 ⟨905, 909, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_67 :
    ltS43_boxOk 12 ⟨909, 913, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_68 :
    ltS43_boxOk 12 ⟨913, 917, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_69 :
    ltS43_boxOk 12 ⟨917, 921, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_70 :
    ltS43_boxOk 12 ⟨921, 925, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_71 :
    ltS43_boxOk 12 ⟨925, 929, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_72 :
    ltS43_boxOk 12 ⟨929, 933, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_73 :
    ltS43_boxOk 12 ⟨933, 937, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_74 :
    ltS43_boxOk 12 ⟨937, 941, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_75 :
    ltS43_boxOk 12 ⟨941, 945, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_76 :
    ltS43_boxOk 12 ⟨945, 949, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_77 :
    ltS43_boxOk 12 ⟨949, 953, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_78 :
    ltS43_boxOk 12 ⟨953, 957, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_79 :
    ltS43_boxOk 12 ⟨957, 965, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_80 :
    ltS43_boxOk 12 ⟨965, 973, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_81 :
    ltS43_boxOk 12 ⟨973, 981, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_82 :
    ltS43_boxOk 12 ⟨981, 989, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_83 :
    ltS43_boxOk 12 ⟨989, 997, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_84 :
    ltS43_boxOk 12 ⟨997, 1005, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_85 :
    ltS43_boxOk 12 ⟨1005, 1013, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_86 :
    ltS43_boxOk 12 ⟨1013, 1021, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_87 :
    ltS43_boxOk 12 ⟨1021, 1029, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_88 :
    ltS43_boxOk 12 ⟨1029, 1037, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_89 :
    ltS43_boxOk 12 ⟨1037, 1045, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_90 :
    ltS43_boxOk 12 ⟨1045, 1053, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_91 :
    ltS43_boxOk 12 ⟨1053, 1061, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_92 :
    ltS43_boxOk 12 ⟨1061, 1069, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_93 :
    ltS43_boxOk 12 ⟨1069, 1077, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_94 :
    ltS43_boxOk 12 ⟨1077, 1093, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_95 :
    ltS43_boxOk 12 ⟨1093, 1109, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_96 :
    ltS43_boxOk 12 ⟨1109, 1125, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_97 :
    ltS43_boxOk 12 ⟨1125, 1141, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_98 :
    ltS43_boxOk 12 ⟨1141, 1157, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_99 :
    ltS43_boxOk 12 ⟨1157, 1173, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_100 :
    ltS43_boxOk 12 ⟨1173, 1189, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_101 :
    ltS43_boxOk 12 ⟨1189, 1205, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_102 :
    ltS43_boxOk 12 ⟨1205, 1221, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_103 :
    ltS43_boxOk 12 ⟨1221, 1237, 64, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_104 :
    ltS43_boxOk 12 ⟨1237, 1253, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_105 :
    ltS43_boxOk 12 ⟨1253, 1269, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_106 :
    ltS43_boxOk 12 ⟨1269, 1285, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_107 :
    ltS43_boxOk 12 ⟨1285, 1317, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_108 :
    ltS43_boxOk 12 ⟨1317, 1349, 64, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_109 :
    ltS43_boxOk 12 ⟨1349, 1381, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_110 :
    ltS43_boxOk 12 ⟨1381, 1413, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_111 :
    ltS43_boxOk 12 ⟨1413, 1445, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_112 :
    ltS43_boxOk 12 ⟨1445, 1477, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_113 :
    ltS43_boxOk 12 ⟨1477, 1509, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_114 :
    ltS43_boxOk 12 ⟨1509, 1541, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_115 :
    ltS43_boxOk 12 ⟨1541, 1573, 64, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_116 :
    ltS43_boxOk 12 ⟨1573, 1605, 64, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_117 :
    ltS43_boxOk 12 ⟨1605, 1637, 64, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_118 :
    ltS43_boxOk 12 ⟨1637, 1669, 64, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_119 :
    ltS43_boxOk 12 ⟨1669, 1733, 64, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_120 :
    ltS43_boxOk 12 ⟨1733, 1797, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_121 :
    ltS43_boxOk 12 ⟨1797, 1861, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_122 :
    ltS43_boxOk 12 ⟨1861, 1925, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_123 :
    ltS43_boxOk 12 ⟨1925, 1989, 64, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_124 :
    ltS43_boxOk 12 ⟨1989, 2053, 64, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_125 :
    ltS43_boxOk 12 ⟨2053, 2117, 64, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_126 :
    ltS43_boxOk 12 ⟨2117, 2181, 64, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_127 :
    ltS43_boxOk 12 ⟨2181, 2245, 64, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_128 :
    ltS43_boxOk 12 ⟨2245, 2309, 64, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_129 :
    ltS43_boxOk 12 ⟨2309, 2373, 64, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_130 :
    ltS43_boxOk 12 ⟨2373, 2501, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_131 :
    ltS43_boxOk 12 ⟨2501, 2629, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_132 :
    ltS43_boxOk 12 ⟨2629, 2757, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_133 :
    ltS43_boxOk 12 ⟨2757, 2885, 64, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_134 :
    ltS43_boxOk 12 ⟨2885, 3013, 64, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_135 :
    ltS43_boxOk 12 ⟨3013, 3141, 64, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_136 :
    ltS43_boxOk 12 ⟨3141, 3269, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_137 :
    ltS43_boxOk 12 ⟨3269, 3397, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_138 :
    ltS43_boxOk 12 ⟨3397, 3525, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_139 :
    ltS43_boxOk 12 ⟨3525, 3653, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_140 :
    ltS43_boxOk 12 ⟨3653, 3840, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp12_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      12 60 1
      889 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      12 60 1
      13 1 (ltS43_sp12_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_59 <|
  hr
private theorem ltS43_sp12_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      12 60 1
      1733 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      12 60 1
      889 64 (ltS43_sp12_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_119 <|
  hr
private theorem ltS43_sp12_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      12 60 1
      1733 64 ltS43_sp12_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp12_140 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS43_sp12_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      12 60 1
      13 1 ltS43_sp12_boxes = true :=
  ltS43_sp12_ok_s0 <|
  ltS43_sp12_ok_s1 <|
  ltS43_sp12_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
