/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba12abCore

/-!
# Mixed Odd Chunk 4 for `[0.51425,0.515]x[1.305,1.3075]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m7ba_12ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_12ab_od4_0 :
    m7ba_12ab_odBoxOk 4
      ⟨40, 41, 8, 43, 10, 4, true⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_1 :
    m7ba_12ab_odBoxOk 4
      ⟨41, 42, 8, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_2 :
    m7ba_12ab_odBoxOk 4
      ⟨42, 43, 8, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_3 :
    m7ba_12ab_odBoxOk 4
      ⟨43, 44, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_4 :
    m7ba_12ab_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_5 :
    m7ba_12ab_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_6 :
    m7ba_12ab_odBoxOk 4
      ⟨90, 91, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_7 :
    m7ba_12ab_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_8 :
    m7ba_12ab_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_9 :
    m7ba_12ab_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_10 :
    m7ba_12ab_odBoxOk 4
      ⟨187, 188, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_11 :
    m7ba_12ab_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_12 :
    m7ba_12ab_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_13 :
    m7ba_12ab_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_14 :
    m7ba_12ab_odBoxOk 4
      ⟨382, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_15 :
    m7ba_12ab_odBoxOk 4
      ⟨383, 384, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_16 :
    m7ba_12ab_odBoxOk 4
      ⟨384, 385, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_17 :
    m7ba_12ab_odBoxOk 4
      ⟨385, 386, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_18 :
    m7ba_12ab_odBoxOk 4
      ⟨772, 773, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_19 :
    m7ba_12ab_odBoxOk 4
      ⟨773, 774, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_20 :
    m7ba_12ab_odBoxOk 4
      ⟨774, 775, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_21 :
    m7ba_12ab_odBoxOk 4
      ⟨1550, 1551, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_22 :
    m7ba_12ab_odBoxOk 4
      ⟨1551, 1552, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_23 :
    m7ba_12ab_odBoxOk 4
      ⟨3104, 3105, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_24 :
    m7ba_12ab_odBoxOk 4
      ⟨3105, 3106, 512, 48, 17, 2, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_25 :
    m7ba_12ab_odBoxOk 4
      ⟨3106, 3107, 512, 48, 17, 2, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_26 :
    m7ba_12ab_odBoxOk 4
      ⟨3107, 3108, 512, 48, 17, 2, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_27 :
    m7ba_12ab_odBoxOk 4
      ⟨1554, 1555, 256, 48, 17, 2, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_28 :
    m7ba_12ab_odBoxOk 4
      ⟨1555, 1556, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_29 :
    m7ba_12ab_odBoxOk 4
      ⟨778, 779, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_30 :
    m7ba_12ab_odBoxOk 4
      ⟨779, 780, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_31 :
    m7ba_12ab_odBoxOk 4
      ⟨780, 781, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_32 :
    m7ba_12ab_odBoxOk 4
      ⟨781, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_33 :
    m7ba_12ab_odBoxOk 4
      ⟨783, 785, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_34 :
    m7ba_12ab_odBoxOk 4
      ⟨785, 787, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_35 :
    m7ba_12ab_odBoxOk 4
      ⟨787, 791, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_36 :
    m7ba_12ab_odBoxOk 4
      ⟨791, 795, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_37 :
    m7ba_12ab_odBoxOk 4
      ⟨795, 799, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_38 :
    m7ba_12ab_odBoxOk 4
      ⟨799, 803, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_39 :
    m7ba_12ab_odBoxOk 4
      ⟨803, 807, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_40 :
    m7ba_12ab_odBoxOk 4
      ⟨807, 815, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_41 :
    m7ba_12ab_odBoxOk 4
      ⟨815, 823, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_42 :
    m7ba_12ab_odBoxOk 4
      ⟨823, 831, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_43 :
    m7ba_12ab_odBoxOk 4
      ⟨831, 839, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_44 :
    m7ba_12ab_odBoxOk 4
      ⟨839, 847, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_45 :
    m7ba_12ab_odBoxOk 4
      ⟨847, 855, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_46 :
    m7ba_12ab_odBoxOk 4
      ⟨855, 863, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_47 :
    m7ba_12ab_odBoxOk 4
      ⟨863, 871, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_48 :
    m7ba_12ab_odBoxOk 4
      ⟨871, 887, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_49 :
    m7ba_12ab_odBoxOk 4
      ⟨887, 903, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_50 :
    m7ba_12ab_odBoxOk 4
      ⟨903, 919, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_51 :
    m7ba_12ab_odBoxOk 4
      ⟨919, 935, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_52 :
    m7ba_12ab_odBoxOk 4
      ⟨935, 951, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_53 :
    m7ba_12ab_odBoxOk 4
      ⟨951, 967, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_54 :
    m7ba_12ab_odBoxOk 4
      ⟨967, 983, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_55 :
    m7ba_12ab_odBoxOk 4
      ⟨983, 999, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_56 :
    m7ba_12ab_odBoxOk 4
      ⟨999, 1015, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_57 :
    m7ba_12ab_odBoxOk 4
      ⟨1015, 1031, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_58 :
    m7ba_12ab_odBoxOk 4
      ⟨1031, 1047, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_59 :
    m7ba_12ab_odBoxOk 4
      ⟨1047, 1063, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_60 :
    m7ba_12ab_odBoxOk 4
      ⟨1063, 1079, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_61 :
    m7ba_12ab_odBoxOk 4
      ⟨1079, 1095, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_62 :
    m7ba_12ab_odBoxOk 4
      ⟨1095, 1111, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_63 :
    m7ba_12ab_odBoxOk 4
      ⟨1111, 1127, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_64 :
    m7ba_12ab_odBoxOk 4
      ⟨1127, 1143, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_65 :
    m7ba_12ab_odBoxOk 4
      ⟨1143, 1159, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_66 :
    m7ba_12ab_odBoxOk 4
      ⟨1159, 1175, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_67 :
    m7ba_12ab_odBoxOk 4
      ⟨1175, 1191, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_68 :
    m7ba_12ab_odBoxOk 4
      ⟨1191, 1207, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_69 :
    m7ba_12ab_odBoxOk 4
      ⟨1207, 1223, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_70 :
    m7ba_12ab_odBoxOk 4
      ⟨1223, 1239, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_71 :
    m7ba_12ab_odBoxOk 4
      ⟨1239, 1255, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_72 :
    m7ba_12ab_odBoxOk 4
      ⟨1255, 1271, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_73 :
    m7ba_12ab_odBoxOk 4
      ⟨1271, 1287, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_74 :
    m7ba_12ab_odBoxOk 4
      ⟨1287, 1303, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_75 :
    m7ba_12ab_odBoxOk 4
      ⟨1303, 1319, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_76 :
    m7ba_12ab_odBoxOk 4
      ⟨1319, 1335, 128, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_77 :
    m7ba_12ab_odBoxOk 4
      ⟨1335, 1351, 128, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_78 :
    m7ba_12ab_odBoxOk 4
      ⟨1351, 1383, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_79 :
    m7ba_12ab_odBoxOk 4
      ⟨1383, 1415, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_80 :
    m7ba_12ab_odBoxOk 4
      ⟨1415, 1447, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_81 :
    m7ba_12ab_odBoxOk 4
      ⟨1447, 1479, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_82 :
    m7ba_12ab_odBoxOk 4
      ⟨1479, 1511, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_83 :
    m7ba_12ab_odBoxOk 4
      ⟨1511, 1543, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_84 :
    m7ba_12ab_odBoxOk 4
      ⟨1543, 1575, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_85 :
    m7ba_12ab_odBoxOk 4
      ⟨1575, 1607, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_86 :
    m7ba_12ab_odBoxOk 4
      ⟨1607, 1639, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_87 :
    m7ba_12ab_odBoxOk 4
      ⟨1639, 1671, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_88 :
    m7ba_12ab_odBoxOk 4
      ⟨1671, 1703, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_89 :
    m7ba_12ab_odBoxOk 4
      ⟨1703, 1735, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_90 :
    m7ba_12ab_odBoxOk 4
      ⟨1735, 1767, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_91 :
    m7ba_12ab_odBoxOk 4
      ⟨1767, 1799, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_92 :
    m7ba_12ab_odBoxOk 4
      ⟨1799, 1831, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_93 :
    m7ba_12ab_odBoxOk 4
      ⟨1831, 1863, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_94 :
    m7ba_12ab_odBoxOk 4
      ⟨1863, 1895, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_95 :
    m7ba_12ab_odBoxOk 4
      ⟨1895, 1959, 128, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_96 :
    m7ba_12ab_odBoxOk 4
      ⟨1959, 2023, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_97 :
    m7ba_12ab_odBoxOk 4
      ⟨2023, 2087, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_98 :
    m7ba_12ab_odBoxOk 4
      ⟨2087, 2151, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_99 :
    m7ba_12ab_odBoxOk 4
      ⟨2151, 2215, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_100 :
    m7ba_12ab_odBoxOk 4
      ⟨2215, 2279, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_101 :
    m7ba_12ab_odBoxOk 4
      ⟨2279, 2343, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_102 :
    m7ba_12ab_odBoxOk 4
      ⟨2343, 2407, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_103 :
    m7ba_12ab_odBoxOk 4
      ⟨2407, 2471, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_104 :
    m7ba_12ab_odBoxOk 4
      ⟨2471, 2535, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_105 :
    m7ba_12ab_odBoxOk 4
      ⟨2535, 2599, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_106 :
    m7ba_12ab_odBoxOk 4
      ⟨2599, 2663, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_107 :
    m7ba_12ab_odBoxOk 4
      ⟨2663, 2727, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_108 :
    m7ba_12ab_odBoxOk 4
      ⟨2727, 2855, 128, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_109 :
    m7ba_12ab_odBoxOk 4
      ⟨2855, 2983, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_110 :
    m7ba_12ab_odBoxOk 4
      ⟨2983, 3111, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_111 :
    m7ba_12ab_odBoxOk 4
      ⟨3111, 3239, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_112 :
    m7ba_12ab_odBoxOk 4
      ⟨3239, 3367, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_113 :
    m7ba_12ab_odBoxOk 4
      ⟨3367, 3495, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_114 :
    m7ba_12ab_odBoxOk 4
      ⟨3495, 3623, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_115 :
    m7ba_12ab_odBoxOk 4
      ⟨3623, 3751, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_116 :
    m7ba_12ab_odBoxOk 4
      ⟨3751, 3879, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_117 :
    m7ba_12ab_odBoxOk 4
      ⟨3879, 4007, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_118 :
    m7ba_12ab_odBoxOk 4
      ⟨4007, 4135, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_119 :
    m7ba_12ab_odBoxOk 4
      ⟨4135, 4263, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_120 :
    m7ba_12ab_odBoxOk 4
      ⟨4263, 4519, 128, 15, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_121 :
    m7ba_12ab_odBoxOk 4
      ⟨4519, 4775, 128, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_122 :
    m7ba_12ab_odBoxOk 4
      ⟨4775, 5031, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_123 :
    m7ba_12ab_odBoxOk 4
      ⟨5031, 5287, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_124 :
    m7ba_12ab_odBoxOk 4
      ⟨5287, 5543, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_125 :
    m7ba_12ab_odBoxOk 4
      ⟨5543, 5799, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_126 :
    m7ba_12ab_odBoxOk 4
      ⟨5799, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_12ab_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_12ab_pPos m7ba_12ab_pNeg m7ba_12ab_pPosCol m7ba_12ab_pNegCol
      2057 2060 5220 5230 4000 4
      48 1
      1063 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_12ab_pPos m7ba_12ab_pNeg m7ba_12ab_pPosCol m7ba_12ab_pNegCol
      2057 2060 5220 5230 4000 4
      48 1
      5 1 (m7ba_12ab_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_59 <|
  hr
private theorem m7ba_12ab_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_12ab_pPos m7ba_12ab_pNeg m7ba_12ab_pPosCol m7ba_12ab_pNegCol
      2057 2060 5220 5230 4000 4
      48 1
      4263 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_12ab_pPos m7ba_12ab_pNeg m7ba_12ab_pPosCol m7ba_12ab_pNegCol
      2057 2060 5220 5230 4000 4
      48 1
      1063 128 (m7ba_12ab_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_119 <|
  hr
private theorem m7ba_12ab_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_12ab_pPos m7ba_12ab_pNeg m7ba_12ab_pPosCol m7ba_12ab_pNegCol
      2057 2060 5220 5230 4000 4
      48 1
      4263 128 m7ba_12ab_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_12ab_od4_126 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7ba_12ab_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_12ab_pPos m7ba_12ab_pNeg m7ba_12ab_pPosCol m7ba_12ab_pNegCol
      2057 2060 5220 5230 4000 4
      48 1
      5 1 m7ba_12ab_od4_boxes = true :=
  m7ba_12ab_od4_ok_s0 <|
  m7ba_12ab_od4_ok_s1 <|
  m7ba_12ab_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
