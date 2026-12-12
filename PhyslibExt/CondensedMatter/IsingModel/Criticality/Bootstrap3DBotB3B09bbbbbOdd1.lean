/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbbbbCore

/-!
# Mixed Odd Chunk 1 for `[0.51805,0.5184]x[1.31925,1.32]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `b3b_09bbbbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_09bbbbb_od1_0 :
    b3b_09bbbbb_odBoxOk 1
      ⟨512, 513, 256, 52, 19, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_1 :
    b3b_09bbbbb_odBoxOk 1
      ⟨513, 515, 256, 46, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_2 :
    b3b_09bbbbb_odBoxOk 1
      ⟨515, 519, 256, 46, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_3 :
    b3b_09bbbbb_odBoxOk 1
      ⟨519, 527, 256, 46, 17, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_4 :
    b3b_09bbbbb_odBoxOk 1
      ⟨527, 535, 256, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_5 :
    b3b_09bbbbb_odBoxOk 1
      ⟨535, 543, 256, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_6 :
    b3b_09bbbbb_odBoxOk 1
      ⟨543, 551, 256, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_7 :
    b3b_09bbbbb_odBoxOk 1
      ⟨551, 567, 256, 46, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_8 :
    b3b_09bbbbb_odBoxOk 1
      ⟨567, 583, 256, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_9 :
    b3b_09bbbbb_odBoxOk 1
      ⟨583, 599, 256, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_10 :
    b3b_09bbbbb_odBoxOk 1
      ⟨599, 615, 256, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_11 :
    b3b_09bbbbb_odBoxOk 1
      ⟨615, 631, 256, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_12 :
    b3b_09bbbbb_odBoxOk 1
      ⟨631, 647, 256, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_13 :
    b3b_09bbbbb_odBoxOk 1
      ⟨647, 663, 256, 46, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_14 :
    b3b_09bbbbb_odBoxOk 1
      ⟨663, 679, 256, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_15 :
    b3b_09bbbbb_odBoxOk 1
      ⟨679, 695, 256, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_16 :
    b3b_09bbbbb_odBoxOk 1
      ⟨695, 711, 256, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_17 :
    b3b_09bbbbb_odBoxOk 1
      ⟨711, 727, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_18 :
    b3b_09bbbbb_odBoxOk 1
      ⟨727, 743, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_19 :
    b3b_09bbbbb_odBoxOk 1
      ⟨743, 759, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_20 :
    b3b_09bbbbb_odBoxOk 1
      ⟨759, 775, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_21 :
    b3b_09bbbbb_odBoxOk 1
      ⟨775, 791, 256, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_22 :
    b3b_09bbbbb_odBoxOk 1
      ⟨791, 807, 256, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_23 :
    b3b_09bbbbb_odBoxOk 1
      ⟨807, 839, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_24 :
    b3b_09bbbbb_odBoxOk 1
      ⟨839, 871, 256, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_25 :
    b3b_09bbbbb_odBoxOk 1
      ⟨871, 903, 256, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_26 :
    b3b_09bbbbb_odBoxOk 1
      ⟨903, 935, 256, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_27 :
    b3b_09bbbbb_odBoxOk 1
      ⟨935, 967, 256, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_28 :
    b3b_09bbbbb_odBoxOk 1
      ⟨967, 999, 256, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_29 :
    b3b_09bbbbb_odBoxOk 1
      ⟨999, 1031, 256, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_30 :
    b3b_09bbbbb_odBoxOk 1
      ⟨1031, 1063, 256, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_31 :
    b3b_09bbbbb_odBoxOk 1
      ⟨1063, 1095, 256, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_32 :
    b3b_09bbbbb_odBoxOk 1
      ⟨1095, 1127, 256, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_33 :
    b3b_09bbbbb_odBoxOk 1
      ⟨1127, 1159, 256, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_34 :
    b3b_09bbbbb_odBoxOk 1
      ⟨1159, 1191, 256, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_35 :
    b3b_09bbbbb_odBoxOk 1
      ⟨1191, 1223, 256, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_36 :
    b3b_09bbbbb_odBoxOk 1
      ⟨1223, 1255, 256, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_37 :
    b3b_09bbbbb_odBoxOk 1
      ⟨1255, 1287, 256, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_38 :
    b3b_09bbbbb_odBoxOk 1
      ⟨1287, 1319, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_39 :
    b3b_09bbbbb_odBoxOk 1
      ⟨1319, 1351, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_40 :
    b3b_09bbbbb_odBoxOk 1
      ⟨1351, 1383, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_41 :
    b3b_09bbbbb_odBoxOk 1
      ⟨1383, 1415, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_42 :
    b3b_09bbbbb_odBoxOk 1
      ⟨1415, 1447, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_43 :
    b3b_09bbbbb_odBoxOk 1
      ⟨1447, 1479, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_44 :
    b3b_09bbbbb_odBoxOk 1
      ⟨1479, 1511, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_45 :
    b3b_09bbbbb_odBoxOk 1
      ⟨1511, 1543, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_46 :
    b3b_09bbbbb_odBoxOk 1
      ⟨1543, 1575, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_47 :
    b3b_09bbbbb_odBoxOk 1
      ⟨1575, 1607, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_48 :
    b3b_09bbbbb_odBoxOk 1
      ⟨1607, 1639, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_49 :
    b3b_09bbbbb_odBoxOk 1
      ⟨1639, 1671, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_50 :
    b3b_09bbbbb_odBoxOk 1
      ⟨1671, 1703, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_51 :
    b3b_09bbbbb_odBoxOk 1
      ⟨1703, 1735, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_52 :
    b3b_09bbbbb_odBoxOk 1
      ⟨1735, 1767, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_53 :
    b3b_09bbbbb_odBoxOk 1
      ⟨1767, 1799, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_54 :
    b3b_09bbbbb_odBoxOk 1
      ⟨1799, 1831, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_55 :
    b3b_09bbbbb_odBoxOk 1
      ⟨1831, 1863, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_56 :
    b3b_09bbbbb_odBoxOk 1
      ⟨1863, 1895, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_57 :
    b3b_09bbbbb_odBoxOk 1
      ⟨1895, 1927, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_58 :
    b3b_09bbbbb_odBoxOk 1
      ⟨1927, 1959, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_59 :
    b3b_09bbbbb_odBoxOk 1
      ⟨1959, 1991, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_60 :
    b3b_09bbbbb_odBoxOk 1
      ⟨1991, 2023, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_61 :
    b3b_09bbbbb_odBoxOk 1
      ⟨2023, 2055, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_62 :
    b3b_09bbbbb_odBoxOk 1
      ⟨2055, 2087, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_63 :
    b3b_09bbbbb_odBoxOk 1
      ⟨2087, 2119, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_64 :
    b3b_09bbbbb_odBoxOk 1
      ⟨2119, 2151, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_65 :
    b3b_09bbbbb_odBoxOk 1
      ⟨2151, 2183, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_66 :
    b3b_09bbbbb_odBoxOk 1
      ⟨2183, 2215, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_67 :
    b3b_09bbbbb_odBoxOk 1
      ⟨2215, 2247, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_68 :
    b3b_09bbbbb_odBoxOk 1
      ⟨2247, 2279, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_69 :
    b3b_09bbbbb_odBoxOk 1
      ⟨2279, 2311, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_70 :
    b3b_09bbbbb_odBoxOk 1
      ⟨2311, 2343, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_71 :
    b3b_09bbbbb_odBoxOk 1
      ⟨2343, 2375, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_72 :
    b3b_09bbbbb_odBoxOk 1
      ⟨2375, 2407, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_73 :
    b3b_09bbbbb_odBoxOk 1
      ⟨2407, 2439, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_74 :
    b3b_09bbbbb_odBoxOk 1
      ⟨2439, 2503, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_75 :
    b3b_09bbbbb_odBoxOk 1
      ⟨2503, 2567, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_76 :
    b3b_09bbbbb_odBoxOk 1
      ⟨2567, 2631, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_77 :
    b3b_09bbbbb_odBoxOk 1
      ⟨2631, 2695, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_78 :
    b3b_09bbbbb_odBoxOk 1
      ⟨2695, 2759, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_79 :
    b3b_09bbbbb_odBoxOk 1
      ⟨2759, 2823, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_80 :
    b3b_09bbbbb_odBoxOk 1
      ⟨2823, 2887, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_81 :
    b3b_09bbbbb_odBoxOk 1
      ⟨2887, 2951, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_82 :
    b3b_09bbbbb_odBoxOk 1
      ⟨2951, 3015, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_83 :
    b3b_09bbbbb_odBoxOk 1
      ⟨3015, 3079, 256, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_84 :
    b3b_09bbbbb_odBoxOk 1
      ⟨3079, 3143, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_85 :
    b3b_09bbbbb_odBoxOk 1
      ⟨3143, 3207, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_86 :
    b3b_09bbbbb_odBoxOk 1
      ⟨3207, 3271, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_87 :
    b3b_09bbbbb_odBoxOk 1
      ⟨3271, 3335, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_88 :
    b3b_09bbbbb_odBoxOk 1
      ⟨3335, 3399, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_89 :
    b3b_09bbbbb_odBoxOk 1
      ⟨3399, 3463, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_90 :
    b3b_09bbbbb_odBoxOk 1
      ⟨3463, 3527, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_91 :
    b3b_09bbbbb_odBoxOk 1
      ⟨3527, 3655, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_92 :
    b3b_09bbbbb_odBoxOk 1
      ⟨3655, 3783, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_93 :
    b3b_09bbbbb_odBoxOk 1
      ⟨3783, 3911, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_94 :
    b3b_09bbbbb_odBoxOk 1
      ⟨3911, 4039, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_95 :
    b3b_09bbbbb_odBoxOk 1
      ⟨4039, 4167, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_96 :
    b3b_09bbbbb_odBoxOk 1
      ⟨4167, 4295, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_97 :
    b3b_09bbbbb_odBoxOk 1
      ⟨4295, 4423, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_98 :
    b3b_09bbbbb_odBoxOk 1
      ⟨4423, 4551, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_99 :
    b3b_09bbbbb_odBoxOk 1
      ⟨4551, 4679, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_100 :
    b3b_09bbbbb_odBoxOk 1
      ⟨4679, 4807, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_101 :
    b3b_09bbbbb_odBoxOk 1
      ⟨4807, 4935, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_102 :
    b3b_09bbbbb_odBoxOk 1
      ⟨4935, 5063, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_103 :
    b3b_09bbbbb_odBoxOk 1
      ⟨5063, 5191, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_104 :
    b3b_09bbbbb_odBoxOk 1
      ⟨5191, 5319, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_105 :
    b3b_09bbbbb_odBoxOk 1
      ⟨5319, 5575, 256, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_106 :
    b3b_09bbbbb_odBoxOk 1
      ⟨5575, 5831, 256, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_107 :
    b3b_09bbbbb_odBoxOk 1
      ⟨5831, 6087, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_108 :
    b3b_09bbbbb_odBoxOk 1
      ⟨6087, 6343, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_109 :
    b3b_09bbbbb_odBoxOk 1
      ⟨6343, 6599, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_110 :
    b3b_09bbbbb_odBoxOk 1
      ⟨6599, 6855, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_111 :
    b3b_09bbbbb_odBoxOk 1
      ⟨6855, 7111, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_112 :
    b3b_09bbbbb_odBoxOk 1
      ⟨7111, 7367, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_113 :
    b3b_09bbbbb_odBoxOk 1
      ⟨7367, 7623, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_114 :
    b3b_09bbbbb_odBoxOk 1
      ⟨7623, 7879, 256, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_115 :
    b3b_09bbbbb_odBoxOk 1
      ⟨7879, 8135, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_116 :
    b3b_09bbbbb_odBoxOk 1
      ⟨8135, 8391, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_117 :
    b3b_09bbbbb_odBoxOk 1
      ⟨8391, 8647, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_118 :
    b3b_09bbbbb_odBoxOk 1
      ⟨8647, 9159, 256, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_119 :
    b3b_09bbbbb_odBoxOk 1
      ⟨9159, 9671, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_120 :
    b3b_09bbbbb_odBoxOk 1
      ⟨9671, 10183, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_121 :
    b3b_09bbbbb_odBoxOk 1
      ⟨10183, 10695, 256, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_122 :
    b3b_09bbbbb_odBoxOk 1
      ⟨10695, 11207, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_123 :
    b3b_09bbbbb_odBoxOk 1
      ⟨11207, 11719, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_124 :
    b3b_09bbbbb_odBoxOk 1
      ⟨11719, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbbb_pPos b3b_09bbbbb_pNeg b3b_09bbbbb_pPosCol b3b_09bbbbb_pNegCol
      10361 10368 26385 26400 20000 1
      48 1
      1991 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbbb_pPos b3b_09bbbbb_pNeg b3b_09bbbbb_pPosCol b3b_09bbbbb_pNegCol
      10361 10368 26385 26400 20000 1
      48 1
      2 1 (b3b_09bbbbb_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_59 <|
  hr
private theorem b3b_09bbbbb_od1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbbb_pPos b3b_09bbbbb_pNeg b3b_09bbbbb_pPosCol b3b_09bbbbb_pNegCol
      10361 10368 26385 26400 20000 1
      48 1
      9671 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbbb_pPos b3b_09bbbbb_pNeg b3b_09bbbbb_pPosCol b3b_09bbbbb_pNegCol
      10361 10368 26385 26400 20000 1
      48 1
      1991 256 (b3b_09bbbbb_od1_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_119 <|
  hr
private theorem b3b_09bbbbb_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbbb_pPos b3b_09bbbbb_pNeg b3b_09bbbbb_pPosCol b3b_09bbbbb_pNegCol
      10361 10368 26385 26400 20000 1
      48 1
      9671 256 b3b_09bbbbb_od1_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od1_124 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3b_09bbbbb_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbbb_pPos b3b_09bbbbb_pNeg b3b_09bbbbb_pPosCol b3b_09bbbbb_pNegCol
      10361 10368 26385 26400 20000 1
      48 1
      2 1 b3b_09bbbbb_od1_boxes = true :=
  b3b_09bbbbb_od1_ok_s0 <|
  b3b_09bbbbb_od1_ok_s1 <|
  b3b_09bbbbb_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
