/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0807bbaCore

/-!
# Mixed Odd Chunk 7 for `[0.51675,0.517]x[1.3995,1.39975]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9t08_07bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_07bba_od7_0 :
    m9t08_07bba_odBoxOk 7
      ⟨128, 129, 16, 52, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_1 :
    m9t08_07bba_odBoxOk 7
      ⟨129, 130, 16, 52, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_2 :
    m9t08_07bba_odBoxOk 7
      ⟨130, 131, 16, 52, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_3 :
    m9t08_07bba_odBoxOk 7
      ⟨131, 132, 16, 52, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_4 :
    m9t08_07bba_odBoxOk 7
      ⟨132, 133, 16, 52, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_5 :
    m9t08_07bba_odBoxOk 7
      ⟨133, 134, 16, 52, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_6 :
    m9t08_07bba_odBoxOk 7
      ⟨134, 135, 16, 52, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_7 :
    m9t08_07bba_odBoxOk 7
      ⟨135, 136, 16, 52, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_8 :
    m9t08_07bba_odBoxOk 7
      ⟨272, 273, 32, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_9 :
    m9t08_07bba_odBoxOk 7
      ⟨273, 274, 32, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_10 :
    m9t08_07bba_odBoxOk 7
      ⟨274, 275, 32, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_11 :
    m9t08_07bba_odBoxOk 7
      ⟨275, 276, 32, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_12 :
    m9t08_07bba_odBoxOk 7
      ⟨276, 277, 32, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_13 :
    m9t08_07bba_odBoxOk 7
      ⟨277, 278, 32, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_14 :
    m9t08_07bba_odBoxOk 7
      ⟨278, 279, 32, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_15 :
    m9t08_07bba_odBoxOk 7
      ⟨558, 559, 64, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_16 :
    m9t08_07bba_odBoxOk 7
      ⟨559, 560, 64, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_17 :
    m9t08_07bba_odBoxOk 7
      ⟨560, 561, 64, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_18 :
    m9t08_07bba_odBoxOk 7
      ⟨561, 562, 64, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_19 :
    m9t08_07bba_odBoxOk 7
      ⟨1124, 1125, 128, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_20 :
    m9t08_07bba_odBoxOk 7
      ⟨1125, 1126, 128, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_21 :
    m9t08_07bba_odBoxOk 7
      ⟨1126, 1127, 128, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_22 :
    m9t08_07bba_odBoxOk 7
      ⟨1127, 1128, 128, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_23 :
    m9t08_07bba_odBoxOk 7
      ⟨1128, 1129, 128, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_24 :
    m9t08_07bba_odBoxOk 7
      ⟨1129, 1131, 128, 52, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_25 :
    m9t08_07bba_odBoxOk 7
      ⟨1131, 1133, 128, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_26 :
    m9t08_07bba_odBoxOk 7
      ⟨1133, 1135, 128, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_27 :
    m9t08_07bba_odBoxOk 7
      ⟨1135, 1139, 128, 52, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_28 :
    m9t08_07bba_odBoxOk 7
      ⟨1139, 1143, 128, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_29 :
    m9t08_07bba_odBoxOk 7
      ⟨1143, 1147, 128, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_30 :
    m9t08_07bba_odBoxOk 7
      ⟨1147, 1151, 128, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_31 :
    m9t08_07bba_odBoxOk 7
      ⟨1151, 1159, 128, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_32 :
    m9t08_07bba_odBoxOk 7
      ⟨1159, 1167, 128, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_33 :
    m9t08_07bba_odBoxOk 7
      ⟨1167, 1175, 128, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_34 :
    m9t08_07bba_odBoxOk 7
      ⟨1175, 1183, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_35 :
    m9t08_07bba_odBoxOk 7
      ⟨1183, 1191, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_36 :
    m9t08_07bba_odBoxOk 7
      ⟨1191, 1207, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_37 :
    m9t08_07bba_odBoxOk 7
      ⟨1207, 1223, 128, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_38 :
    m9t08_07bba_odBoxOk 7
      ⟨1223, 1239, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_39 :
    m9t08_07bba_odBoxOk 7
      ⟨1239, 1255, 128, 51, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_40 :
    m9t08_07bba_odBoxOk 7
      ⟨1255, 1271, 128, 51, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_41 :
    m9t08_07bba_odBoxOk 7
      ⟨1271, 1287, 128, 51, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_42 :
    m9t08_07bba_odBoxOk 7
      ⟨1287, 1303, 128, 50, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_43 :
    m9t08_07bba_odBoxOk 7
      ⟨1303, 1319, 128, 50, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_44 :
    m9t08_07bba_odBoxOk 7
      ⟨1319, 1351, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_45 :
    m9t08_07bba_odBoxOk 7
      ⟨1351, 1383, 128, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_46 :
    m9t08_07bba_odBoxOk 7
      ⟨1383, 1415, 128, 50, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_47 :
    m9t08_07bba_odBoxOk 7
      ⟨1415, 1447, 128, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_48 :
    m9t08_07bba_odBoxOk 7
      ⟨1447, 1479, 128, 49, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_49 :
    m9t08_07bba_odBoxOk 7
      ⟨1479, 1511, 128, 49, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_50 :
    m9t08_07bba_odBoxOk 7
      ⟨1511, 1543, 128, 49, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_51 :
    m9t08_07bba_odBoxOk 7
      ⟨1543, 1575, 128, 48, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_52 :
    m9t08_07bba_odBoxOk 7
      ⟨1575, 1607, 128, 48, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_53 :
    m9t08_07bba_odBoxOk 7
      ⟨1607, 1639, 128, 48, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_54 :
    m9t08_07bba_odBoxOk 7
      ⟨1639, 1671, 128, 48, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_55 :
    m9t08_07bba_odBoxOk 7
      ⟨1671, 1703, 128, 47, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_56 :
    m9t08_07bba_odBoxOk 7
      ⟨1703, 1735, 128, 47, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_57 :
    m9t08_07bba_odBoxOk 7
      ⟨1735, 1767, 128, 47, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_58 :
    m9t08_07bba_odBoxOk 7
      ⟨1767, 1799, 128, 47, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_59 :
    m9t08_07bba_odBoxOk 7
      ⟨1799, 1831, 128, 46, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_60 :
    m9t08_07bba_odBoxOk 7
      ⟨1831, 1863, 128, 46, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_61 :
    m9t08_07bba_odBoxOk 7
      ⟨1863, 1927, 128, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_62 :
    m9t08_07bba_odBoxOk 7
      ⟨1927, 1991, 128, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_63 :
    m9t08_07bba_odBoxOk 7
      ⟨1991, 2055, 128, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_64 :
    m9t08_07bba_odBoxOk 7
      ⟨2055, 2119, 128, 44, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_65 :
    m9t08_07bba_odBoxOk 7
      ⟨2119, 2183, 128, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_66 :
    m9t08_07bba_odBoxOk 7
      ⟨2183, 2247, 128, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_67 :
    m9t08_07bba_odBoxOk 7
      ⟨2247, 2311, 128, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_68 :
    m9t08_07bba_odBoxOk 7
      ⟨2311, 2375, 128, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_69 :
    m9t08_07bba_odBoxOk 7
      ⟨2375, 2439, 128, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_70 :
    m9t08_07bba_odBoxOk 7
      ⟨2439, 2503, 128, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_71 :
    m9t08_07bba_odBoxOk 7
      ⟨2503, 2567, 128, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_72 :
    m9t08_07bba_odBoxOk 7
      ⟨2567, 2631, 128, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_73 :
    m9t08_07bba_odBoxOk 7
      ⟨2631, 2695, 128, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_74 :
    m9t08_07bba_odBoxOk 7
      ⟨2695, 2759, 128, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_75 :
    m9t08_07bba_odBoxOk 7
      ⟨2759, 2823, 128, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_76 :
    m9t08_07bba_odBoxOk 7
      ⟨2823, 2887, 128, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_77 :
    m9t08_07bba_odBoxOk 7
      ⟨2887, 2951, 128, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_78 :
    m9t08_07bba_odBoxOk 7
      ⟨2951, 3015, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_79 :
    m9t08_07bba_odBoxOk 7
      ⟨3015, 3079, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_80 :
    m9t08_07bba_odBoxOk 7
      ⟨3079, 3207, 128, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_81 :
    m9t08_07bba_odBoxOk 7
      ⟨3207, 3335, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_82 :
    m9t08_07bba_odBoxOk 7
      ⟨3335, 3463, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_83 :
    m9t08_07bba_odBoxOk 7
      ⟨3463, 3591, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_84 :
    m9t08_07bba_odBoxOk 7
      ⟨3591, 3719, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_85 :
    m9t08_07bba_odBoxOk 7
      ⟨3719, 3847, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_86 :
    m9t08_07bba_odBoxOk 7
      ⟨3847, 3975, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_87 :
    m9t08_07bba_odBoxOk 7
      ⟨3975, 4103, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_88 :
    m9t08_07bba_odBoxOk 7
      ⟨4103, 4231, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_89 :
    m9t08_07bba_odBoxOk 7
      ⟨4231, 4359, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_90 :
    m9t08_07bba_odBoxOk 7
      ⟨4359, 4487, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_91 :
    m9t08_07bba_odBoxOk 7
      ⟨4487, 4615, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_92 :
    m9t08_07bba_odBoxOk 7
      ⟨4615, 4743, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_93 :
    m9t08_07bba_odBoxOk 7
      ⟨4743, 4871, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_94 :
    m9t08_07bba_odBoxOk 7
      ⟨4871, 5127, 128, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_95 :
    m9t08_07bba_odBoxOk 7
      ⟨5127, 5383, 128, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_96 :
    m9t08_07bba_odBoxOk 7
      ⟨5383, 5639, 128, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_97 :
    m9t08_07bba_odBoxOk 7
      ⟨5639, 5895, 128, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_98 :
    m9t08_07bba_odBoxOk 7
      ⟨5895, 6151, 128, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_99 :
    m9t08_07bba_odBoxOk 7
      ⟨6151, 6407, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_100 :
    m9t08_07bba_odBoxOk 7
      ⟨6407, 6663, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_101 :
    m9t08_07bba_odBoxOk 7
      ⟨6663, 6919, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_102 :
    m9t08_07bba_odBoxOk 7
      ⟨6919, 7175, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_103 :
    m9t08_07bba_odBoxOk 7
      ⟨14350, 14855, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_104 :
    m9t08_07bba_odBoxOk 7
      ⟨14855, 15360, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_pPos m9t08_07bba_pNeg m9t08_07bba_pPosCol m9t08_07bba_pNegCol
      2067 2068 5598 5599 4000 7
      60 1
      1831 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_pPos m9t08_07bba_pNeg m9t08_07bba_pPosCol m9t08_07bba_pNegCol
      2067 2068 5598 5599 4000 7
      60 1
      8 1 (m9t08_07bba_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_59 <|
  hr
private theorem m9t08_07bba_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_pPos m9t08_07bba_pNeg m9t08_07bba_pPosCol m9t08_07bba_pNegCol
      2067 2068 5598 5599 4000 7
      60 1
      1831 128 m9t08_07bba_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od7_104 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t08_07bba_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_pPos m9t08_07bba_pNeg m9t08_07bba_pPosCol m9t08_07bba_pNegCol
      2067 2068 5598 5599 4000 7
      60 1
      8 1 m9t08_07bba_od7_boxes = true :=
  m9t08_07bba_od7_ok_s0 <|
  m9t08_07bba_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
