/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B18abaCore

/-!
# Mixed Odd Chunk 3 for `[0.51125,0.512]x[1.24,1.24125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m5b_18aba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_18aba_od3_0 :
    m5b_18aba_odBoxOk 3
      ⟨64, 65, 16, 44, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_1 :
    m5b_18aba_odBoxOk 3
      ⟨130, 131, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_2 :
    m5b_18aba_odBoxOk 3
      ⟨131, 132, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_3 :
    m5b_18aba_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_4 :
    m5b_18aba_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_5 :
    m5b_18aba_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_6 :
    m5b_18aba_odBoxOk 3
      ⟨135, 136, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_7 :
    m5b_18aba_odBoxOk 3
      ⟨272, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_8 :
    m5b_18aba_odBoxOk 3
      ⟨273, 274, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_9 :
    m5b_18aba_odBoxOk 3
      ⟨274, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_10 :
    m5b_18aba_odBoxOk 3
      ⟨275, 276, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_11 :
    m5b_18aba_odBoxOk 3
      ⟨276, 277, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_12 :
    m5b_18aba_odBoxOk 3
      ⟨277, 278, 64, 44, 18, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_13 :
    m5b_18aba_odBoxOk 3
      ⟨556, 557, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_14 :
    m5b_18aba_odBoxOk 3
      ⟨557, 558, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_15 :
    m5b_18aba_odBoxOk 3
      ⟨558, 559, 128, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_16 :
    m5b_18aba_odBoxOk 3
      ⟨559, 560, 128, 44, 18, 5, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_17 :
    m5b_18aba_odBoxOk 3
      ⟨1120, 1121, 256, 50, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_18 :
    m5b_18aba_odBoxOk 3
      ⟨1121, 1122, 256, 50, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_19 :
    m5b_18aba_odBoxOk 3
      ⟨1122, 1123, 256, 50, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_20 :
    m5b_18aba_odBoxOk 3
      ⟨1123, 1125, 256, 44, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_21 :
    m5b_18aba_odBoxOk 3
      ⟨1125, 1127, 256, 44, 18, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_22 :
    m5b_18aba_odBoxOk 3
      ⟨1127, 1129, 256, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_23 :
    m5b_18aba_odBoxOk 3
      ⟨1129, 1131, 256, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_24 :
    m5b_18aba_odBoxOk 3
      ⟨1131, 1135, 256, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_25 :
    m5b_18aba_odBoxOk 3
      ⟨1135, 1139, 256, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_26 :
    m5b_18aba_odBoxOk 3
      ⟨1139, 1143, 256, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_27 :
    m5b_18aba_odBoxOk 3
      ⟨1143, 1147, 256, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_28 :
    m5b_18aba_odBoxOk 3
      ⟨1147, 1151, 256, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_29 :
    m5b_18aba_odBoxOk 3
      ⟨1151, 1159, 256, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_30 :
    m5b_18aba_odBoxOk 3
      ⟨1159, 1163, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_31 :
    m5b_18aba_odBoxOk 3
      ⟨1163, 1167, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_32 :
    m5b_18aba_odBoxOk 3
      ⟨1167, 1175, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_33 :
    m5b_18aba_odBoxOk 3
      ⟨1175, 1183, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_34 :
    m5b_18aba_odBoxOk 3
      ⟨1183, 1191, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_35 :
    m5b_18aba_odBoxOk 3
      ⟨1191, 1199, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_36 :
    m5b_18aba_odBoxOk 3
      ⟨1199, 1207, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_37 :
    m5b_18aba_odBoxOk 3
      ⟨1207, 1215, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_38 :
    m5b_18aba_odBoxOk 3
      ⟨1215, 1223, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_39 :
    m5b_18aba_odBoxOk 3
      ⟨1223, 1231, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_40 :
    m5b_18aba_odBoxOk 3
      ⟨1231, 1247, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_41 :
    m5b_18aba_odBoxOk 3
      ⟨1247, 1263, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_42 :
    m5b_18aba_odBoxOk 3
      ⟨1263, 1279, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_43 :
    m5b_18aba_odBoxOk 3
      ⟨1279, 1295, 256, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_44 :
    m5b_18aba_odBoxOk 3
      ⟨1295, 1311, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_45 :
    m5b_18aba_odBoxOk 3
      ⟨1311, 1327, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_46 :
    m5b_18aba_odBoxOk 3
      ⟨1327, 1343, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_47 :
    m5b_18aba_odBoxOk 3
      ⟨1343, 1359, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_48 :
    m5b_18aba_odBoxOk 3
      ⟨1359, 1375, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_49 :
    m5b_18aba_odBoxOk 3
      ⟨1375, 1391, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_50 :
    m5b_18aba_odBoxOk 3
      ⟨1391, 1423, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_51 :
    m5b_18aba_odBoxOk 3
      ⟨1423, 1455, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_52 :
    m5b_18aba_odBoxOk 3
      ⟨1455, 1487, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_53 :
    m5b_18aba_odBoxOk 3
      ⟨1487, 1519, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_54 :
    m5b_18aba_odBoxOk 3
      ⟨1519, 1551, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_55 :
    m5b_18aba_odBoxOk 3
      ⟨1551, 1583, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_56 :
    m5b_18aba_odBoxOk 3
      ⟨1583, 1615, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_57 :
    m5b_18aba_odBoxOk 3
      ⟨1615, 1647, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_58 :
    m5b_18aba_odBoxOk 3
      ⟨1647, 1679, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_59 :
    m5b_18aba_odBoxOk 3
      ⟨1679, 1711, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_60 :
    m5b_18aba_odBoxOk 3
      ⟨1711, 1743, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_61 :
    m5b_18aba_odBoxOk 3
      ⟨1743, 1775, 256, 42, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_62 :
    m5b_18aba_odBoxOk 3
      ⟨1775, 1839, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_63 :
    m5b_18aba_odBoxOk 3
      ⟨1839, 1903, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_64 :
    m5b_18aba_odBoxOk 3
      ⟨1903, 1967, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_65 :
    m5b_18aba_odBoxOk 3
      ⟨1967, 2031, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_66 :
    m5b_18aba_odBoxOk 3
      ⟨2031, 2095, 256, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_67 :
    m5b_18aba_odBoxOk 3
      ⟨2095, 2159, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_68 :
    m5b_18aba_odBoxOk 3
      ⟨2159, 2223, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_69 :
    m5b_18aba_odBoxOk 3
      ⟨2223, 2287, 256, 40, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_70 :
    m5b_18aba_odBoxOk 3
      ⟨2287, 2351, 256, 40, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_71 :
    m5b_18aba_odBoxOk 3
      ⟨2351, 2415, 256, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_72 :
    m5b_18aba_odBoxOk 3
      ⟨2415, 2479, 256, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_73 :
    m5b_18aba_odBoxOk 3
      ⟨2479, 2543, 256, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_74 :
    m5b_18aba_odBoxOk 3
      ⟨2543, 2671, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_75 :
    m5b_18aba_odBoxOk 3
      ⟨2671, 2799, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_76 :
    m5b_18aba_odBoxOk 3
      ⟨2799, 2927, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_77 :
    m5b_18aba_odBoxOk 3
      ⟨2927, 3055, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_78 :
    m5b_18aba_odBoxOk 3
      ⟨3055, 3183, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_79 :
    m5b_18aba_odBoxOk 3
      ⟨3183, 3311, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_80 :
    m5b_18aba_odBoxOk 3
      ⟨3311, 3439, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_81 :
    m5b_18aba_odBoxOk 3
      ⟨3439, 3567, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_82 :
    m5b_18aba_odBoxOk 3
      ⟨3567, 3695, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_83 :
    m5b_18aba_odBoxOk 3
      ⟨3695, 3823, 256, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_84 :
    m5b_18aba_odBoxOk 3
      ⟨3823, 3951, 256, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_85 :
    m5b_18aba_odBoxOk 3
      ⟨3951, 4079, 256, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_86 :
    m5b_18aba_odBoxOk 3
      ⟨4079, 4335, 256, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_87 :
    m5b_18aba_odBoxOk 3
      ⟨4335, 4591, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_88 :
    m5b_18aba_odBoxOk 3
      ⟨4591, 4847, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_89 :
    m5b_18aba_odBoxOk 3
      ⟨4847, 5103, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_90 :
    m5b_18aba_odBoxOk 3
      ⟨5103, 5359, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_91 :
    m5b_18aba_odBoxOk 3
      ⟨5359, 5615, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_92 :
    m5b_18aba_odBoxOk 3
      ⟨5615, 5871, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_93 :
    m5b_18aba_odBoxOk 3
      ⟨5871, 6127, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_94 :
    m5b_18aba_odBoxOk 3
      ⟨6127, 6383, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_95 :
    m5b_18aba_odBoxOk 3
      ⟨6383, 6639, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_96 :
    m5b_18aba_odBoxOk 3
      ⟨6639, 6895, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_97 :
    m5b_18aba_odBoxOk 3
      ⟨6895, 7151, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_98 :
    m5b_18aba_odBoxOk 3
      ⟨7151, 7663, 256, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_99 :
    m5b_18aba_odBoxOk 3
      ⟨7663, 8175, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_100 :
    m5b_18aba_odBoxOk 3
      ⟨8175, 8687, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_101 :
    m5b_18aba_odBoxOk 3
      ⟨8687, 9199, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_102 :
    m5b_18aba_odBoxOk 3
      ⟨9199, 9711, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_103 :
    m5b_18aba_odBoxOk 3
      ⟨9711, 10223, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_104 :
    m5b_18aba_odBoxOk 3
      ⟨10223, 10735, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_105 :
    m5b_18aba_odBoxOk 3
      ⟨10735, 11247, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_106 :
    m5b_18aba_odBoxOk 3
      ⟨11247, 11759, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_107 :
    m5b_18aba_odBoxOk 3
      ⟨11759, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18aba_pPos m5b_18aba_pNeg m5b_18aba_pPosCol m5b_18aba_pNegCol
      2045 2048 4960 4965 4000 3
      48 1
      1711 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18aba_pPos m5b_18aba_pNeg m5b_18aba_pPosCol m5b_18aba_pNegCol
      2045 2048 4960 4965 4000 3
      48 1
      4 1 (m5b_18aba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_59 <|
  hr
private theorem m5b_18aba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18aba_pPos m5b_18aba_pNeg m5b_18aba_pPosCol m5b_18aba_pNegCol
      2045 2048 4960 4965 4000 3
      48 1
      1711 256 m5b_18aba_od3_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od3_107 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m5b_18aba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18aba_pPos m5b_18aba_pNeg m5b_18aba_pPosCol m5b_18aba_pNegCol
      2045 2048 4960 4965 4000 3
      48 1
      4 1 m5b_18aba_od3_boxes = true :=
  m5b_18aba_od3_ok_s0 <|
  m5b_18aba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
