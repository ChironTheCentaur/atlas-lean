/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T01U03bCore

/-!
# Mixed Odd Chunk 7 for `[0.5165,0.517]x[1.3855,1.386]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9t01u_03b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t01u_03b_od7_0 :
    m9t01u_03b_odBoxOk 7
      ⟨64, 65, 8, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_1 :
    m9t01u_03b_odBoxOk 7
      ⟨65, 66, 8, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_2 :
    m9t01u_03b_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_3 :
    m9t01u_03b_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_4 :
    m9t01u_03b_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_5 :
    m9t01u_03b_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_6 :
    m9t01u_03b_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_7 :
    m9t01u_03b_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_8 :
    m9t01u_03b_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_9 :
    m9t01u_03b_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_10 :
    m9t01u_03b_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_11 :
    m9t01u_03b_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_12 :
    m9t01u_03b_odBoxOk 7
      ⟨279, 280, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_13 :
    m9t01u_03b_odBoxOk 7
      ⟨280, 281, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_14 :
    m9t01u_03b_odBoxOk 7
      ⟨562, 563, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_15 :
    m9t01u_03b_odBoxOk 7
      ⟨563, 564, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_16 :
    m9t01u_03b_odBoxOk 7
      ⟨564, 565, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_17 :
    m9t01u_03b_odBoxOk 7
      ⟨1130, 1131, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_18 :
    m9t01u_03b_odBoxOk 7
      ⟨1131, 1132, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_19 :
    m9t01u_03b_odBoxOk 7
      ⟨1132, 1133, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_20 :
    m9t01u_03b_odBoxOk 7
      ⟨1133, 1134, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_21 :
    m9t01u_03b_odBoxOk 7
      ⟨1134, 1135, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_22 :
    m9t01u_03b_odBoxOk 7
      ⟨1135, 1137, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_23 :
    m9t01u_03b_odBoxOk 7
      ⟨1137, 1139, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_24 :
    m9t01u_03b_odBoxOk 7
      ⟨1139, 1141, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_25 :
    m9t01u_03b_odBoxOk 7
      ⟨1141, 1143, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_26 :
    m9t01u_03b_odBoxOk 7
      ⟨1143, 1147, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_27 :
    m9t01u_03b_odBoxOk 7
      ⟨1147, 1151, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_28 :
    m9t01u_03b_odBoxOk 7
      ⟨1151, 1155, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_29 :
    m9t01u_03b_odBoxOk 7
      ⟨1155, 1159, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_30 :
    m9t01u_03b_odBoxOk 7
      ⟨1159, 1167, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_31 :
    m9t01u_03b_odBoxOk 7
      ⟨1167, 1175, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_32 :
    m9t01u_03b_odBoxOk 7
      ⟨1175, 1183, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_33 :
    m9t01u_03b_odBoxOk 7
      ⟨1183, 1191, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_34 :
    m9t01u_03b_odBoxOk 7
      ⟨1191, 1199, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_35 :
    m9t01u_03b_odBoxOk 7
      ⟨1199, 1215, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_36 :
    m9t01u_03b_odBoxOk 7
      ⟨1215, 1231, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_37 :
    m9t01u_03b_odBoxOk 7
      ⟨1231, 1247, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_38 :
    m9t01u_03b_odBoxOk 7
      ⟨1247, 1263, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_39 :
    m9t01u_03b_odBoxOk 7
      ⟨1263, 1279, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_40 :
    m9t01u_03b_odBoxOk 7
      ⟨1279, 1295, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_41 :
    m9t01u_03b_odBoxOk 7
      ⟨1295, 1311, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_42 :
    m9t01u_03b_odBoxOk 7
      ⟨1311, 1327, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_43 :
    m9t01u_03b_odBoxOk 7
      ⟨1327, 1359, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_44 :
    m9t01u_03b_odBoxOk 7
      ⟨1359, 1391, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_45 :
    m9t01u_03b_odBoxOk 7
      ⟨1391, 1423, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_46 :
    m9t01u_03b_odBoxOk 7
      ⟨1423, 1455, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_47 :
    m9t01u_03b_odBoxOk 7
      ⟨1455, 1487, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_48 :
    m9t01u_03b_odBoxOk 7
      ⟨1487, 1519, 128, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_49 :
    m9t01u_03b_odBoxOk 7
      ⟨1519, 1551, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_50 :
    m9t01u_03b_odBoxOk 7
      ⟨1551, 1583, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_51 :
    m9t01u_03b_odBoxOk 7
      ⟨1583, 1615, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_52 :
    m9t01u_03b_odBoxOk 7
      ⟨1615, 1647, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_53 :
    m9t01u_03b_odBoxOk 7
      ⟨1647, 1679, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_54 :
    m9t01u_03b_odBoxOk 7
      ⟨1679, 1711, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_55 :
    m9t01u_03b_odBoxOk 7
      ⟨1711, 1775, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_56 :
    m9t01u_03b_odBoxOk 7
      ⟨1775, 1839, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_57 :
    m9t01u_03b_odBoxOk 7
      ⟨1839, 1903, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_58 :
    m9t01u_03b_odBoxOk 7
      ⟨1903, 1967, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_59 :
    m9t01u_03b_odBoxOk 7
      ⟨1967, 2031, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_60 :
    m9t01u_03b_odBoxOk 7
      ⟨2031, 2095, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_61 :
    m9t01u_03b_odBoxOk 7
      ⟨2095, 2159, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_62 :
    m9t01u_03b_odBoxOk 7
      ⟨2159, 2223, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_63 :
    m9t01u_03b_odBoxOk 7
      ⟨2223, 2287, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_64 :
    m9t01u_03b_odBoxOk 7
      ⟨2287, 2351, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_65 :
    m9t01u_03b_odBoxOk 7
      ⟨2351, 2415, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_66 :
    m9t01u_03b_odBoxOk 7
      ⟨2415, 2479, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_67 :
    m9t01u_03b_odBoxOk 7
      ⟨2479, 2543, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_68 :
    m9t01u_03b_odBoxOk 7
      ⟨2543, 2607, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_69 :
    m9t01u_03b_odBoxOk 7
      ⟨2607, 2671, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_70 :
    m9t01u_03b_odBoxOk 7
      ⟨2671, 2735, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_71 :
    m9t01u_03b_odBoxOk 7
      ⟨2735, 2799, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_72 :
    m9t01u_03b_odBoxOk 7
      ⟨2799, 2927, 128, 27, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_73 :
    m9t01u_03b_odBoxOk 7
      ⟨2927, 3055, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_74 :
    m9t01u_03b_odBoxOk 7
      ⟨3055, 3183, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_75 :
    m9t01u_03b_odBoxOk 7
      ⟨3183, 3311, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_76 :
    m9t01u_03b_odBoxOk 7
      ⟨3311, 3439, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_77 :
    m9t01u_03b_odBoxOk 7
      ⟨3439, 3567, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_78 :
    m9t01u_03b_odBoxOk 7
      ⟨3567, 3695, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_79 :
    m9t01u_03b_odBoxOk 7
      ⟨3695, 3823, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_80 :
    m9t01u_03b_odBoxOk 7
      ⟨3823, 3951, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_81 :
    m9t01u_03b_odBoxOk 7
      ⟨3951, 4079, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_82 :
    m9t01u_03b_odBoxOk 7
      ⟨4079, 4207, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_83 :
    m9t01u_03b_odBoxOk 7
      ⟨4207, 4335, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_84 :
    m9t01u_03b_odBoxOk 7
      ⟨4335, 4463, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_85 :
    m9t01u_03b_odBoxOk 7
      ⟨4463, 4719, 128, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_86 :
    m9t01u_03b_odBoxOk 7
      ⟨4719, 4975, 128, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_87 :
    m9t01u_03b_odBoxOk 7
      ⟨4975, 5231, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_88 :
    m9t01u_03b_odBoxOk 7
      ⟨5231, 5487, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_89 :
    m9t01u_03b_odBoxOk 7
      ⟨5487, 5743, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_90 :
    m9t01u_03b_odBoxOk 7
      ⟨11486, 11887, 256, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_91 :
    m9t01u_03b_odBoxOk 7
      ⟨11887, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03b_pPos m9t01u_03b_pNeg m9t01u_03b_pPosCol m9t01u_03b_pNegCol
      1033 1034 2771 2772 2000 7
      48 1
      2031 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03b_pPos m9t01u_03b_pNeg m9t01u_03b_pPosCol m9t01u_03b_pNegCol
      1033 1034 2771 2772 2000 7
      48 1
      8 1 (m9t01u_03b_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_59 <|
  hr
private theorem m9t01u_03b_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03b_pPos m9t01u_03b_pNeg m9t01u_03b_pPosCol m9t01u_03b_pNegCol
      1033 1034 2771 2772 2000 7
      48 1
      2031 128 m9t01u_03b_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_od7_91 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t01u_03b_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03b_pPos m9t01u_03b_pNeg m9t01u_03b_pPosCol m9t01u_03b_pNegCol
      1033 1034 2771 2772 2000 7
      48 1
      8 1 m9t01u_03b_od7_boxes = true :=
  m9t01u_03b_od7_ok_s0 <|
  m9t01u_03b_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
