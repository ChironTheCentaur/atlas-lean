/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4B07Core

/-!
# Mixed Odd Chunk 7 for `[0.51805,0.5184]x[1.399,1.3992]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b6r4b_07` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4b_07_od7_0 :
    b6r4b_07_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_1 :
    b6r4b_07_odBoxOk 7
      ⟨65, 66, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_2 :
    b6r4b_07_odBoxOk 7
      ⟨66, 67, 8, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_3 :
    b6r4b_07_odBoxOk 7
      ⟨134, 135, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_4 :
    b6r4b_07_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_5 :
    b6r4b_07_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_6 :
    b6r4b_07_odBoxOk 7
      ⟨137, 138, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_7 :
    b6r4b_07_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_8 :
    b6r4b_07_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_9 :
    b6r4b_07_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_10 :
    b6r4b_07_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_11 :
    b6r4b_07_odBoxOk 7
      ⟨280, 281, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_12 :
    b6r4b_07_odBoxOk 7
      ⟨562, 563, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_13 :
    b6r4b_07_odBoxOk 7
      ⟨563, 564, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_14 :
    b6r4b_07_odBoxOk 7
      ⟨564, 565, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_15 :
    b6r4b_07_odBoxOk 7
      ⟨1130, 1131, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_16 :
    b6r4b_07_odBoxOk 7
      ⟨1131, 1132, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_17 :
    b6r4b_07_odBoxOk 7
      ⟨1132, 1133, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_18 :
    b6r4b_07_odBoxOk 7
      ⟨1133, 1135, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_19 :
    b6r4b_07_odBoxOk 7
      ⟨1135, 1137, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_20 :
    b6r4b_07_odBoxOk 7
      ⟨1137, 1139, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_21 :
    b6r4b_07_odBoxOk 7
      ⟨1139, 1143, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_22 :
    b6r4b_07_odBoxOk 7
      ⟨1143, 1147, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_23 :
    b6r4b_07_odBoxOk 7
      ⟨1147, 1151, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_24 :
    b6r4b_07_odBoxOk 7
      ⟨1151, 1159, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_25 :
    b6r4b_07_odBoxOk 7
      ⟨1159, 1167, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_26 :
    b6r4b_07_odBoxOk 7
      ⟨1167, 1175, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_27 :
    b6r4b_07_odBoxOk 7
      ⟨1175, 1183, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_28 :
    b6r4b_07_odBoxOk 7
      ⟨1183, 1191, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_29 :
    b6r4b_07_odBoxOk 7
      ⟨1191, 1207, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_30 :
    b6r4b_07_odBoxOk 7
      ⟨1207, 1223, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_31 :
    b6r4b_07_odBoxOk 7
      ⟨1223, 1239, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_32 :
    b6r4b_07_odBoxOk 7
      ⟨1239, 1255, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_33 :
    b6r4b_07_odBoxOk 7
      ⟨1255, 1271, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_34 :
    b6r4b_07_odBoxOk 7
      ⟨1271, 1287, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_35 :
    b6r4b_07_odBoxOk 7
      ⟨1287, 1319, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_36 :
    b6r4b_07_odBoxOk 7
      ⟨1319, 1351, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_37 :
    b6r4b_07_odBoxOk 7
      ⟨1351, 1383, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_38 :
    b6r4b_07_odBoxOk 7
      ⟨1383, 1415, 128, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_39 :
    b6r4b_07_odBoxOk 7
      ⟨1415, 1447, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_40 :
    b6r4b_07_odBoxOk 7
      ⟨1447, 1479, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_41 :
    b6r4b_07_odBoxOk 7
      ⟨1479, 1511, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_42 :
    b6r4b_07_odBoxOk 7
      ⟨1511, 1543, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_43 :
    b6r4b_07_odBoxOk 7
      ⟨1543, 1575, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_44 :
    b6r4b_07_odBoxOk 7
      ⟨1575, 1607, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_45 :
    b6r4b_07_odBoxOk 7
      ⟨1607, 1671, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_46 :
    b6r4b_07_odBoxOk 7
      ⟨1671, 1735, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_47 :
    b6r4b_07_odBoxOk 7
      ⟨1735, 1799, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_48 :
    b6r4b_07_odBoxOk 7
      ⟨1799, 1863, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_49 :
    b6r4b_07_odBoxOk 7
      ⟨1863, 1927, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_50 :
    b6r4b_07_odBoxOk 7
      ⟨1927, 1991, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_51 :
    b6r4b_07_odBoxOk 7
      ⟨1991, 2055, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_52 :
    b6r4b_07_odBoxOk 7
      ⟨2055, 2119, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_53 :
    b6r4b_07_odBoxOk 7
      ⟨2119, 2183, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_54 :
    b6r4b_07_odBoxOk 7
      ⟨2183, 2247, 128, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_55 :
    b6r4b_07_odBoxOk 7
      ⟨2247, 2311, 128, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_56 :
    b6r4b_07_odBoxOk 7
      ⟨2311, 2375, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_57 :
    b6r4b_07_odBoxOk 7
      ⟨2375, 2439, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_58 :
    b6r4b_07_odBoxOk 7
      ⟨2439, 2503, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_59 :
    b6r4b_07_odBoxOk 7
      ⟨2503, 2631, 128, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_60 :
    b6r4b_07_odBoxOk 7
      ⟨2631, 2759, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_61 :
    b6r4b_07_odBoxOk 7
      ⟨2759, 2887, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_62 :
    b6r4b_07_odBoxOk 7
      ⟨2887, 3015, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_63 :
    b6r4b_07_odBoxOk 7
      ⟨3015, 3143, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_64 :
    b6r4b_07_odBoxOk 7
      ⟨3143, 3271, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_65 :
    b6r4b_07_odBoxOk 7
      ⟨3271, 3399, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_66 :
    b6r4b_07_odBoxOk 7
      ⟨3399, 3527, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_67 :
    b6r4b_07_odBoxOk 7
      ⟨3527, 3655, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_68 :
    b6r4b_07_odBoxOk 7
      ⟨3655, 3783, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_69 :
    b6r4b_07_odBoxOk 7
      ⟨3783, 3911, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_70 :
    b6r4b_07_odBoxOk 7
      ⟨3911, 4167, 128, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_71 :
    b6r4b_07_odBoxOk 7
      ⟨4167, 4423, 128, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_72 :
    b6r4b_07_odBoxOk 7
      ⟨4423, 4679, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_73 :
    b6r4b_07_odBoxOk 7
      ⟨4679, 4935, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_74 :
    b6r4b_07_odBoxOk 7
      ⟨4935, 5191, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_75 :
    b6r4b_07_odBoxOk 7
      ⟨5191, 5447, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_76 :
    b6r4b_07_odBoxOk 7
      ⟨5447, 5703, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_77 :
    b6r4b_07_odBoxOk 7
      ⟨11406, 11847, 256, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od7_78 :
    b6r4b_07_odBoxOk 7
      ⟨11847, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r4b_07_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_07_pPos b6r4b_07_pNeg b6r4b_07_pPosCol b6r4b_07_pNegCol
      10361 10368 27980 27984 20000 7
      48 1 8 1 b6r4b_07_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od7_78 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
