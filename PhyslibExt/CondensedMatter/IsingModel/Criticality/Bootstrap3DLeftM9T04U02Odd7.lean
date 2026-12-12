/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T04U02Core

/-!
# Mixed Odd Chunk 7 for `[0.5165,0.517]x[1.392,1.39225]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9t04u_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t04u_02_od7_0 :
    m9t04u_02_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_1 :
    m9t04u_02_odBoxOk 7
      ⟨65, 66, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_2 :
    m9t04u_02_odBoxOk 7
      ⟨66, 67, 8, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_3 :
    m9t04u_02_odBoxOk 7
      ⟨134, 135, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_4 :
    m9t04u_02_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_5 :
    m9t04u_02_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_6 :
    m9t04u_02_odBoxOk 7
      ⟨137, 138, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_7 :
    m9t04u_02_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_8 :
    m9t04u_02_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_9 :
    m9t04u_02_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_10 :
    m9t04u_02_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_11 :
    m9t04u_02_odBoxOk 7
      ⟨280, 281, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_12 :
    m9t04u_02_odBoxOk 7
      ⟨562, 563, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_13 :
    m9t04u_02_odBoxOk 7
      ⟨563, 564, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_14 :
    m9t04u_02_odBoxOk 7
      ⟨564, 565, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_15 :
    m9t04u_02_odBoxOk 7
      ⟨1130, 1131, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_16 :
    m9t04u_02_odBoxOk 7
      ⟨1131, 1132, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_17 :
    m9t04u_02_odBoxOk 7
      ⟨1132, 1133, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_18 :
    m9t04u_02_odBoxOk 7
      ⟨1133, 1134, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_19 :
    m9t04u_02_odBoxOk 7
      ⟨1134, 1135, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_20 :
    m9t04u_02_odBoxOk 7
      ⟨1135, 1137, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_21 :
    m9t04u_02_odBoxOk 7
      ⟨1137, 1139, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_22 :
    m9t04u_02_odBoxOk 7
      ⟨1139, 1141, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_23 :
    m9t04u_02_odBoxOk 7
      ⟨1141, 1145, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_24 :
    m9t04u_02_odBoxOk 7
      ⟨1145, 1149, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_25 :
    m9t04u_02_odBoxOk 7
      ⟨1149, 1153, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_26 :
    m9t04u_02_odBoxOk 7
      ⟨1153, 1161, 128, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_27 :
    m9t04u_02_odBoxOk 7
      ⟨1161, 1169, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_28 :
    m9t04u_02_odBoxOk 7
      ⟨1169, 1177, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_29 :
    m9t04u_02_odBoxOk 7
      ⟨1177, 1185, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_30 :
    m9t04u_02_odBoxOk 7
      ⟨1185, 1193, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_31 :
    m9t04u_02_odBoxOk 7
      ⟨1193, 1209, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_32 :
    m9t04u_02_odBoxOk 7
      ⟨1209, 1225, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_33 :
    m9t04u_02_odBoxOk 7
      ⟨1225, 1241, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_34 :
    m9t04u_02_odBoxOk 7
      ⟨1241, 1257, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_35 :
    m9t04u_02_odBoxOk 7
      ⟨1257, 1273, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_36 :
    m9t04u_02_odBoxOk 7
      ⟨1273, 1289, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_37 :
    m9t04u_02_odBoxOk 7
      ⟨1289, 1321, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_38 :
    m9t04u_02_odBoxOk 7
      ⟨1321, 1353, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_39 :
    m9t04u_02_odBoxOk 7
      ⟨1353, 1385, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_40 :
    m9t04u_02_odBoxOk 7
      ⟨1385, 1417, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_41 :
    m9t04u_02_odBoxOk 7
      ⟨1417, 1449, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_42 :
    m9t04u_02_odBoxOk 7
      ⟨1449, 1481, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_43 :
    m9t04u_02_odBoxOk 7
      ⟨1481, 1513, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_44 :
    m9t04u_02_odBoxOk 7
      ⟨1513, 1545, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_45 :
    m9t04u_02_odBoxOk 7
      ⟨1545, 1577, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_46 :
    m9t04u_02_odBoxOk 7
      ⟨1577, 1641, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_47 :
    m9t04u_02_odBoxOk 7
      ⟨1641, 1705, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_48 :
    m9t04u_02_odBoxOk 7
      ⟨1705, 1769, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_49 :
    m9t04u_02_odBoxOk 7
      ⟨1769, 1833, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_50 :
    m9t04u_02_odBoxOk 7
      ⟨1833, 1897, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_51 :
    m9t04u_02_odBoxOk 7
      ⟨1897, 1961, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_52 :
    m9t04u_02_odBoxOk 7
      ⟨1961, 2025, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_53 :
    m9t04u_02_odBoxOk 7
      ⟨2025, 2089, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_54 :
    m9t04u_02_odBoxOk 7
      ⟨2089, 2153, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_55 :
    m9t04u_02_odBoxOk 7
      ⟨2153, 2217, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_56 :
    m9t04u_02_odBoxOk 7
      ⟨2217, 2281, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_57 :
    m9t04u_02_odBoxOk 7
      ⟨2281, 2345, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_58 :
    m9t04u_02_odBoxOk 7
      ⟨2345, 2409, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_59 :
    m9t04u_02_odBoxOk 7
      ⟨2409, 2473, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_60 :
    m9t04u_02_odBoxOk 7
      ⟨2473, 2601, 128, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_61 :
    m9t04u_02_odBoxOk 7
      ⟨2601, 2729, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_62 :
    m9t04u_02_odBoxOk 7
      ⟨2729, 2857, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_63 :
    m9t04u_02_odBoxOk 7
      ⟨2857, 2985, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_64 :
    m9t04u_02_odBoxOk 7
      ⟨2985, 3113, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_65 :
    m9t04u_02_odBoxOk 7
      ⟨3113, 3241, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_66 :
    m9t04u_02_odBoxOk 7
      ⟨3241, 3369, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_67 :
    m9t04u_02_odBoxOk 7
      ⟨3369, 3497, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_68 :
    m9t04u_02_odBoxOk 7
      ⟨3497, 3625, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_69 :
    m9t04u_02_odBoxOk 7
      ⟨3625, 3753, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_70 :
    m9t04u_02_odBoxOk 7
      ⟨3753, 3881, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_71 :
    m9t04u_02_odBoxOk 7
      ⟨3881, 4009, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_72 :
    m9t04u_02_odBoxOk 7
      ⟨4009, 4137, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_73 :
    m9t04u_02_odBoxOk 7
      ⟨4137, 4265, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_74 :
    m9t04u_02_odBoxOk 7
      ⟨4265, 4521, 128, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_75 :
    m9t04u_02_odBoxOk 7
      ⟨4521, 4777, 128, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_76 :
    m9t04u_02_odBoxOk 7
      ⟨4777, 5033, 128, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_77 :
    m9t04u_02_odBoxOk 7
      ⟨5033, 5289, 128, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_78 :
    m9t04u_02_odBoxOk 7
      ⟨5289, 5545, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_79 :
    m9t04u_02_odBoxOk 7
      ⟨5545, 5801, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_80 :
    m9t04u_02_odBoxOk 7
      ⟨5801, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04u_02_pPos m9t04u_02_pNeg m9t04u_02_pPosCol m9t04u_02_pNegCol
      2066 2068 5568 5569 4000 7
      48 1
      2473 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04u_02_pPos m9t04u_02_pNeg m9t04u_02_pPosCol m9t04u_02_pNegCol
      2066 2068 5568 5569 4000 7
      48 1
      8 1 (m9t04u_02_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_59 <|
  hr
private theorem m9t04u_02_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04u_02_pPos m9t04u_02_pNeg m9t04u_02_pPosCol m9t04u_02_pNegCol
      2066 2068 5568 5569 4000 7
      48 1
      2473 128 m9t04u_02_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od7_80 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t04u_02_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04u_02_pPos m9t04u_02_pNeg m9t04u_02_pPosCol m9t04u_02_pNegCol
      2066 2068 5568 5569 4000 7
      48 1
      8 1 m9t04u_02_od7_boxes = true :=
  m9t04u_02_od7_ok_s0 <|
  m9t04u_02_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
