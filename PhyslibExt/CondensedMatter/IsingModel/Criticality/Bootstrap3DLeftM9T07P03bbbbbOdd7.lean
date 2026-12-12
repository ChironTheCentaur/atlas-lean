/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbbbCore

/-!
# Mixed Odd Chunk 7 for `[0.516875,0.517]x[1.397375,1.3975]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9t07p_03bbbbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07p_03bbbbb_od7_0 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨64, 65, 8, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_1 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨65, 66, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_2 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨66, 67, 8, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_3 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨134, 135, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_4 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_5 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_6 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_7 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_8 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_9 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_10 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨278, 279, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_11 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨558, 559, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_12 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨559, 560, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_13 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨560, 561, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_14 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1122, 1123, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_15 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1123, 1124, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_16 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1124, 1125, 128, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_17 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨2250, 2251, 256, 46, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_18 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨2251, 2252, 256, 46, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_19 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨2252, 2253, 256, 46, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_20 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨2253, 2254, 256, 46, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_21 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1127, 1128, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_22 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1128, 1129, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_23 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1129, 1131, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_24 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1131, 1133, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_25 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1133, 1137, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_26 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1137, 1141, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_27 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1141, 1145, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_28 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1145, 1153, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_29 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1153, 1161, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_30 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1161, 1169, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_31 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1169, 1177, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_32 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1177, 1193, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_33 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1193, 1209, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_34 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1209, 1225, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_35 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1225, 1241, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_36 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1241, 1257, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_37 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1257, 1273, 128, 39, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_38 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1273, 1305, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_39 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1305, 1337, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_40 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1337, 1369, 128, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_41 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1369, 1401, 128, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_42 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1401, 1433, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_43 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1433, 1465, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_44 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1465, 1497, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_45 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1497, 1529, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_46 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1529, 1561, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_47 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1561, 1593, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_48 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1593, 1657, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_49 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1657, 1721, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_50 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1721, 1785, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_51 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1785, 1849, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_52 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1849, 1913, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_53 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1913, 1977, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_54 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨1977, 2041, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_55 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨2041, 2105, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_56 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨2105, 2169, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_57 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨2169, 2233, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_58 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨2233, 2297, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_59 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨2297, 2361, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_60 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨2361, 2425, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_61 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨2425, 2489, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_62 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨2489, 2553, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_63 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨2553, 2617, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_64 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨2617, 2745, 128, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_65 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨2745, 2873, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_66 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨2873, 3001, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_67 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨3001, 3129, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_68 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨3129, 3257, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_69 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨3257, 3385, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_70 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨3385, 3513, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_71 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨3513, 3641, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_72 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨3641, 3769, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_73 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨3769, 3897, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_74 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨3897, 4025, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_75 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨4025, 4153, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_76 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨4153, 4281, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_77 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨4281, 4409, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_78 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨4409, 4537, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_79 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨4537, 4793, 128, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_80 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨4793, 5049, 128, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_81 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨5049, 5305, 128, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_82 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨5305, 5561, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_83 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨5561, 5817, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_84 :
    m9t07p_03bbbbb_odBoxOk 7
      ⟨5817, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbbb_pPos m9t07p_03bbbbb_pNeg m9t07p_03bbbbb_pPosCol m9t07p_03bbbbb_pNegCol
      4135 4136 11179 11180 8000 7
      48 1
      2361 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbbb_pPos m9t07p_03bbbbb_pNeg m9t07p_03bbbbb_pPosCol m9t07p_03bbbbb_pNegCol
      4135 4136 11179 11180 8000 7
      48 1
      8 1 (m9t07p_03bbbbb_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_59 <|
  hr
private theorem m9t07p_03bbbbb_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbbb_pPos m9t07p_03bbbbb_pNeg m9t07p_03bbbbb_pPosCol m9t07p_03bbbbb_pNegCol
      4135 4136 11179 11180 8000 7
      48 1
      2361 128 m9t07p_03bbbbb_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od7_84 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07p_03bbbbb_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbbb_pPos m9t07p_03bbbbb_pNeg m9t07p_03bbbbb_pPosCol m9t07p_03bbbbb_pNegCol
      4135 4136 11179 11180 8000 7
      48 1
      8 1 m9t07p_03bbbbb_od7_boxes = true :=
  m9t07p_03bbbbb_od7_ok_s0 <|
  m9t07p_03bbbbb_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
