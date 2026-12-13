/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAB07bbbCore

/-!
# Mixed Odd Chunk 9 for `[0.51675,0.517]x[1.371719,1.3725]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9aab_07bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aab_07bbb_od9_0 :
    m9aab_07bbb_odBoxOk 9
      ⟨160, 161, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_1 :
    m9aab_07bbb_odBoxOk 9
      ⟨161, 162, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_2 :
    m9aab_07bbb_odBoxOk 9
      ⟨162, 163, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_3 :
    m9aab_07bbb_odBoxOk 9
      ⟨326, 327, 32, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_4 :
    m9aab_07bbb_odBoxOk 9
      ⟨327, 328, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_5 :
    m9aab_07bbb_odBoxOk 9
      ⟨328, 329, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_6 :
    m9aab_07bbb_odBoxOk 9
      ⟨329, 330, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_7 :
    m9aab_07bbb_odBoxOk 9
      ⟨330, 331, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_8 :
    m9aab_07bbb_odBoxOk 9
      ⟨662, 663, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_9 :
    m9aab_07bbb_odBoxOk 9
      ⟨663, 664, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_10 :
    m9aab_07bbb_odBoxOk 9
      ⟨664, 665, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_11 :
    m9aab_07bbb_odBoxOk 9
      ⟨665, 666, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_12 :
    m9aab_07bbb_odBoxOk 9
      ⟨666, 667, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_13 :
    m9aab_07bbb_odBoxOk 9
      ⟨667, 668, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_14 :
    m9aab_07bbb_odBoxOk 9
      ⟨668, 669, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_15 :
    m9aab_07bbb_odBoxOk 9
      ⟨669, 670, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_16 :
    m9aab_07bbb_odBoxOk 9
      ⟨670, 671, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_17 :
    m9aab_07bbb_odBoxOk 9
      ⟨671, 673, 64, 38, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_18 :
    m9aab_07bbb_odBoxOk 9
      ⟨673, 675, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_19 :
    m9aab_07bbb_odBoxOk 9
      ⟨675, 677, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_20 :
    m9aab_07bbb_odBoxOk 9
      ⟨677, 679, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_21 :
    m9aab_07bbb_odBoxOk 9
      ⟨679, 681, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_22 :
    m9aab_07bbb_odBoxOk 9
      ⟨681, 685, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_23 :
    m9aab_07bbb_odBoxOk 9
      ⟨685, 689, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_24 :
    m9aab_07bbb_odBoxOk 9
      ⟨689, 693, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_25 :
    m9aab_07bbb_odBoxOk 9
      ⟨693, 697, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_26 :
    m9aab_07bbb_odBoxOk 9
      ⟨697, 701, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_27 :
    m9aab_07bbb_odBoxOk 9
      ⟨701, 705, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_28 :
    m9aab_07bbb_odBoxOk 9
      ⟨705, 713, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_29 :
    m9aab_07bbb_odBoxOk 9
      ⟨713, 721, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_30 :
    m9aab_07bbb_odBoxOk 9
      ⟨721, 729, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_31 :
    m9aab_07bbb_odBoxOk 9
      ⟨729, 737, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_32 :
    m9aab_07bbb_odBoxOk 9
      ⟨737, 745, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_33 :
    m9aab_07bbb_odBoxOk 9
      ⟨745, 753, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_34 :
    m9aab_07bbb_odBoxOk 9
      ⟨753, 761, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_35 :
    m9aab_07bbb_odBoxOk 9
      ⟨761, 769, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_36 :
    m9aab_07bbb_odBoxOk 9
      ⟨769, 785, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_37 :
    m9aab_07bbb_odBoxOk 9
      ⟨785, 801, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_38 :
    m9aab_07bbb_odBoxOk 9
      ⟨801, 817, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_39 :
    m9aab_07bbb_odBoxOk 9
      ⟨817, 833, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_40 :
    m9aab_07bbb_odBoxOk 9
      ⟨833, 849, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_41 :
    m9aab_07bbb_odBoxOk 9
      ⟨849, 865, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_42 :
    m9aab_07bbb_odBoxOk 9
      ⟨865, 881, 64, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_43 :
    m9aab_07bbb_odBoxOk 9
      ⟨881, 897, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_44 :
    m9aab_07bbb_odBoxOk 9
      ⟨897, 913, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_45 :
    m9aab_07bbb_odBoxOk 9
      ⟨913, 929, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_46 :
    m9aab_07bbb_odBoxOk 9
      ⟨929, 945, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_47 :
    m9aab_07bbb_odBoxOk 9
      ⟨945, 977, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_48 :
    m9aab_07bbb_odBoxOk 9
      ⟨977, 1009, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_49 :
    m9aab_07bbb_odBoxOk 9
      ⟨1009, 1041, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_50 :
    m9aab_07bbb_odBoxOk 9
      ⟨1041, 1073, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_51 :
    m9aab_07bbb_odBoxOk 9
      ⟨1073, 1105, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_52 :
    m9aab_07bbb_odBoxOk 9
      ⟨1105, 1137, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_53 :
    m9aab_07bbb_odBoxOk 9
      ⟨1137, 1169, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_54 :
    m9aab_07bbb_odBoxOk 9
      ⟨1169, 1201, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_55 :
    m9aab_07bbb_odBoxOk 9
      ⟨1201, 1233, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_56 :
    m9aab_07bbb_odBoxOk 9
      ⟨1233, 1265, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_57 :
    m9aab_07bbb_odBoxOk 9
      ⟨1265, 1297, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_58 :
    m9aab_07bbb_odBoxOk 9
      ⟨1297, 1329, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_59 :
    m9aab_07bbb_odBoxOk 9
      ⟨1329, 1361, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_60 :
    m9aab_07bbb_odBoxOk 9
      ⟨1361, 1393, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_61 :
    m9aab_07bbb_odBoxOk 9
      ⟨1393, 1457, 64, 27, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_62 :
    m9aab_07bbb_odBoxOk 9
      ⟨1457, 1521, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_63 :
    m9aab_07bbb_odBoxOk 9
      ⟨1521, 1585, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_64 :
    m9aab_07bbb_odBoxOk 9
      ⟨1585, 1649, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_65 :
    m9aab_07bbb_odBoxOk 9
      ⟨1649, 1713, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_66 :
    m9aab_07bbb_odBoxOk 9
      ⟨1713, 1777, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_67 :
    m9aab_07bbb_odBoxOk 9
      ⟨1777, 1841, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_68 :
    m9aab_07bbb_odBoxOk 9
      ⟨1841, 1905, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_69 :
    m9aab_07bbb_odBoxOk 9
      ⟨1905, 1969, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_70 :
    m9aab_07bbb_odBoxOk 9
      ⟨1969, 2033, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_71 :
    m9aab_07bbb_odBoxOk 9
      ⟨2033, 2097, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_72 :
    m9aab_07bbb_odBoxOk 9
      ⟨2097, 2225, 64, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_73 :
    m9aab_07bbb_odBoxOk 9
      ⟨2225, 2353, 64, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_74 :
    m9aab_07bbb_odBoxOk 9
      ⟨2353, 2481, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_75 :
    m9aab_07bbb_odBoxOk 9
      ⟨2481, 2609, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_76 :
    m9aab_07bbb_odBoxOk 9
      ⟨2609, 2737, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_77 :
    m9aab_07bbb_odBoxOk 9
      ⟨2737, 2865, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od9_78 :
    m9aab_07bbb_odBoxOk 9
      ⟨2865, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m9aab_07bbb_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_pPos m9aab_07bbb_pNeg m9aab_07bbb_pPosCol m9aab_07bbb_pNegCol
      16536 16544 43895 43920 32000 9
      48 1 10 1 m9aab_07bbb_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od9_78 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
