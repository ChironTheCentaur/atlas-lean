/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbbaCore

/-!
# Mixed Odd Chunk 9 for `[0.516875,0.517]x[1.39725,1.397375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9t07p_03bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07p_03bbbba_od9_0 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨160, 161, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_1 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨161, 163, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_2 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨163, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_3 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨165, 167, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_4 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨167, 168, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_5 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨168, 169, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_6 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨338, 339, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_7 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨339, 340, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_8 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨340, 341, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_9 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨341, 342, 32, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_10 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨684, 685, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_11 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨1370, 1371, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_12 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨1371, 1372, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_13 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨1372, 1373, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_14 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨1373, 1374, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_15 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨687, 688, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_16 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨688, 689, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_17 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨689, 691, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_18 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨691, 693, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_19 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨693, 697, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_20 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨697, 701, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_21 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨701, 705, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_22 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨705, 713, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_23 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨713, 721, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_24 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨721, 729, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_25 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨729, 737, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_26 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨737, 753, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_27 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨753, 769, 64, 37, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_28 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨769, 785, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_29 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨785, 801, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_30 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨801, 817, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_31 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨817, 833, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_32 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨833, 849, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_33 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨849, 881, 64, 35, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_34 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨881, 913, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_35 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨913, 945, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_36 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨945, 977, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_37 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨977, 1009, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_38 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨1009, 1041, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_39 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨1041, 1073, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_40 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨1073, 1105, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_41 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨1105, 1137, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_42 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨1137, 1169, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_43 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨1169, 1201, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_44 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨1201, 1233, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_45 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨1233, 1265, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_46 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨1265, 1297, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_47 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨1297, 1361, 64, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_48 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨1361, 1425, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_49 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨1425, 1489, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_50 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨1489, 1553, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_51 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨1553, 1617, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_52 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨1617, 1681, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_53 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨1681, 1745, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_54 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨1745, 1809, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_55 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨1809, 1873, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_56 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨1873, 1937, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_57 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨1937, 2001, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_58 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨2001, 2065, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_59 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨2065, 2129, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_60 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨2129, 2193, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_61 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨2193, 2257, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_62 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨2257, 2321, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_63 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨2321, 2449, 64, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_64 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨2449, 2577, 64, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_65 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨2577, 2705, 64, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_66 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨2705, 2833, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_67 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨5666, 5905, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od9_68 :
    m9t07p_03bbbba_odBoxOk 9
      ⟨5905, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07p_03bbbba_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbba_pPos m9t07p_03bbbba_pNeg m9t07p_03bbbba_pPosCol m9t07p_03bbbba_pNegCol
      4135 4136 11178 11179 8000 9
      48 1 10 1 m9t07p_03bbbba_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od9_68 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
