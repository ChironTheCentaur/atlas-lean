/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07baCore

/-!
# Mixed Odd Chunk 9 for `[0.517525,0.517613]x[1.39775,1.398]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `b6sh_07ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sh_07ba_od9_0 :
    b6sh_07ba_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_1 :
    b6sh_07ba_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_2 :
    b6sh_07ba_odBoxOk 9
      ⟨81, 82, 8, 38, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_3 :
    b6sh_07ba_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_4 :
    b6sh_07ba_odBoxOk 9
      ⟨165, 166, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_5 :
    b6sh_07ba_odBoxOk 9
      ⟨166, 167, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_6 :
    b6sh_07ba_odBoxOk 9
      ⟨167, 168, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_7 :
    b6sh_07ba_odBoxOk 9
      ⟨336, 337, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_8 :
    b6sh_07ba_odBoxOk 9
      ⟨337, 338, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_9 :
    b6sh_07ba_odBoxOk 9
      ⟨338, 339, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_10 :
    b6sh_07ba_odBoxOk 9
      ⟨339, 340, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_11 :
    b6sh_07ba_odBoxOk 9
      ⟨680, 681, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_12 :
    b6sh_07ba_odBoxOk 9
      ⟨681, 682, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_13 :
    b6sh_07ba_odBoxOk 9
      ⟨682, 683, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_14 :
    b6sh_07ba_odBoxOk 9
      ⟨1366, 1367, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_15 :
    b6sh_07ba_odBoxOk 9
      ⟨1367, 1368, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_16 :
    b6sh_07ba_odBoxOk 9
      ⟨1368, 1369, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_17 :
    b6sh_07ba_odBoxOk 9
      ⟨1369, 1371, 128, 38, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_18 :
    b6sh_07ba_odBoxOk 9
      ⟨1371, 1373, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_19 :
    b6sh_07ba_odBoxOk 9
      ⟨1373, 1375, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_20 :
    b6sh_07ba_odBoxOk 9
      ⟨1375, 1379, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_21 :
    b6sh_07ba_odBoxOk 9
      ⟨1379, 1383, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_22 :
    b6sh_07ba_odBoxOk 9
      ⟨1383, 1387, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_23 :
    b6sh_07ba_odBoxOk 9
      ⟨1387, 1395, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_24 :
    b6sh_07ba_odBoxOk 9
      ⟨1395, 1403, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_25 :
    b6sh_07ba_odBoxOk 9
      ⟨1403, 1411, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_26 :
    b6sh_07ba_odBoxOk 9
      ⟨1411, 1419, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_27 :
    b6sh_07ba_odBoxOk 9
      ⟨1419, 1435, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_28 :
    b6sh_07ba_odBoxOk 9
      ⟨1435, 1451, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_29 :
    b6sh_07ba_odBoxOk 9
      ⟨1451, 1467, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_30 :
    b6sh_07ba_odBoxOk 9
      ⟨1467, 1483, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_31 :
    b6sh_07ba_odBoxOk 9
      ⟨1483, 1499, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_32 :
    b6sh_07ba_odBoxOk 9
      ⟨1499, 1531, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_33 :
    b6sh_07ba_odBoxOk 9
      ⟨1531, 1563, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_34 :
    b6sh_07ba_odBoxOk 9
      ⟨1563, 1595, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_35 :
    b6sh_07ba_odBoxOk 9
      ⟨1595, 1627, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_36 :
    b6sh_07ba_odBoxOk 9
      ⟨1627, 1659, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_37 :
    b6sh_07ba_odBoxOk 9
      ⟨1659, 1691, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_38 :
    b6sh_07ba_odBoxOk 9
      ⟨1691, 1723, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_39 :
    b6sh_07ba_odBoxOk 9
      ⟨1723, 1755, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_40 :
    b6sh_07ba_odBoxOk 9
      ⟨1755, 1787, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_41 :
    b6sh_07ba_odBoxOk 9
      ⟨1787, 1851, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_42 :
    b6sh_07ba_odBoxOk 9
      ⟨1851, 1915, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_43 :
    b6sh_07ba_odBoxOk 9
      ⟨1915, 1979, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_44 :
    b6sh_07ba_odBoxOk 9
      ⟨1979, 2043, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_45 :
    b6sh_07ba_odBoxOk 9
      ⟨2043, 2107, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_46 :
    b6sh_07ba_odBoxOk 9
      ⟨2107, 2171, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_47 :
    b6sh_07ba_odBoxOk 9
      ⟨2171, 2235, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_48 :
    b6sh_07ba_odBoxOk 9
      ⟨2235, 2299, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_49 :
    b6sh_07ba_odBoxOk 9
      ⟨2299, 2363, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_50 :
    b6sh_07ba_odBoxOk 9
      ⟨2363, 2427, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_51 :
    b6sh_07ba_odBoxOk 9
      ⟨2427, 2491, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_52 :
    b6sh_07ba_odBoxOk 9
      ⟨2491, 2555, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_53 :
    b6sh_07ba_odBoxOk 9
      ⟨2555, 2619, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_54 :
    b6sh_07ba_odBoxOk 9
      ⟨2619, 2683, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_55 :
    b6sh_07ba_odBoxOk 9
      ⟨2683, 2811, 128, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_56 :
    b6sh_07ba_odBoxOk 9
      ⟨2811, 2939, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_57 :
    b6sh_07ba_odBoxOk 9
      ⟨2939, 3067, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_58 :
    b6sh_07ba_odBoxOk 9
      ⟨3067, 3195, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_59 :
    b6sh_07ba_odBoxOk 9
      ⟨3195, 3323, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_60 :
    b6sh_07ba_odBoxOk 9
      ⟨3323, 3451, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_61 :
    b6sh_07ba_odBoxOk 9
      ⟨3451, 3579, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_62 :
    b6sh_07ba_odBoxOk 9
      ⟨3579, 3707, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_63 :
    b6sh_07ba_odBoxOk 9
      ⟨3707, 3835, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_64 :
    b6sh_07ba_odBoxOk 9
      ⟨3835, 3963, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_65 :
    b6sh_07ba_odBoxOk 9
      ⟨3963, 4091, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_66 :
    b6sh_07ba_odBoxOk 9
      ⟨4091, 4219, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_67 :
    b6sh_07ba_odBoxOk 9
      ⟨4219, 4347, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_68 :
    b6sh_07ba_odBoxOk 9
      ⟨4347, 4475, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_69 :
    b6sh_07ba_odBoxOk 9
      ⟨4475, 4603, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_70 :
    b6sh_07ba_odBoxOk 9
      ⟨4603, 4859, 128, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_71 :
    b6sh_07ba_odBoxOk 9
      ⟨4859, 5115, 128, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_72 :
    b6sh_07ba_odBoxOk 9
      ⟨5115, 5371, 128, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_73 :
    b6sh_07ba_odBoxOk 9
      ⟨5371, 5627, 128, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_74 :
    b6sh_07ba_odBoxOk 9
      ⟨5627, 5883, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07ba_od9_75 :
    b6sh_07ba_odBoxOk 9
      ⟨5883, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6sh_07ba_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07ba_pPos b6sh_07ba_pNeg b6sh_07ba_pPosCol b6sh_07ba_pNegCol
      41402 41409 111820 111840 80000 9
      48 1 10 1 b6sh_07ba_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07ba_od9_75 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
