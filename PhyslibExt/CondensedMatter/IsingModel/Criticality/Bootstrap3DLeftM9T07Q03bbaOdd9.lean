/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07Q03bbaCore

/-!
# Mixed Odd Chunk 9 for `[0.51675,0.517]x[1.398,1.39825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9t07q_03bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07q_03bba_od9_0 :
    m9t07q_03bba_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_1 :
    m9t07q_03bba_odBoxOk 9
      ⟨161, 163, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_2 :
    m9t07q_03bba_odBoxOk 9
      ⟨163, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_3 :
    m9t07q_03bba_odBoxOk 9
      ⟨165, 166, 16, 38, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_4 :
    m9t07q_03bba_odBoxOk 9
      ⟨166, 167, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_5 :
    m9t07q_03bba_odBoxOk 9
      ⟨167, 168, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_6 :
    m9t07q_03bba_odBoxOk 9
      ⟨168, 169, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_7 :
    m9t07q_03bba_odBoxOk 9
      ⟨338, 339, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_8 :
    m9t07q_03bba_odBoxOk 9
      ⟨339, 340, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_9 :
    m9t07q_03bba_odBoxOk 9
      ⟨340, 341, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_10 :
    m9t07q_03bba_odBoxOk 9
      ⟨341, 342, 32, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_11 :
    m9t07q_03bba_odBoxOk 9
      ⟨684, 685, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_12 :
    m9t07q_03bba_odBoxOk 9
      ⟨685, 686, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_13 :
    m9t07q_03bba_odBoxOk 9
      ⟨1372, 1373, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_14 :
    m9t07q_03bba_odBoxOk 9
      ⟨1373, 1375, 128, 38, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_15 :
    m9t07q_03bba_odBoxOk 9
      ⟨1375, 1377, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_16 :
    m9t07q_03bba_odBoxOk 9
      ⟨1377, 1379, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_17 :
    m9t07q_03bba_odBoxOk 9
      ⟨1379, 1383, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_18 :
    m9t07q_03bba_odBoxOk 9
      ⟨1383, 1387, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_19 :
    m9t07q_03bba_odBoxOk 9
      ⟨1387, 1395, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_20 :
    m9t07q_03bba_odBoxOk 9
      ⟨1395, 1403, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_21 :
    m9t07q_03bba_odBoxOk 9
      ⟨1403, 1411, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_22 :
    m9t07q_03bba_odBoxOk 9
      ⟨1411, 1427, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_23 :
    m9t07q_03bba_odBoxOk 9
      ⟨1427, 1443, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_24 :
    m9t07q_03bba_odBoxOk 9
      ⟨1443, 1459, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_25 :
    m9t07q_03bba_odBoxOk 9
      ⟨1459, 1475, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_26 :
    m9t07q_03bba_odBoxOk 9
      ⟨1475, 1491, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_27 :
    m9t07q_03bba_odBoxOk 9
      ⟨1491, 1523, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_28 :
    m9t07q_03bba_odBoxOk 9
      ⟨1523, 1555, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_29 :
    m9t07q_03bba_odBoxOk 9
      ⟨1555, 1587, 128, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_30 :
    m9t07q_03bba_odBoxOk 9
      ⟨1587, 1619, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_31 :
    m9t07q_03bba_odBoxOk 9
      ⟨1619, 1651, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_32 :
    m9t07q_03bba_odBoxOk 9
      ⟨1651, 1683, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_33 :
    m9t07q_03bba_odBoxOk 9
      ⟨1683, 1715, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_34 :
    m9t07q_03bba_odBoxOk 9
      ⟨1715, 1747, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_35 :
    m9t07q_03bba_odBoxOk 9
      ⟨1747, 1811, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_36 :
    m9t07q_03bba_odBoxOk 9
      ⟨1811, 1875, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_37 :
    m9t07q_03bba_odBoxOk 9
      ⟨1875, 1939, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_38 :
    m9t07q_03bba_odBoxOk 9
      ⟨1939, 2003, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_39 :
    m9t07q_03bba_odBoxOk 9
      ⟨2003, 2067, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_40 :
    m9t07q_03bba_odBoxOk 9
      ⟨2067, 2131, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_41 :
    m9t07q_03bba_odBoxOk 9
      ⟨2131, 2195, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_42 :
    m9t07q_03bba_odBoxOk 9
      ⟨2195, 2259, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_43 :
    m9t07q_03bba_odBoxOk 9
      ⟨2259, 2323, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_44 :
    m9t07q_03bba_odBoxOk 9
      ⟨2323, 2387, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_45 :
    m9t07q_03bba_odBoxOk 9
      ⟨2387, 2451, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_46 :
    m9t07q_03bba_odBoxOk 9
      ⟨2451, 2515, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_47 :
    m9t07q_03bba_odBoxOk 9
      ⟨2515, 2579, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_48 :
    m9t07q_03bba_odBoxOk 9
      ⟨2579, 2643, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_49 :
    m9t07q_03bba_odBoxOk 9
      ⟨2643, 2707, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_50 :
    m9t07q_03bba_odBoxOk 9
      ⟨2707, 2835, 128, 27, 11, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_51 :
    m9t07q_03bba_odBoxOk 9
      ⟨2835, 2963, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_52 :
    m9t07q_03bba_odBoxOk 9
      ⟨2963, 3091, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_53 :
    m9t07q_03bba_odBoxOk 9
      ⟨3091, 3219, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_54 :
    m9t07q_03bba_odBoxOk 9
      ⟨3219, 3347, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_55 :
    m9t07q_03bba_odBoxOk 9
      ⟨3347, 3475, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_56 :
    m9t07q_03bba_odBoxOk 9
      ⟨3475, 3603, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_57 :
    m9t07q_03bba_odBoxOk 9
      ⟨3603, 3731, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_58 :
    m9t07q_03bba_odBoxOk 9
      ⟨3731, 3859, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_59 :
    m9t07q_03bba_odBoxOk 9
      ⟨3859, 3987, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_60 :
    m9t07q_03bba_odBoxOk 9
      ⟨3987, 4115, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_61 :
    m9t07q_03bba_odBoxOk 9
      ⟨4115, 4243, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_62 :
    m9t07q_03bba_odBoxOk 9
      ⟨4243, 4371, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_63 :
    m9t07q_03bba_odBoxOk 9
      ⟨4371, 4499, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_64 :
    m9t07q_03bba_odBoxOk 9
      ⟨4499, 4627, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_65 :
    m9t07q_03bba_odBoxOk 9
      ⟨4627, 4755, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_66 :
    m9t07q_03bba_odBoxOk 9
      ⟨4755, 5011, 128, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_67 :
    m9t07q_03bba_odBoxOk 9
      ⟨5011, 5267, 128, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_68 :
    m9t07q_03bba_odBoxOk 9
      ⟨5267, 5523, 128, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_69 :
    m9t07q_03bba_odBoxOk 9
      ⟨5523, 5779, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_70 :
    m9t07q_03bba_odBoxOk 9
      ⟨11558, 11923, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od9_71 :
    m9t07q_03bba_odBoxOk 9
      ⟨11923, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07q_03bba_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bba_pPos m9t07q_03bba_pNeg m9t07q_03bba_pPosCol m9t07q_03bba_pNegCol
      2067 2068 5592 5593 4000 9
      48 1 10 1 m9t07q_03bba_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od9_71 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
