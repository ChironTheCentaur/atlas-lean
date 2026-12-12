/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07Q03bbbbaCore

/-!
# Mixed Odd Chunk 9 for `[0.516875,0.517]x[1.39825,1.398375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9t07q_03bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07q_03bbbba_od9_0 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_1 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨161, 163, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_2 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨163, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_3 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨165, 166, 16, 38, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_4 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨166, 167, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_5 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨167, 168, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_6 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨168, 169, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_7 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨338, 339, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_8 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨339, 340, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_9 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨340, 341, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_10 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨682, 683, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_11 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨683, 684, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_12 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨684, 685, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_13 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨1370, 1371, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_14 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨1371, 1372, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_15 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨1372, 1373, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_16 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨1373, 1374, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_17 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨687, 688, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_18 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨688, 689, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_19 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨689, 691, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_20 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨691, 693, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_21 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨693, 697, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_22 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨697, 701, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_23 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨701, 705, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_24 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨705, 713, 64, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_25 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨713, 721, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_26 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨721, 729, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_27 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨729, 737, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_28 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨737, 745, 64, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_29 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨745, 761, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_30 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨761, 777, 64, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_31 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨777, 793, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_32 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨793, 809, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_33 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨809, 825, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_34 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨825, 841, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_35 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨841, 857, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_36 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨857, 873, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_37 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨873, 905, 64, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_38 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨905, 937, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_39 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨937, 969, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_40 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨969, 1001, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_41 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨1001, 1033, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_42 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨1033, 1065, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_43 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨1065, 1097, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_44 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨1097, 1129, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_45 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨1129, 1161, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_46 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨1161, 1193, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_47 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨1193, 1225, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_48 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨1225, 1257, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_49 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨1257, 1289, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_50 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨1289, 1321, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_51 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨1321, 1353, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_52 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨1353, 1417, 64, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_53 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨1417, 1481, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_54 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨1481, 1545, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_55 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨1545, 1609, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_56 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨1609, 1673, 64, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_57 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨1673, 1737, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_58 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨1737, 1801, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_59 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨1801, 1865, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_60 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨1865, 1929, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_61 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨1929, 1993, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_62 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨1993, 2057, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_63 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨2057, 2121, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_64 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨2121, 2185, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_65 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨2185, 2249, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_66 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨2249, 2313, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_67 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨2313, 2377, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_68 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨2377, 2505, 64, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_69 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨2505, 2633, 64, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_70 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨2633, 2761, 64, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_71 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨2761, 2889, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_72 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨5778, 5961, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od9_73 :
    m9t07q_03bbbba_odBoxOk 9
      ⟨5961, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07q_03bbbba_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bbbba_pPos m9t07q_03bbbba_pNeg m9t07q_03bbbba_pPosCol m9t07q_03bbbba_pNegCol
      4135 4136 11186 11187 8000 9
      48 1 10 1 m9t07q_03bbbba_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od9_73 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
