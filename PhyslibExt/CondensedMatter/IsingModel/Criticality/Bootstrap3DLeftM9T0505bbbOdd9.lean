/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0505bbbCore

/-!
# Mixed Odd Chunk 9 for `[0.51675,0.517]x[1.39275,1.393]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9t05_05bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t05_05bbb_od9_0 :
    m9t05_05bbb_odBoxOk 9
      ⟨80, 81, 8, 38, 10, 4, true⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_1 :
    m9t05_05bbb_odBoxOk 9
      ⟨81, 82, 8, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_2 :
    m9t05_05bbb_odBoxOk 9
      ⟨82, 83, 8, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_3 :
    m9t05_05bbb_odBoxOk 9
      ⟨166, 167, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_4 :
    m9t05_05bbb_odBoxOk 9
      ⟨167, 168, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_5 :
    m9t05_05bbb_odBoxOk 9
      ⟨168, 169, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_6 :
    m9t05_05bbb_odBoxOk 9
      ⟨338, 339, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_7 :
    m9t05_05bbb_odBoxOk 9
      ⟨339, 340, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_8 :
    m9t05_05bbb_odBoxOk 9
      ⟨340, 341, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_9 :
    m9t05_05bbb_odBoxOk 9
      ⟨682, 683, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_10 :
    m9t05_05bbb_odBoxOk 9
      ⟨683, 684, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_11 :
    m9t05_05bbb_odBoxOk 9
      ⟨684, 685, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_12 :
    m9t05_05bbb_odBoxOk 9
      ⟨685, 687, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_13 :
    m9t05_05bbb_odBoxOk 9
      ⟨687, 689, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_14 :
    m9t05_05bbb_odBoxOk 9
      ⟨689, 691, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_15 :
    m9t05_05bbb_odBoxOk 9
      ⟨691, 695, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_16 :
    m9t05_05bbb_odBoxOk 9
      ⟨695, 699, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_17 :
    m9t05_05bbb_odBoxOk 9
      ⟨699, 703, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_18 :
    m9t05_05bbb_odBoxOk 9
      ⟨703, 711, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_19 :
    m9t05_05bbb_odBoxOk 9
      ⟨711, 719, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_20 :
    m9t05_05bbb_odBoxOk 9
      ⟨719, 727, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_21 :
    m9t05_05bbb_odBoxOk 9
      ⟨727, 735, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_22 :
    m9t05_05bbb_odBoxOk 9
      ⟨735, 751, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_23 :
    m9t05_05bbb_odBoxOk 9
      ⟨751, 767, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_24 :
    m9t05_05bbb_odBoxOk 9
      ⟨767, 783, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_25 :
    m9t05_05bbb_odBoxOk 9
      ⟨783, 799, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_26 :
    m9t05_05bbb_odBoxOk 9
      ⟨799, 815, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_27 :
    m9t05_05bbb_odBoxOk 9
      ⟨815, 847, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_28 :
    m9t05_05bbb_odBoxOk 9
      ⟨847, 879, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_29 :
    m9t05_05bbb_odBoxOk 9
      ⟨879, 911, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_30 :
    m9t05_05bbb_odBoxOk 9
      ⟨911, 943, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_31 :
    m9t05_05bbb_odBoxOk 9
      ⟨943, 975, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_32 :
    m9t05_05bbb_odBoxOk 9
      ⟨975, 1007, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_33 :
    m9t05_05bbb_odBoxOk 9
      ⟨1007, 1039, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_34 :
    m9t05_05bbb_odBoxOk 9
      ⟨1039, 1071, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_35 :
    m9t05_05bbb_odBoxOk 9
      ⟨1071, 1103, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_36 :
    m9t05_05bbb_odBoxOk 9
      ⟨1103, 1167, 64, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_37 :
    m9t05_05bbb_odBoxOk 9
      ⟨1167, 1231, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_38 :
    m9t05_05bbb_odBoxOk 9
      ⟨1231, 1295, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_39 :
    m9t05_05bbb_odBoxOk 9
      ⟨1295, 1359, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_40 :
    m9t05_05bbb_odBoxOk 9
      ⟨1359, 1423, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_41 :
    m9t05_05bbb_odBoxOk 9
      ⟨1423, 1487, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_42 :
    m9t05_05bbb_odBoxOk 9
      ⟨1487, 1551, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_43 :
    m9t05_05bbb_odBoxOk 9
      ⟨1551, 1615, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_44 :
    m9t05_05bbb_odBoxOk 9
      ⟨1615, 1679, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_45 :
    m9t05_05bbb_odBoxOk 9
      ⟨1679, 1743, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_46 :
    m9t05_05bbb_odBoxOk 9
      ⟨1743, 1807, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_47 :
    m9t05_05bbb_odBoxOk 9
      ⟨1807, 1935, 64, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_48 :
    m9t05_05bbb_odBoxOk 9
      ⟨1935, 2063, 64, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_49 :
    m9t05_05bbb_odBoxOk 9
      ⟨2063, 2191, 64, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_50 :
    m9t05_05bbb_odBoxOk 9
      ⟨2191, 2319, 64, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_51 :
    m9t05_05bbb_odBoxOk 9
      ⟨2319, 2447, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_52 :
    m9t05_05bbb_odBoxOk 9
      ⟨2447, 2575, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_53 :
    m9t05_05bbb_odBoxOk 9
      ⟨2575, 2703, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_54 :
    m9t05_05bbb_odBoxOk 9
      ⟨2703, 2831, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_55 :
    m9t05_05bbb_odBoxOk 9
      ⟨5662, 5903, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od9_56 :
    m9t05_05bbb_odBoxOk 9
      ⟨5903, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t05_05bbb_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05bbb_pPos m9t05_05bbb_pNeg m9t05_05bbb_pPosCol m9t05_05bbb_pNegCol
      2067 2068 5571 5572 4000 9
      48 1 10 1 m9t05_05bbb_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od9_56 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
