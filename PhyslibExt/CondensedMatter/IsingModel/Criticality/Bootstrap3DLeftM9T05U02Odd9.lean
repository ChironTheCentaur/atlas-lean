/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T05U02Core

/-!
# Mixed Odd Chunk 9 for `[0.5165,0.517]x[1.394,1.39425]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9t05u_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t05u_02_od9_0 :
    m9t05u_02_odBoxOk 9
      ⟨80, 81, 8, 38, 10, 4, true⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_1 :
    m9t05u_02_odBoxOk 9
      ⟨81, 82, 8, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_2 :
    m9t05u_02_odBoxOk 9
      ⟨82, 83, 8, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_3 :
    m9t05u_02_odBoxOk 9
      ⟨166, 167, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_4 :
    m9t05u_02_odBoxOk 9
      ⟨167, 168, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_5 :
    m9t05u_02_odBoxOk 9
      ⟨168, 169, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_6 :
    m9t05u_02_odBoxOk 9
      ⟨338, 339, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_7 :
    m9t05u_02_odBoxOk 9
      ⟨339, 340, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_8 :
    m9t05u_02_odBoxOk 9
      ⟨680, 681, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_9 :
    m9t05u_02_odBoxOk 9
      ⟨681, 682, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_10 :
    m9t05u_02_odBoxOk 9
      ⟨682, 683, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_11 :
    m9t05u_02_odBoxOk 9
      ⟨683, 684, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_12 :
    m9t05u_02_odBoxOk 9
      ⟨684, 685, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_13 :
    m9t05u_02_odBoxOk 9
      ⟨685, 686, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_14 :
    m9t05u_02_odBoxOk 9
      ⟨343, 344, 32, 38, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_15 :
    m9t05u_02_odBoxOk 9
      ⟨344, 345, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_16 :
    m9t05u_02_odBoxOk 9
      ⟨345, 347, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_17 :
    m9t05u_02_odBoxOk 9
      ⟨347, 349, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_18 :
    m9t05u_02_odBoxOk 9
      ⟨349, 351, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_19 :
    m9t05u_02_odBoxOk 9
      ⟨351, 355, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_20 :
    m9t05u_02_odBoxOk 9
      ⟨355, 359, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_21 :
    m9t05u_02_odBoxOk 9
      ⟨359, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_22 :
    m9t05u_02_odBoxOk 9
      ⟨363, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_23 :
    m9t05u_02_odBoxOk 9
      ⟨367, 375, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_24 :
    m9t05u_02_odBoxOk 9
      ⟨375, 383, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_25 :
    m9t05u_02_odBoxOk 9
      ⟨383, 391, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_26 :
    m9t05u_02_odBoxOk 9
      ⟨391, 399, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_27 :
    m9t05u_02_odBoxOk 9
      ⟨399, 407, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_28 :
    m9t05u_02_odBoxOk 9
      ⟨407, 423, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_29 :
    m9t05u_02_odBoxOk 9
      ⟨423, 439, 32, 35, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_30 :
    m9t05u_02_odBoxOk 9
      ⟨439, 455, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_31 :
    m9t05u_02_odBoxOk 9
      ⟨455, 471, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_32 :
    m9t05u_02_odBoxOk 9
      ⟨471, 487, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_33 :
    m9t05u_02_odBoxOk 9
      ⟨487, 503, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_34 :
    m9t05u_02_odBoxOk 9
      ⟨503, 519, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_35 :
    m9t05u_02_odBoxOk 9
      ⟨519, 535, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_36 :
    m9t05u_02_odBoxOk 9
      ⟨535, 551, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_37 :
    m9t05u_02_odBoxOk 9
      ⟨551, 583, 32, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_38 :
    m9t05u_02_odBoxOk 9
      ⟨583, 615, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_39 :
    m9t05u_02_odBoxOk 9
      ⟨615, 647, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_40 :
    m9t05u_02_odBoxOk 9
      ⟨647, 679, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_41 :
    m9t05u_02_odBoxOk 9
      ⟨679, 711, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_42 :
    m9t05u_02_odBoxOk 9
      ⟨711, 743, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_43 :
    m9t05u_02_odBoxOk 9
      ⟨743, 775, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_44 :
    m9t05u_02_odBoxOk 9
      ⟨775, 807, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_45 :
    m9t05u_02_odBoxOk 9
      ⟨807, 839, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_46 :
    m9t05u_02_odBoxOk 9
      ⟨839, 871, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_47 :
    m9t05u_02_odBoxOk 9
      ⟨871, 903, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_48 :
    m9t05u_02_odBoxOk 9
      ⟨903, 967, 32, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_49 :
    m9t05u_02_odBoxOk 9
      ⟨967, 1031, 32, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_50 :
    m9t05u_02_odBoxOk 9
      ⟨1031, 1095, 32, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_51 :
    m9t05u_02_odBoxOk 9
      ⟨1095, 1159, 32, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_52 :
    m9t05u_02_odBoxOk 9
      ⟨1159, 1223, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_53 :
    m9t05u_02_odBoxOk 9
      ⟨1223, 1287, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_54 :
    m9t05u_02_odBoxOk 9
      ⟨1287, 1351, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_55 :
    m9t05u_02_odBoxOk 9
      ⟨1351, 1415, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_56 :
    m9t05u_02_odBoxOk 9
      ⟨2830, 2951, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od9_57 :
    m9t05u_02_odBoxOk 9
      ⟨2951, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t05u_02_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_pPos m9t05u_02_pNeg m9t05u_02_pPosCol m9t05u_02_pNegCol
      2066 2068 5576 5577 4000 9
      48 1 10 1 m9t05u_02_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od9_57 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
