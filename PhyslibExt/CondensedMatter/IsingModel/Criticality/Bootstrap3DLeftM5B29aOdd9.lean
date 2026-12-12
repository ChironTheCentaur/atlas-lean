/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B29aCore

/-!
# Mixed Odd Chunk 9 for `[0.5105,0.512]x[1.295,1.2975]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m5b_29a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_29a_od9_0 :
    m5b_29a_odBoxOk 9
      ⟨160, 161, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_1 :
    m5b_29a_odBoxOk 9
      ⟨161, 162, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_2 :
    m5b_29a_odBoxOk 9
      ⟨162, 163, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_3 :
    m5b_29a_odBoxOk 9
      ⟨163, 164, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_4 :
    m5b_29a_odBoxOk 9
      ⟨164, 165, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_5 :
    m5b_29a_odBoxOk 9
      ⟨165, 166, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_6 :
    m5b_29a_odBoxOk 9
      ⟨166, 167, 16, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_7 :
    m5b_29a_odBoxOk 9
      ⟨167, 168, 16, 38, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_8 :
    m5b_29a_odBoxOk 9
      ⟨336, 337, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_9 :
    m5b_29a_odBoxOk 9
      ⟨337, 338, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_10 :
    m5b_29a_odBoxOk 9
      ⟨338, 339, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_11 :
    m5b_29a_odBoxOk 9
      ⟨339, 341, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_12 :
    m5b_29a_odBoxOk 9
      ⟨341, 343, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_13 :
    m5b_29a_odBoxOk 9
      ⟨343, 345, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_14 :
    m5b_29a_odBoxOk 9
      ⟨345, 347, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_15 :
    m5b_29a_odBoxOk 9
      ⟨347, 349, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_16 :
    m5b_29a_odBoxOk 9
      ⟨349, 351, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_17 :
    m5b_29a_odBoxOk 9
      ⟨351, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_18 :
    m5b_29a_odBoxOk 9
      ⟨353, 355, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_19 :
    m5b_29a_odBoxOk 9
      ⟨355, 357, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_20 :
    m5b_29a_odBoxOk 9
      ⟨357, 361, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_21 :
    m5b_29a_odBoxOk 9
      ⟨361, 365, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_22 :
    m5b_29a_odBoxOk 9
      ⟨365, 369, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_23 :
    m5b_29a_odBoxOk 9
      ⟨369, 373, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_24 :
    m5b_29a_odBoxOk 9
      ⟨373, 377, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_25 :
    m5b_29a_odBoxOk 9
      ⟨377, 381, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_26 :
    m5b_29a_odBoxOk 9
      ⟨381, 385, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_27 :
    m5b_29a_odBoxOk 9
      ⟨385, 389, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_28 :
    m5b_29a_odBoxOk 9
      ⟨389, 397, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_29 :
    m5b_29a_odBoxOk 9
      ⟨397, 405, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_30 :
    m5b_29a_odBoxOk 9
      ⟨405, 413, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_31 :
    m5b_29a_odBoxOk 9
      ⟨413, 421, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_32 :
    m5b_29a_odBoxOk 9
      ⟨421, 429, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_33 :
    m5b_29a_odBoxOk 9
      ⟨429, 437, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_34 :
    m5b_29a_odBoxOk 9
      ⟨437, 445, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_35 :
    m5b_29a_odBoxOk 9
      ⟨445, 453, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_36 :
    m5b_29a_odBoxOk 9
      ⟨453, 461, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_37 :
    m5b_29a_odBoxOk 9
      ⟨461, 477, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_38 :
    m5b_29a_odBoxOk 9
      ⟨477, 493, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_39 :
    m5b_29a_odBoxOk 9
      ⟨493, 509, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_40 :
    m5b_29a_odBoxOk 9
      ⟨509, 525, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_41 :
    m5b_29a_odBoxOk 9
      ⟨525, 541, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_42 :
    m5b_29a_odBoxOk 9
      ⟨541, 557, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_43 :
    m5b_29a_odBoxOk 9
      ⟨557, 573, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_44 :
    m5b_29a_odBoxOk 9
      ⟨573, 589, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_45 :
    m5b_29a_odBoxOk 9
      ⟨589, 605, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_46 :
    m5b_29a_odBoxOk 9
      ⟨605, 621, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_47 :
    m5b_29a_odBoxOk 9
      ⟨621, 653, 32, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_48 :
    m5b_29a_odBoxOk 9
      ⟨653, 685, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_49 :
    m5b_29a_odBoxOk 9
      ⟨685, 717, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_50 :
    m5b_29a_odBoxOk 9
      ⟨717, 749, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_51 :
    m5b_29a_odBoxOk 9
      ⟨749, 781, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_52 :
    m5b_29a_odBoxOk 9
      ⟨781, 813, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_53 :
    m5b_29a_odBoxOk 9
      ⟨813, 845, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_54 :
    m5b_29a_odBoxOk 9
      ⟨845, 877, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_55 :
    m5b_29a_odBoxOk 9
      ⟨877, 909, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_56 :
    m5b_29a_odBoxOk 9
      ⟨909, 941, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_57 :
    m5b_29a_odBoxOk 9
      ⟨941, 1005, 32, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_58 :
    m5b_29a_odBoxOk 9
      ⟨1005, 1069, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_59 :
    m5b_29a_odBoxOk 9
      ⟨1069, 1133, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_60 :
    m5b_29a_odBoxOk 9
      ⟨1133, 1197, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_61 :
    m5b_29a_odBoxOk 9
      ⟨1197, 1261, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_62 :
    m5b_29a_odBoxOk 9
      ⟨1261, 1325, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_63 :
    m5b_29a_odBoxOk 9
      ⟨1325, 1389, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_64 :
    m5b_29a_odBoxOk 9
      ⟨1389, 1453, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od9_65 :
    m5b_29a_odBoxOk 9
      ⟨1453, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5b_29a_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_29a_pPos m5b_29a_pNeg m5b_29a_pPosCol m5b_29a_pNegCol
      1021 1024 2590 2595 2000 9
      48 1 10 1 m5b_29a_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_29a_od9_65 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
