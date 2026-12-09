/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiB02aCore

/-!
# Mixed Odd Chunk 9 for `[0.512,0.5135]x[1.37625,1.378125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m7bbhb_02a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbhb_02a_od9_0 :
    m7bbhb_02a_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_1 :
    m7bbhb_02a_odBoxOk 9
      ⟨161, 162, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_2 :
    m7bbhb_02a_odBoxOk 9
      ⟨162, 163, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_3 :
    m7bbhb_02a_odBoxOk 9
      ⟨163, 164, 16, 38, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_4 :
    m7bbhb_02a_odBoxOk 9
      ⟨328, 329, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_5 :
    m7bbhb_02a_odBoxOk 9
      ⟨329, 330, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_6 :
    m7bbhb_02a_odBoxOk 9
      ⟨330, 331, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_7 :
    m7bbhb_02a_odBoxOk 9
      ⟨331, 332, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_8 :
    m7bbhb_02a_odBoxOk 9
      ⟨332, 333, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_9 :
    m7bbhb_02a_odBoxOk 9
      ⟨333, 334, 32, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_10 :
    m7bbhb_02a_odBoxOk 9
      ⟨334, 335, 32, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_11 :
    m7bbhb_02a_odBoxOk 9
      ⟨335, 336, 32, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_12 :
    m7bbhb_02a_odBoxOk 9
      ⟨336, 337, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_13 :
    m7bbhb_02a_odBoxOk 9
      ⟨337, 338, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_14 :
    m7bbhb_02a_odBoxOk 9
      ⟨338, 339, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_15 :
    m7bbhb_02a_odBoxOk 9
      ⟨339, 340, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_16 :
    m7bbhb_02a_odBoxOk 9
      ⟨340, 341, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_17 :
    m7bbhb_02a_odBoxOk 9
      ⟨341, 343, 32, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_18 :
    m7bbhb_02a_odBoxOk 9
      ⟨343, 345, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_19 :
    m7bbhb_02a_odBoxOk 9
      ⟨345, 347, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_20 :
    m7bbhb_02a_odBoxOk 9
      ⟨347, 349, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_21 :
    m7bbhb_02a_odBoxOk 9
      ⟨349, 351, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_22 :
    m7bbhb_02a_odBoxOk 9
      ⟨351, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_23 :
    m7bbhb_02a_odBoxOk 9
      ⟨353, 357, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_24 :
    m7bbhb_02a_odBoxOk 9
      ⟨357, 361, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_25 :
    m7bbhb_02a_odBoxOk 9
      ⟨361, 365, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_26 :
    m7bbhb_02a_odBoxOk 9
      ⟨365, 369, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_27 :
    m7bbhb_02a_odBoxOk 9
      ⟨369, 373, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_28 :
    m7bbhb_02a_odBoxOk 9
      ⟨373, 377, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_29 :
    m7bbhb_02a_odBoxOk 9
      ⟨377, 381, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_30 :
    m7bbhb_02a_odBoxOk 9
      ⟨381, 389, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_31 :
    m7bbhb_02a_odBoxOk 9
      ⟨389, 397, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_32 :
    m7bbhb_02a_odBoxOk 9
      ⟨397, 405, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_33 :
    m7bbhb_02a_odBoxOk 9
      ⟨405, 413, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_34 :
    m7bbhb_02a_odBoxOk 9
      ⟨413, 421, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_35 :
    m7bbhb_02a_odBoxOk 9
      ⟨421, 429, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_36 :
    m7bbhb_02a_odBoxOk 9
      ⟨429, 437, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_37 :
    m7bbhb_02a_odBoxOk 9
      ⟨437, 445, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_38 :
    m7bbhb_02a_odBoxOk 9
      ⟨445, 453, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_39 :
    m7bbhb_02a_odBoxOk 9
      ⟨453, 469, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_40 :
    m7bbhb_02a_odBoxOk 9
      ⟨469, 485, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_41 :
    m7bbhb_02a_odBoxOk 9
      ⟨485, 501, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_42 :
    m7bbhb_02a_odBoxOk 9
      ⟨501, 517, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_43 :
    m7bbhb_02a_odBoxOk 9
      ⟨517, 533, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_44 :
    m7bbhb_02a_odBoxOk 9
      ⟨533, 549, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_45 :
    m7bbhb_02a_odBoxOk 9
      ⟨549, 565, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_46 :
    m7bbhb_02a_odBoxOk 9
      ⟨565, 581, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_47 :
    m7bbhb_02a_odBoxOk 9
      ⟨581, 597, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_48 :
    m7bbhb_02a_odBoxOk 9
      ⟨597, 613, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_49 :
    m7bbhb_02a_odBoxOk 9
      ⟨613, 629, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_50 :
    m7bbhb_02a_odBoxOk 9
      ⟨629, 661, 32, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_51 :
    m7bbhb_02a_odBoxOk 9
      ⟨661, 693, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_52 :
    m7bbhb_02a_odBoxOk 9
      ⟨693, 725, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_53 :
    m7bbhb_02a_odBoxOk 9
      ⟨725, 757, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_54 :
    m7bbhb_02a_odBoxOk 9
      ⟨757, 789, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_55 :
    m7bbhb_02a_odBoxOk 9
      ⟨789, 821, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_56 :
    m7bbhb_02a_odBoxOk 9
      ⟨821, 853, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_57 :
    m7bbhb_02a_odBoxOk 9
      ⟨853, 885, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_58 :
    m7bbhb_02a_odBoxOk 9
      ⟨885, 917, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_59 :
    m7bbhb_02a_odBoxOk 9
      ⟨917, 949, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_60 :
    m7bbhb_02a_odBoxOk 9
      ⟨949, 981, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_61 :
    m7bbhb_02a_odBoxOk 9
      ⟨981, 1045, 32, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_62 :
    m7bbhb_02a_odBoxOk 9
      ⟨1045, 1109, 32, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_63 :
    m7bbhb_02a_odBoxOk 9
      ⟨1109, 1173, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_64 :
    m7bbhb_02a_odBoxOk 9
      ⟨1173, 1237, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_65 :
    m7bbhb_02a_odBoxOk 9
      ⟨1237, 1301, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_66 :
    m7bbhb_02a_odBoxOk 9
      ⟨1301, 1365, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_67 :
    m7bbhb_02a_odBoxOk 9
      ⟨1365, 1429, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od9_68 :
    m7bbhb_02a_odBoxOk 9
      ⟨1429, 1536, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m7bbhb_02a_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02a_pPos m7bbhb_02a_pNeg m7bbhb_02a_pPosCol m7bbhb_02a_pNegCol
      4096 4108 11010 11025 8000 9
      48 1 10 1 m7bbhb_02a_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od9_68 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
