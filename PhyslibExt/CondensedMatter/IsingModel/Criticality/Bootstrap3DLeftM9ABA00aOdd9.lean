/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA00aCore

/-!
# Mixed Odd Chunk 9 for `[0.515,0.5155]x[1.3725,1.374062]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9aba_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aba_00a_od9_0 :
    m9aba_00a_odBoxOk 9
      ⟨160, 161, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_1 :
    m9aba_00a_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_2 :
    m9aba_00a_odBoxOk 9
      ⟨162, 163, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_3 :
    m9aba_00a_odBoxOk 9
      ⟨163, 164, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_4 :
    m9aba_00a_odBoxOk 9
      ⟨164, 165, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_5 :
    m9aba_00a_odBoxOk 9
      ⟨330, 331, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_6 :
    m9aba_00a_odBoxOk 9
      ⟨331, 332, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_7 :
    m9aba_00a_odBoxOk 9
      ⟨332, 333, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_8 :
    m9aba_00a_odBoxOk 9
      ⟨333, 334, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_9 :
    m9aba_00a_odBoxOk 9
      ⟨334, 335, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_10 :
    m9aba_00a_odBoxOk 9
      ⟨335, 336, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_11 :
    m9aba_00a_odBoxOk 9
      ⟨336, 337, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_12 :
    m9aba_00a_odBoxOk 9
      ⟨337, 338, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_13 :
    m9aba_00a_odBoxOk 9
      ⟨338, 339, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_14 :
    m9aba_00a_odBoxOk 9
      ⟨339, 340, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_15 :
    m9aba_00a_odBoxOk 9
      ⟨340, 341, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_16 :
    m9aba_00a_odBoxOk 9
      ⟨341, 343, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_17 :
    m9aba_00a_odBoxOk 9
      ⟨343, 345, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_18 :
    m9aba_00a_odBoxOk 9
      ⟨345, 347, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_19 :
    m9aba_00a_odBoxOk 9
      ⟨347, 349, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_20 :
    m9aba_00a_odBoxOk 9
      ⟨349, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_21 :
    m9aba_00a_odBoxOk 9
      ⟨351, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_22 :
    m9aba_00a_odBoxOk 9
      ⟨353, 357, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_23 :
    m9aba_00a_odBoxOk 9
      ⟨357, 361, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_24 :
    m9aba_00a_odBoxOk 9
      ⟨361, 365, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_25 :
    m9aba_00a_odBoxOk 9
      ⟨365, 369, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_26 :
    m9aba_00a_odBoxOk 9
      ⟨369, 373, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_27 :
    m9aba_00a_odBoxOk 9
      ⟨373, 377, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_28 :
    m9aba_00a_odBoxOk 9
      ⟨377, 381, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_29 :
    m9aba_00a_odBoxOk 9
      ⟨381, 385, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_30 :
    m9aba_00a_odBoxOk 9
      ⟨385, 393, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_31 :
    m9aba_00a_odBoxOk 9
      ⟨393, 401, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_32 :
    m9aba_00a_odBoxOk 9
      ⟨401, 409, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_33 :
    m9aba_00a_odBoxOk 9
      ⟨409, 417, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_34 :
    m9aba_00a_odBoxOk 9
      ⟨417, 425, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_35 :
    m9aba_00a_odBoxOk 9
      ⟨425, 433, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_36 :
    m9aba_00a_odBoxOk 9
      ⟨433, 441, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_37 :
    m9aba_00a_odBoxOk 9
      ⟨441, 449, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_38 :
    m9aba_00a_odBoxOk 9
      ⟨449, 457, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_39 :
    m9aba_00a_odBoxOk 9
      ⟨457, 465, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_40 :
    m9aba_00a_odBoxOk 9
      ⟨465, 473, 32, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_41 :
    m9aba_00a_odBoxOk 9
      ⟨473, 481, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_42 :
    m9aba_00a_odBoxOk 9
      ⟨481, 497, 32, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_43 :
    m9aba_00a_odBoxOk 9
      ⟨497, 513, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_44 :
    m9aba_00a_odBoxOk 9
      ⟨513, 529, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_45 :
    m9aba_00a_odBoxOk 9
      ⟨529, 545, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_46 :
    m9aba_00a_odBoxOk 9
      ⟨545, 561, 32, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_47 :
    m9aba_00a_odBoxOk 9
      ⟨561, 577, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_48 :
    m9aba_00a_odBoxOk 9
      ⟨577, 593, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_49 :
    m9aba_00a_odBoxOk 9
      ⟨593, 609, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_50 :
    m9aba_00a_odBoxOk 9
      ⟨609, 625, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_51 :
    m9aba_00a_odBoxOk 9
      ⟨625, 641, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_52 :
    m9aba_00a_odBoxOk 9
      ⟨641, 657, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_53 :
    m9aba_00a_odBoxOk 9
      ⟨657, 673, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_54 :
    m9aba_00a_odBoxOk 9
      ⟨673, 689, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_55 :
    m9aba_00a_odBoxOk 9
      ⟨689, 705, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_56 :
    m9aba_00a_odBoxOk 9
      ⟨705, 721, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_57 :
    m9aba_00a_odBoxOk 9
      ⟨721, 737, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_58 :
    m9aba_00a_odBoxOk 9
      ⟨737, 753, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_59 :
    m9aba_00a_odBoxOk 9
      ⟨753, 785, 32, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_60 :
    m9aba_00a_odBoxOk 9
      ⟨785, 817, 32, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_61 :
    m9aba_00a_odBoxOk 9
      ⟨817, 849, 32, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_62 :
    m9aba_00a_odBoxOk 9
      ⟨849, 881, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_63 :
    m9aba_00a_odBoxOk 9
      ⟨881, 913, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_64 :
    m9aba_00a_odBoxOk 9
      ⟨913, 945, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_65 :
    m9aba_00a_odBoxOk 9
      ⟨945, 977, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_66 :
    m9aba_00a_odBoxOk 9
      ⟨977, 1009, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_67 :
    m9aba_00a_odBoxOk 9
      ⟨1009, 1041, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_68 :
    m9aba_00a_odBoxOk 9
      ⟨1041, 1073, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_69 :
    m9aba_00a_odBoxOk 9
      ⟨1073, 1105, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_70 :
    m9aba_00a_odBoxOk 9
      ⟨1105, 1137, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_71 :
    m9aba_00a_odBoxOk 9
      ⟨1137, 1201, 32, 13, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_72 :
    m9aba_00a_odBoxOk 9
      ⟨1201, 1265, 32, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_73 :
    m9aba_00a_odBoxOk 9
      ⟨1265, 1329, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_74 :
    m9aba_00a_odBoxOk 9
      ⟨1329, 1393, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_75 :
    m9aba_00a_odBoxOk 9
      ⟨1393, 1457, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od9_76 :
    m9aba_00a_odBoxOk 9
      ⟨1457, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9aba_00a_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_00a_pPos m9aba_00a_pNeg m9aba_00a_pPosCol m9aba_00a_pNegCol
      8240 8248 21960 21985 16000 9
      48 1 10 1 m9aba_00a_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od9_76 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
