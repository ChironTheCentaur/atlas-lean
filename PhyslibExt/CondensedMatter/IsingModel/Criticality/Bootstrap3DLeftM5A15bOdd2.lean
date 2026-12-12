/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A15bCore

/-!
# Mixed Odd Chunk 2 for `[0.5105,0.512]x[1.215,1.22]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m5a_15b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_15b_od3_0 :
    m5a_15b_odBoxOk 3
      ⟨64, 65, 16, 36, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_1 :
    m5a_15b_odBoxOk 3
      ⟨65, 66, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_2 :
    m5a_15b_odBoxOk 3
      ⟨66, 67, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_3 :
    m5a_15b_odBoxOk 3
      ⟨67, 68, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_4 :
    m5a_15b_odBoxOk 3
      ⟨68, 69, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_5 :
    m5a_15b_odBoxOk 3
      ⟨69, 70, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_6 :
    m5a_15b_odBoxOk 3
      ⟨70, 71, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_7 :
    m5a_15b_odBoxOk 3
      ⟨71, 72, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_8 :
    m5a_15b_odBoxOk 3
      ⟨144, 145, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_9 :
    m5a_15b_odBoxOk 3
      ⟨145, 146, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_10 :
    m5a_15b_odBoxOk 3
      ⟨146, 147, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_11 :
    m5a_15b_odBoxOk 3
      ⟨147, 148, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_12 :
    m5a_15b_odBoxOk 3
      ⟨148, 149, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_13 :
    m5a_15b_odBoxOk 3
      ⟨149, 150, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_14 :
    m5a_15b_odBoxOk 3
      ⟨150, 151, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_15 :
    m5a_15b_odBoxOk 3
      ⟨151, 152, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_16 :
    m5a_15b_odBoxOk 3
      ⟨152, 153, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_17 :
    m5a_15b_odBoxOk 3
      ⟨153, 155, 32, 36, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_18 :
    m5a_15b_odBoxOk 3
      ⟨155, 157, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_19 :
    m5a_15b_odBoxOk 3
      ⟨157, 159, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_20 :
    m5a_15b_odBoxOk 3
      ⟨159, 161, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_21 :
    m5a_15b_odBoxOk 3
      ⟨161, 163, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_22 :
    m5a_15b_odBoxOk 3
      ⟨163, 165, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_23 :
    m5a_15b_odBoxOk 3
      ⟨165, 169, 32, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_24 :
    m5a_15b_odBoxOk 3
      ⟨169, 173, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_25 :
    m5a_15b_odBoxOk 3
      ⟨173, 177, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_26 :
    m5a_15b_odBoxOk 3
      ⟨177, 181, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_27 :
    m5a_15b_odBoxOk 3
      ⟨181, 185, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_28 :
    m5a_15b_odBoxOk 3
      ⟨185, 189, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_29 :
    m5a_15b_odBoxOk 3
      ⟨189, 193, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_30 :
    m5a_15b_odBoxOk 3
      ⟨193, 197, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_31 :
    m5a_15b_odBoxOk 3
      ⟨197, 201, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_32 :
    m5a_15b_odBoxOk 3
      ⟨201, 205, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_33 :
    m5a_15b_odBoxOk 3
      ⟨205, 209, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_34 :
    m5a_15b_odBoxOk 3
      ⟨209, 217, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_35 :
    m5a_15b_odBoxOk 3
      ⟨217, 225, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_36 :
    m5a_15b_odBoxOk 3
      ⟨225, 233, 32, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_37 :
    m5a_15b_odBoxOk 3
      ⟨233, 241, 32, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_38 :
    m5a_15b_odBoxOk 3
      ⟨241, 249, 32, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_39 :
    m5a_15b_odBoxOk 3
      ⟨249, 257, 32, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_40 :
    m5a_15b_odBoxOk 3
      ⟨257, 265, 32, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_41 :
    m5a_15b_odBoxOk 3
      ⟨265, 273, 32, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_42 :
    m5a_15b_odBoxOk 3
      ⟨273, 281, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_43 :
    m5a_15b_odBoxOk 3
      ⟨281, 289, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_44 :
    m5a_15b_odBoxOk 3
      ⟨289, 297, 32, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_45 :
    m5a_15b_odBoxOk 3
      ⟨297, 305, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_46 :
    m5a_15b_odBoxOk 3
      ⟨305, 321, 32, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_47 :
    m5a_15b_odBoxOk 3
      ⟨321, 337, 32, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_48 :
    m5a_15b_odBoxOk 3
      ⟨337, 353, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_49 :
    m5a_15b_odBoxOk 3
      ⟨353, 369, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_50 :
    m5a_15b_odBoxOk 3
      ⟨369, 385, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_51 :
    m5a_15b_odBoxOk 3
      ⟨385, 417, 32, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_52 :
    m5a_15b_odBoxOk 3
      ⟨417, 449, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_53 :
    m5a_15b_odBoxOk 3
      ⟨449, 481, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_54 :
    m5a_15b_odBoxOk 3
      ⟨481, 513, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_55 :
    m5a_15b_odBoxOk 3
      ⟨513, 545, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_56 :
    m5a_15b_odBoxOk 3
      ⟨545, 577, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_57 :
    m5a_15b_odBoxOk 3
      ⟨577, 641, 32, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_58 :
    m5a_15b_odBoxOk 3
      ⟨641, 705, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_59 :
    m5a_15b_odBoxOk 3
      ⟨705, 769, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_60 :
    m5a_15b_odBoxOk 3
      ⟨769, 833, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_61 :
    m5a_15b_odBoxOk 3
      ⟨833, 897, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_62 :
    m5a_15b_odBoxOk 3
      ⟨897, 961, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_63 :
    m5a_15b_odBoxOk 3
      ⟨961, 1089, 32, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_64 :
    m5a_15b_odBoxOk 3
      ⟨1089, 1217, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_15b_od3_65 :
    m5a_15b_odBoxOk 3
      ⟨1217, 1280, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m5a_15b_od3_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_15b_pPos m5a_15b_pNeg m5a_15b_pPosCol m5a_15b_pNegCol
      1021 1024 2430 2440 2000 3
      40 1 4 1 m5a_15b_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_15b_od3_65 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
