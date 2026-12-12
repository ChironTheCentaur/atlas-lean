/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B19aaCore

/-!
# Mixed Odd Chunk 7 for `[0.5105,0.51125]x[1.245,1.2475]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m5b_19aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_19aa_od7_0 :
    m5b_19aa_odBoxOk 7
      ⟨64, 65, 8, 40, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_1 :
    m5b_19aa_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_2 :
    m5b_19aa_odBoxOk 7
      ⟨131, 132, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_3 :
    m5b_19aa_odBoxOk 7
      ⟨264, 265, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_4 :
    m5b_19aa_odBoxOk 7
      ⟨265, 266, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_5 :
    m5b_19aa_odBoxOk 7
      ⟨266, 267, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_6 :
    m5b_19aa_odBoxOk 7
      ⟨267, 268, 32, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_7 :
    m5b_19aa_odBoxOk 7
      ⟨268, 269, 32, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_8 :
    m5b_19aa_odBoxOk 7
      ⟨269, 270, 32, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_9 :
    m5b_19aa_odBoxOk 7
      ⟨270, 271, 32, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_10 :
    m5b_19aa_odBoxOk 7
      ⟨271, 272, 32, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_11 :
    m5b_19aa_odBoxOk 7
      ⟨272, 273, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_12 :
    m5b_19aa_odBoxOk 7
      ⟨273, 274, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_13 :
    m5b_19aa_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_14 :
    m5b_19aa_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_15 :
    m5b_19aa_odBoxOk 7
      ⟨138, 139, 16, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_16 :
    m5b_19aa_odBoxOk 7
      ⟨139, 140, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_17 :
    m5b_19aa_odBoxOk 7
      ⟨140, 141, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_18 :
    m5b_19aa_odBoxOk 7
      ⟨141, 142, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_19 :
    m5b_19aa_odBoxOk 7
      ⟨142, 143, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_20 :
    m5b_19aa_odBoxOk 7
      ⟨143, 144, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_21 :
    m5b_19aa_odBoxOk 7
      ⟨144, 145, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_22 :
    m5b_19aa_odBoxOk 7
      ⟨145, 146, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_23 :
    m5b_19aa_odBoxOk 7
      ⟨146, 147, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_24 :
    m5b_19aa_odBoxOk 7
      ⟨147, 149, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_25 :
    m5b_19aa_odBoxOk 7
      ⟨149, 151, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_26 :
    m5b_19aa_odBoxOk 7
      ⟨151, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_27 :
    m5b_19aa_odBoxOk 7
      ⟨153, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_28 :
    m5b_19aa_odBoxOk 7
      ⟨155, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_29 :
    m5b_19aa_odBoxOk 7
      ⟨157, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_30 :
    m5b_19aa_odBoxOk 7
      ⟨159, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_31 :
    m5b_19aa_odBoxOk 7
      ⟨161, 163, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_32 :
    m5b_19aa_odBoxOk 7
      ⟨163, 165, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_33 :
    m5b_19aa_odBoxOk 7
      ⟨165, 167, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_34 :
    m5b_19aa_odBoxOk 7
      ⟨167, 169, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_35 :
    m5b_19aa_odBoxOk 7
      ⟨169, 173, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_36 :
    m5b_19aa_odBoxOk 7
      ⟨173, 177, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_37 :
    m5b_19aa_odBoxOk 7
      ⟨177, 181, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_38 :
    m5b_19aa_odBoxOk 7
      ⟨181, 185, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_39 :
    m5b_19aa_odBoxOk 7
      ⟨185, 189, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_40 :
    m5b_19aa_odBoxOk 7
      ⟨189, 193, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_41 :
    m5b_19aa_odBoxOk 7
      ⟨193, 197, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_42 :
    m5b_19aa_odBoxOk 7
      ⟨197, 201, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_43 :
    m5b_19aa_odBoxOk 7
      ⟨201, 205, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_44 :
    m5b_19aa_odBoxOk 7
      ⟨205, 209, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_45 :
    m5b_19aa_odBoxOk 7
      ⟨209, 217, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_46 :
    m5b_19aa_odBoxOk 7
      ⟨217, 225, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_47 :
    m5b_19aa_odBoxOk 7
      ⟨225, 233, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_48 :
    m5b_19aa_odBoxOk 7
      ⟨233, 241, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_49 :
    m5b_19aa_odBoxOk 7
      ⟨241, 249, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_50 :
    m5b_19aa_odBoxOk 7
      ⟨249, 257, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_51 :
    m5b_19aa_odBoxOk 7
      ⟨257, 265, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_52 :
    m5b_19aa_odBoxOk 7
      ⟨265, 273, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_53 :
    m5b_19aa_odBoxOk 7
      ⟨273, 281, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_54 :
    m5b_19aa_odBoxOk 7
      ⟨281, 289, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_55 :
    m5b_19aa_odBoxOk 7
      ⟨289, 305, 16, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_56 :
    m5b_19aa_odBoxOk 7
      ⟨305, 321, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_57 :
    m5b_19aa_odBoxOk 7
      ⟨321, 337, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_58 :
    m5b_19aa_odBoxOk 7
      ⟨337, 353, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_59 :
    m5b_19aa_odBoxOk 7
      ⟨353, 369, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_60 :
    m5b_19aa_odBoxOk 7
      ⟨369, 385, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_61 :
    m5b_19aa_odBoxOk 7
      ⟨385, 401, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_62 :
    m5b_19aa_odBoxOk 7
      ⟨401, 417, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_63 :
    m5b_19aa_odBoxOk 7
      ⟨417, 433, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_64 :
    m5b_19aa_odBoxOk 7
      ⟨433, 449, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_65 :
    m5b_19aa_odBoxOk 7
      ⟨449, 465, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_66 :
    m5b_19aa_odBoxOk 7
      ⟨465, 497, 16, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_67 :
    m5b_19aa_odBoxOk 7
      ⟨497, 529, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_68 :
    m5b_19aa_odBoxOk 7
      ⟨529, 561, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_69 :
    m5b_19aa_odBoxOk 7
      ⟨561, 593, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_70 :
    m5b_19aa_odBoxOk 7
      ⟨593, 625, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_71 :
    m5b_19aa_odBoxOk 7
      ⟨625, 657, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_72 :
    m5b_19aa_odBoxOk 7
      ⟨657, 689, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_73 :
    m5b_19aa_odBoxOk 7
      ⟨689, 721, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19aa_od7_74 :
    m5b_19aa_odBoxOk 7
      ⟨721, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5b_19aa_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_19aa_pPos m5b_19aa_pNeg m5b_19aa_pPosCol m5b_19aa_pNegCol
      2042 2045 4980 4990 4000 7
      48 1 8 1 m5b_19aa_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19aa_od7_74 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
