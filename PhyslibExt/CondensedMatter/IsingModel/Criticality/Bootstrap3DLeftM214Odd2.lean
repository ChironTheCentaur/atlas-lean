/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM214Core

/-!
# Mixed Odd Continuum Chunk 2 for `[0.5045, 0.5060] x [1.1400, 1.1525]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `lm214` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm214_od2_0 :
    lm214_odBoxOk 2 ⟨24, 25, 8, 37, 10, 4, true⟩ = true := by
  decide +kernel
private theorem lm214_od2_1 :
    lm214_odBoxOk 2 ⟨50, 51, 16, 37, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm214_od2_2 :
    lm214_odBoxOk 2 ⟨51, 52, 16, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm214_od2_3 :
    lm214_odBoxOk 2 ⟨104, 105, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm214_od2_4 :
    lm214_odBoxOk 2 ⟨105, 106, 32, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm214_od2_5 :
    lm214_odBoxOk 2 ⟨106, 107, 32, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm214_od2_6 :
    lm214_odBoxOk 2 ⟨107, 108, 32, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm214_od2_7 :
    lm214_odBoxOk 2 ⟨108, 109, 32, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm214_od2_8 :
    lm214_odBoxOk 2 ⟨109, 111, 32, 37, 13, 4, true⟩ = true := by
  decide +kernel
private theorem lm214_od2_9 :
    lm214_odBoxOk 2 ⟨111, 113, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm214_od2_10 :
    lm214_odBoxOk 2 ⟨113, 115, 32, 37, 12, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_11 :
    lm214_odBoxOk 2 ⟨115, 117, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_12 :
    lm214_odBoxOk 2 ⟨117, 119, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_13 :
    lm214_odBoxOk 2 ⟨119, 121, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_14 :
    lm214_odBoxOk 2 ⟨121, 123, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_15 :
    lm214_odBoxOk 2 ⟨123, 125, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_16 :
    lm214_odBoxOk 2 ⟨125, 127, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_17 :
    lm214_odBoxOk 2 ⟨127, 129, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_18 :
    lm214_odBoxOk 2 ⟨129, 131, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_19 :
    lm214_odBoxOk 2 ⟨131, 135, 32, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_20 :
    lm214_odBoxOk 2 ⟨135, 137, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_21 :
    lm214_odBoxOk 2 ⟨137, 139, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_22 :
    lm214_odBoxOk 2 ⟨139, 141, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_23 :
    lm214_odBoxOk 2 ⟨141, 143, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_24 :
    lm214_odBoxOk 2 ⟨143, 145, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_25 :
    lm214_odBoxOk 2 ⟨145, 147, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_26 :
    lm214_odBoxOk 2 ⟨147, 149, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_27 :
    lm214_odBoxOk 2 ⟨149, 151, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_28 :
    lm214_odBoxOk 2 ⟨151, 153, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_29 :
    lm214_odBoxOk 2 ⟨153, 155, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_30 :
    lm214_odBoxOk 2 ⟨155, 157, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_31 :
    lm214_odBoxOk 2 ⟨157, 159, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_32 :
    lm214_odBoxOk 2 ⟨159, 161, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_33 :
    lm214_odBoxOk 2 ⟨161, 163, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_34 :
    lm214_odBoxOk 2 ⟨163, 165, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_35 :
    lm214_odBoxOk 2 ⟨165, 167, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_36 :
    lm214_odBoxOk 2 ⟨167, 171, 32, 35, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_37 :
    lm214_odBoxOk 2 ⟨171, 175, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_38 :
    lm214_odBoxOk 2 ⟨175, 179, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_39 :
    lm214_odBoxOk 2 ⟨179, 183, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_40 :
    lm214_odBoxOk 2 ⟨183, 187, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_41 :
    lm214_odBoxOk 2 ⟨187, 191, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_42 :
    lm214_odBoxOk 2 ⟨191, 199, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_43 :
    lm214_odBoxOk 2 ⟨199, 207, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_44 :
    lm214_odBoxOk 2 ⟨207, 215, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_45 :
    lm214_odBoxOk 2 ⟨215, 223, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_46 :
    lm214_odBoxOk 2 ⟨223, 231, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_47 :
    lm214_odBoxOk 2 ⟨231, 239, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_48 :
    lm214_odBoxOk 2 ⟨239, 247, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_49 :
    lm214_odBoxOk 2 ⟨247, 263, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_50 :
    lm214_odBoxOk 2 ⟨263, 279, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_51 :
    lm214_odBoxOk 2 ⟨279, 295, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_52 :
    lm214_odBoxOk 2 ⟨295, 311, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_53 :
    lm214_odBoxOk 2 ⟨311, 327, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_54 :
    lm214_odBoxOk 2 ⟨327, 343, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_55 :
    lm214_odBoxOk 2 ⟨343, 359, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_56 :
    lm214_odBoxOk 2 ⟨359, 375, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_57 :
    lm214_odBoxOk 2 ⟨375, 391, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_58 :
    lm214_odBoxOk 2 ⟨391, 423, 32, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_59 :
    lm214_odBoxOk 2 ⟨423, 455, 32, 27, 13, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_60 :
    lm214_odBoxOk 2 ⟨455, 487, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_61 :
    lm214_odBoxOk 2 ⟨487, 519, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_62 :
    lm214_odBoxOk 2 ⟨519, 551, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_63 :
    lm214_odBoxOk 2 ⟨551, 583, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_64 :
    lm214_odBoxOk 2 ⟨583, 615, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_65 :
    lm214_odBoxOk 2 ⟨615, 647, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_66 :
    lm214_odBoxOk 2 ⟨647, 679, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_67 :
    lm214_odBoxOk 2 ⟨679, 711, 32, 19, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_68 :
    lm214_odBoxOk 2 ⟨711, 775, 32, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_69 :
    lm214_odBoxOk 2 ⟨775, 839, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_70 :
    lm214_odBoxOk 2 ⟨839, 903, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_71 :
    lm214_odBoxOk 2 ⟨903, 967, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_72 :
    lm214_odBoxOk 2 ⟨967, 1031, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_73 :
    lm214_odBoxOk 2 ⟨1031, 1095, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_74 :
    lm214_odBoxOk 2 ⟨1095, 1159, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_75 :
    lm214_odBoxOk 2 ⟨2318, 2439, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od2_76 :
    lm214_odBoxOk 2 ⟨2439, 2560, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm214_od2_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm214_pPos lm214_pNeg
      lm214_pPosCol lm214_pNegCol 1009 1012 2280 2305 2000 2
      40 1 3 1 lm214_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od2_76 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
