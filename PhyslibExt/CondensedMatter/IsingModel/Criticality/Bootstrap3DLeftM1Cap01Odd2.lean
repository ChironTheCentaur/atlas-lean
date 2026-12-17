/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Cap01Core

/-!
# Mixed Odd Continuum Chunk 2 for `[0.501875, 0.5030] x [1.0975, 1.1080]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `lm1Cap01` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Cap01_od2_0 :
    lm1Cap01_odBoxOk 2 ⟨48, 49, 16, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_1 :
    lm1Cap01_odBoxOk 2 ⟨49, 50, 16, 37, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_2 :
    lm1Cap01_odBoxOk 2 ⟨50, 51, 16, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_3 :
    lm1Cap01_odBoxOk 2 ⟨51, 52, 16, 37, 13, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_4 :
    lm1Cap01_odBoxOk 2 ⟨104, 105, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_5 :
    lm1Cap01_odBoxOk 2 ⟨105, 107, 32, 37, 12, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_6 :
    lm1Cap01_odBoxOk 2 ⟨107, 109, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_7 :
    lm1Cap01_odBoxOk 2 ⟨109, 111, 32, 37, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_8 :
    lm1Cap01_odBoxOk 2 ⟨111, 113, 32, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_9 :
    lm1Cap01_odBoxOk 2 ⟨113, 115, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_10 :
    lm1Cap01_odBoxOk 2 ⟨115, 117, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_11 :
    lm1Cap01_odBoxOk 2 ⟨117, 119, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_12 :
    lm1Cap01_odBoxOk 2 ⟨119, 123, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_13 :
    lm1Cap01_odBoxOk 2 ⟨123, 127, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_14 :
    lm1Cap01_odBoxOk 2 ⟨127, 131, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_15 :
    lm1Cap01_odBoxOk 2 ⟨131, 135, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_16 :
    lm1Cap01_odBoxOk 2 ⟨135, 139, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_17 :
    lm1Cap01_odBoxOk 2 ⟨139, 143, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_18 :
    lm1Cap01_odBoxOk 2 ⟨143, 147, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_19 :
    lm1Cap01_odBoxOk 2 ⟨147, 151, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_20 :
    lm1Cap01_odBoxOk 2 ⟨151, 155, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_21 :
    lm1Cap01_odBoxOk 2 ⟨155, 159, 32, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_22 :
    lm1Cap01_odBoxOk 2 ⟨159, 163, 32, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_23 :
    lm1Cap01_odBoxOk 2 ⟨163, 167, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_24 :
    lm1Cap01_odBoxOk 2 ⟨167, 171, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_25 :
    lm1Cap01_odBoxOk 2 ⟨171, 175, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_26 :
    lm1Cap01_odBoxOk 2 ⟨175, 179, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_27 :
    lm1Cap01_odBoxOk 2 ⟨179, 183, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_28 :
    lm1Cap01_odBoxOk 2 ⟨183, 191, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_29 :
    lm1Cap01_odBoxOk 2 ⟨191, 199, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_30 :
    lm1Cap01_odBoxOk 2 ⟨199, 207, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_31 :
    lm1Cap01_odBoxOk 2 ⟨207, 215, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_32 :
    lm1Cap01_odBoxOk 2 ⟨215, 223, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_33 :
    lm1Cap01_odBoxOk 2 ⟨223, 231, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_34 :
    lm1Cap01_odBoxOk 2 ⟨231, 247, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_35 :
    lm1Cap01_odBoxOk 2 ⟨247, 263, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_36 :
    lm1Cap01_odBoxOk 2 ⟨263, 279, 32, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_37 :
    lm1Cap01_odBoxOk 2 ⟨279, 295, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_38 :
    lm1Cap01_odBoxOk 2 ⟨295, 311, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_39 :
    lm1Cap01_odBoxOk 2 ⟨311, 327, 32, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_40 :
    lm1Cap01_odBoxOk 2 ⟨327, 343, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_41 :
    lm1Cap01_odBoxOk 2 ⟨343, 359, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_42 :
    lm1Cap01_odBoxOk 2 ⟨359, 391, 32, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_43 :
    lm1Cap01_odBoxOk 2 ⟨391, 423, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_44 :
    lm1Cap01_odBoxOk 2 ⟨423, 455, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_45 :
    lm1Cap01_odBoxOk 2 ⟨455, 487, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_46 :
    lm1Cap01_odBoxOk 2 ⟨487, 519, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_47 :
    lm1Cap01_odBoxOk 2 ⟨519, 551, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_48 :
    lm1Cap01_odBoxOk 2 ⟨551, 583, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_49 :
    lm1Cap01_odBoxOk 2 ⟨583, 615, 32, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_50 :
    lm1Cap01_odBoxOk 2 ⟨615, 647, 32, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_51 :
    lm1Cap01_odBoxOk 2 ⟨647, 711, 32, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_52 :
    lm1Cap01_odBoxOk 2 ⟨711, 775, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_53 :
    lm1Cap01_odBoxOk 2 ⟨775, 839, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_54 :
    lm1Cap01_odBoxOk 2 ⟨839, 903, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_55 :
    lm1Cap01_odBoxOk 2 ⟨903, 967, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_56 :
    lm1Cap01_odBoxOk 2 ⟨967, 1031, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_57 :
    lm1Cap01_odBoxOk 2 ⟨1031, 1095, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_58 :
    lm1Cap01_odBoxOk 2 ⟨1095, 1159, 32, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od2_59 :
    lm1Cap01_odBoxOk 2 ⟨1159, 1280, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm1Cap01_od2_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap01_pPos lm1Cap01_pNeg
      lm1Cap01_pPosCol lm1Cap01_pNegCol 4015 4024 8780 8864 8000 2
      40 1 3 1 lm1Cap01_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od2_59 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
