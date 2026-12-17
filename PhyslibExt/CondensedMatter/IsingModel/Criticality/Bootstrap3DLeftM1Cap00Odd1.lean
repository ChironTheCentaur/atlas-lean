/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Cap00Core

/-!
# Mixed Odd Continuum Chunk 1 for `[0.501875, 0.5030] x [1.0900, 1.0975]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `lm1Cap00` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Cap00_od1_0 :
    lm1Cap00_odBoxOk 1 ⟨16, 17, 8, 38, 10, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_1 :
    lm1Cap00_odBoxOk 1 ⟨34, 35, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_2 :
    lm1Cap00_odBoxOk 1 ⟨35, 36, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_3 :
    lm1Cap00_odBoxOk 1 ⟨36, 37, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_4 :
    lm1Cap00_odBoxOk 1 ⟨37, 38, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_5 :
    lm1Cap00_odBoxOk 1 ⟨38, 39, 16, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_6 :
    lm1Cap00_odBoxOk 1 ⟨39, 40, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_7 :
    lm1Cap00_odBoxOk 1 ⟨80, 81, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_8 :
    lm1Cap00_odBoxOk 1 ⟨81, 83, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_9 :
    lm1Cap00_odBoxOk 1 ⟨83, 85, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_10 :
    lm1Cap00_odBoxOk 1 ⟨85, 87, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_11 :
    lm1Cap00_odBoxOk 1 ⟨87, 89, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_12 :
    lm1Cap00_odBoxOk 1 ⟨89, 91, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_13 :
    lm1Cap00_odBoxOk 1 ⟨91, 93, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_14 :
    lm1Cap00_odBoxOk 1 ⟨93, 97, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_15 :
    lm1Cap00_odBoxOk 1 ⟨97, 101, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_16 :
    lm1Cap00_odBoxOk 1 ⟨101, 105, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_17 :
    lm1Cap00_odBoxOk 1 ⟨105, 109, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_18 :
    lm1Cap00_odBoxOk 1 ⟨109, 113, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_19 :
    lm1Cap00_odBoxOk 1 ⟨113, 117, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_20 :
    lm1Cap00_odBoxOk 1 ⟨117, 121, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_21 :
    lm1Cap00_odBoxOk 1 ⟨121, 125, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_22 :
    lm1Cap00_odBoxOk 1 ⟨125, 133, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_23 :
    lm1Cap00_odBoxOk 1 ⟨133, 141, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_24 :
    lm1Cap00_odBoxOk 1 ⟨141, 149, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_25 :
    lm1Cap00_odBoxOk 1 ⟨149, 157, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_26 :
    lm1Cap00_odBoxOk 1 ⟨157, 165, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_27 :
    lm1Cap00_odBoxOk 1 ⟨165, 173, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_28 :
    lm1Cap00_odBoxOk 1 ⟨173, 181, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_29 :
    lm1Cap00_odBoxOk 1 ⟨181, 189, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_30 :
    lm1Cap00_odBoxOk 1 ⟨189, 197, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_31 :
    lm1Cap00_odBoxOk 1 ⟨197, 205, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_32 :
    lm1Cap00_odBoxOk 1 ⟨205, 213, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_33 :
    lm1Cap00_odBoxOk 1 ⟨213, 221, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_34 :
    lm1Cap00_odBoxOk 1 ⟨221, 229, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_35 :
    lm1Cap00_odBoxOk 1 ⟨229, 237, 32, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_36 :
    lm1Cap00_odBoxOk 1 ⟨237, 245, 32, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_37 :
    lm1Cap00_odBoxOk 1 ⟨245, 253, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_38 :
    lm1Cap00_odBoxOk 1 ⟨253, 261, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_39 :
    lm1Cap00_odBoxOk 1 ⟨261, 269, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_40 :
    lm1Cap00_odBoxOk 1 ⟨269, 277, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_41 :
    lm1Cap00_odBoxOk 1 ⟨277, 285, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_42 :
    lm1Cap00_odBoxOk 1 ⟨285, 293, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_43 :
    lm1Cap00_odBoxOk 1 ⟨293, 309, 32, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_44 :
    lm1Cap00_odBoxOk 1 ⟨309, 325, 32, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_45 :
    lm1Cap00_odBoxOk 1 ⟨325, 341, 32, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_46 :
    lm1Cap00_odBoxOk 1 ⟨341, 357, 32, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_47 :
    lm1Cap00_odBoxOk 1 ⟨357, 373, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_48 :
    lm1Cap00_odBoxOk 1 ⟨373, 389, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_49 :
    lm1Cap00_odBoxOk 1 ⟨389, 421, 32, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_50 :
    lm1Cap00_odBoxOk 1 ⟨421, 453, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_51 :
    lm1Cap00_odBoxOk 1 ⟨453, 485, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_52 :
    lm1Cap00_odBoxOk 1 ⟨485, 517, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_53 :
    lm1Cap00_odBoxOk 1 ⟨517, 549, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_54 :
    lm1Cap00_odBoxOk 1 ⟨549, 581, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_55 :
    lm1Cap00_odBoxOk 1 ⟨581, 645, 32, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_56 :
    lm1Cap00_odBoxOk 1 ⟨645, 709, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_57 :
    lm1Cap00_odBoxOk 1 ⟨709, 773, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_58 :
    lm1Cap00_odBoxOk 1 ⟨773, 837, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_59 :
    lm1Cap00_odBoxOk 1 ⟨837, 901, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_60 :
    lm1Cap00_odBoxOk 1 ⟨901, 965, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_61 :
    lm1Cap00_odBoxOk 1 ⟨965, 1029, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_62 :
    lm1Cap00_odBoxOk 1 ⟨1029, 1157, 32, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od1_63 :
    lm1Cap00_odBoxOk 1 ⟨1157, 1280, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm1Cap00_od1_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap00_pPos lm1Cap00_pNeg
      lm1Cap00_pPosCol lm1Cap00_pNegCol 4015 4024 8720 8780 8000 1
      40 1 2 1 lm1Cap00_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od1_63 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
