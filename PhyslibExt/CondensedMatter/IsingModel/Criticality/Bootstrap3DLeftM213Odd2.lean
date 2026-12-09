/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM213Core

/-!
# Mixed Odd Continuum Chunk 2 for `[0.5045, 0.5060] x [1.1275, 1.1400]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `lm213` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm213_od2_0 :
    lm213_odBoxOk 2 ⟨24, 25, 8, 37, 10, 4, true⟩ = true := by
  decide +kernel
private theorem lm213_od2_1 :
    lm213_odBoxOk 2 ⟨50, 51, 16, 37, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm213_od2_2 :
    lm213_odBoxOk 2 ⟨51, 52, 16, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm213_od2_3 :
    lm213_odBoxOk 2 ⟨52, 53, 16, 37, 13, 4, true⟩ = true := by
  decide +kernel
private theorem lm213_od2_4 :
    lm213_odBoxOk 2 ⟨106, 107, 32, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm213_od2_5 :
    lm213_odBoxOk 2 ⟨107, 108, 32, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm213_od2_6 :
    lm213_odBoxOk 2 ⟨54, 55, 16, 37, 13, 5, true⟩ = true := by
  decide +kernel
private theorem lm213_od2_7 :
    lm213_odBoxOk 2 ⟨55, 56, 16, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm213_od2_8 :
    lm213_odBoxOk 2 ⟨112, 113, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_9 :
    lm213_odBoxOk 2 ⟨113, 115, 32, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_10 :
    lm213_odBoxOk 2 ⟨115, 117, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_11 :
    lm213_odBoxOk 2 ⟨117, 119, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_12 :
    lm213_odBoxOk 2 ⟨119, 121, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_13 :
    lm213_odBoxOk 2 ⟨121, 123, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_14 :
    lm213_odBoxOk 2 ⟨123, 125, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_15 :
    lm213_odBoxOk 2 ⟨125, 127, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_16 :
    lm213_odBoxOk 2 ⟨127, 129, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_17 :
    lm213_odBoxOk 2 ⟨129, 131, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_18 :
    lm213_odBoxOk 2 ⟨131, 135, 32, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_19 :
    lm213_odBoxOk 2 ⟨135, 137, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_20 :
    lm213_odBoxOk 2 ⟨137, 139, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_21 :
    lm213_odBoxOk 2 ⟨139, 141, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_22 :
    lm213_odBoxOk 2 ⟨141, 143, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_23 :
    lm213_odBoxOk 2 ⟨143, 145, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_24 :
    lm213_odBoxOk 2 ⟨145, 147, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_25 :
    lm213_odBoxOk 2 ⟨147, 149, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_26 :
    lm213_odBoxOk 2 ⟨149, 151, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_27 :
    lm213_odBoxOk 2 ⟨151, 153, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_28 :
    lm213_odBoxOk 2 ⟨153, 155, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_29 :
    lm213_odBoxOk 2 ⟨155, 157, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_30 :
    lm213_odBoxOk 2 ⟨157, 159, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_31 :
    lm213_odBoxOk 2 ⟨159, 161, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_32 :
    lm213_odBoxOk 2 ⟨161, 163, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_33 :
    lm213_odBoxOk 2 ⟨163, 165, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_34 :
    lm213_odBoxOk 2 ⟨165, 169, 32, 35, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_35 :
    lm213_odBoxOk 2 ⟨169, 173, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_36 :
    lm213_odBoxOk 2 ⟨173, 177, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_37 :
    lm213_odBoxOk 2 ⟨177, 181, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_38 :
    lm213_odBoxOk 2 ⟨181, 185, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_39 :
    lm213_odBoxOk 2 ⟨185, 189, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_40 :
    lm213_odBoxOk 2 ⟨189, 197, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_41 :
    lm213_odBoxOk 2 ⟨197, 205, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_42 :
    lm213_odBoxOk 2 ⟨205, 213, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_43 :
    lm213_odBoxOk 2 ⟨213, 221, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_44 :
    lm213_odBoxOk 2 ⟨221, 229, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_45 :
    lm213_odBoxOk 2 ⟨229, 237, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_46 :
    lm213_odBoxOk 2 ⟨237, 245, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_47 :
    lm213_odBoxOk 2 ⟨245, 261, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_48 :
    lm213_odBoxOk 2 ⟨261, 277, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_49 :
    lm213_odBoxOk 2 ⟨277, 293, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_50 :
    lm213_odBoxOk 2 ⟨293, 309, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_51 :
    lm213_odBoxOk 2 ⟨309, 325, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_52 :
    lm213_odBoxOk 2 ⟨325, 341, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_53 :
    lm213_odBoxOk 2 ⟨341, 357, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_54 :
    lm213_odBoxOk 2 ⟨357, 373, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_55 :
    lm213_odBoxOk 2 ⟨373, 389, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_56 :
    lm213_odBoxOk 2 ⟨389, 421, 32, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_57 :
    lm213_odBoxOk 2 ⟨421, 453, 32, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_58 :
    lm213_odBoxOk 2 ⟨453, 485, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_59 :
    lm213_odBoxOk 2 ⟨485, 517, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_60 :
    lm213_odBoxOk 2 ⟨517, 549, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_61 :
    lm213_odBoxOk 2 ⟨549, 581, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_62 :
    lm213_odBoxOk 2 ⟨581, 613, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_63 :
    lm213_odBoxOk 2 ⟨613, 645, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_64 :
    lm213_odBoxOk 2 ⟨645, 677, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_65 :
    lm213_odBoxOk 2 ⟨677, 709, 32, 19, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_66 :
    lm213_odBoxOk 2 ⟨709, 773, 32, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_67 :
    lm213_odBoxOk 2 ⟨773, 837, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_68 :
    lm213_odBoxOk 2 ⟨837, 901, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_69 :
    lm213_odBoxOk 2 ⟨901, 965, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_70 :
    lm213_odBoxOk 2 ⟨965, 1029, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_71 :
    lm213_odBoxOk 2 ⟨1029, 1093, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_72 :
    lm213_odBoxOk 2 ⟨1093, 1157, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_73 :
    lm213_odBoxOk 2 ⟨2314, 2437, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od2_74 :
    lm213_odBoxOk 2 ⟨2437, 2560, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm213_od2_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm213_pPos lm213_pNeg
      lm213_pPosCol lm213_pNegCol 1009 1012 2255 2280 2000 2
      40 1 3 1 lm213_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od2_74 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
