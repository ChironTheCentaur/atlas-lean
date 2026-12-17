/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM216aCore

/-!
# Mixed Odd Continuum Chunk 2 for `[0.5045, 0.5060] x [1.1650, 1.17125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `lm216a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm216a_od2_0 :
    lm216a_odBoxOk 2 ⟨24, 25, 8, 37, 10, 4, true⟩ = true := by
  decide +kernel
private theorem lm216a_od2_1 :
    lm216a_odBoxOk 2 ⟨50, 51, 16, 37, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm216a_od2_2 :
    lm216a_odBoxOk 2 ⟨51, 52, 16, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm216a_od2_3 :
    lm216a_odBoxOk 2 ⟨104, 105, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm216a_od2_4 :
    lm216a_odBoxOk 2 ⟨105, 106, 32, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm216a_od2_5 :
    lm216a_odBoxOk 2 ⟨106, 107, 32, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm216a_od2_6 :
    lm216a_odBoxOk 2 ⟨107, 108, 32, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm216a_od2_7 :
    lm216a_odBoxOk 2 ⟨108, 109, 32, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm216a_od2_8 :
    lm216a_odBoxOk 2 ⟨109, 110, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm216a_od2_9 :
    lm216a_odBoxOk 2 ⟨55, 56, 16, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm216a_od2_10 :
    lm216a_odBoxOk 2 ⟨112, 113, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_11 :
    lm216a_odBoxOk 2 ⟨113, 114, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_12 :
    lm216a_odBoxOk 2 ⟨57, 58, 16, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_13 :
    lm216a_odBoxOk 2 ⟨58, 59, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_14 :
    lm216a_odBoxOk 2 ⟨59, 60, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_15 :
    lm216a_odBoxOk 2 ⟨60, 61, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_16 :
    lm216a_odBoxOk 2 ⟨61, 62, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_17 :
    lm216a_odBoxOk 2 ⟨62, 63, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_18 :
    lm216a_odBoxOk 2 ⟨63, 64, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_19 :
    lm216a_odBoxOk 2 ⟨64, 65, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_20 :
    lm216a_odBoxOk 2 ⟨65, 67, 16, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_21 :
    lm216a_odBoxOk 2 ⟨67, 69, 16, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_22 :
    lm216a_odBoxOk 2 ⟨69, 70, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_23 :
    lm216a_odBoxOk 2 ⟨70, 71, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_24 :
    lm216a_odBoxOk 2 ⟨71, 72, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_25 :
    lm216a_odBoxOk 2 ⟨72, 73, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_26 :
    lm216a_odBoxOk 2 ⟨73, 74, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_27 :
    lm216a_odBoxOk 2 ⟨74, 75, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_28 :
    lm216a_odBoxOk 2 ⟨75, 76, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_29 :
    lm216a_odBoxOk 2 ⟨76, 77, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_30 :
    lm216a_odBoxOk 2 ⟨77, 78, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_31 :
    lm216a_odBoxOk 2 ⟨78, 79, 16, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_32 :
    lm216a_odBoxOk 2 ⟨79, 80, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_33 :
    lm216a_odBoxOk 2 ⟨80, 81, 16, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_34 :
    lm216a_odBoxOk 2 ⟨81, 82, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_35 :
    lm216a_odBoxOk 2 ⟨82, 83, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_36 :
    lm216a_odBoxOk 2 ⟨83, 84, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_37 :
    lm216a_odBoxOk 2 ⟨84, 85, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_38 :
    lm216a_odBoxOk 2 ⟨85, 87, 16, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_39 :
    lm216a_odBoxOk 2 ⟨87, 89, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_40 :
    lm216a_odBoxOk 2 ⟨89, 91, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_41 :
    lm216a_odBoxOk 2 ⟨91, 93, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_42 :
    lm216a_odBoxOk 2 ⟨93, 95, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_43 :
    lm216a_odBoxOk 2 ⟨95, 97, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_44 :
    lm216a_odBoxOk 2 ⟨97, 101, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_45 :
    lm216a_odBoxOk 2 ⟨101, 105, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_46 :
    lm216a_odBoxOk 2 ⟨105, 109, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_47 :
    lm216a_odBoxOk 2 ⟨109, 113, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_48 :
    lm216a_odBoxOk 2 ⟨113, 117, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_49 :
    lm216a_odBoxOk 2 ⟨117, 121, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_50 :
    lm216a_odBoxOk 2 ⟨121, 125, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_51 :
    lm216a_odBoxOk 2 ⟨125, 133, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_52 :
    lm216a_odBoxOk 2 ⟨133, 141, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_53 :
    lm216a_odBoxOk 2 ⟨141, 149, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_54 :
    lm216a_odBoxOk 2 ⟨149, 157, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_55 :
    lm216a_odBoxOk 2 ⟨157, 165, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_56 :
    lm216a_odBoxOk 2 ⟨165, 173, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_57 :
    lm216a_odBoxOk 2 ⟨173, 181, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_58 :
    lm216a_odBoxOk 2 ⟨181, 189, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_59 :
    lm216a_odBoxOk 2 ⟨189, 197, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_60 :
    lm216a_odBoxOk 2 ⟨197, 213, 16, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_61 :
    lm216a_odBoxOk 2 ⟨213, 229, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_62 :
    lm216a_odBoxOk 2 ⟨229, 245, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_63 :
    lm216a_odBoxOk 2 ⟨245, 261, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_64 :
    lm216a_odBoxOk 2 ⟨261, 277, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_65 :
    lm216a_odBoxOk 2 ⟨277, 293, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_66 :
    lm216a_odBoxOk 2 ⟨293, 309, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_67 :
    lm216a_odBoxOk 2 ⟨309, 325, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_68 :
    lm216a_odBoxOk 2 ⟨325, 341, 16, 20, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_69 :
    lm216a_odBoxOk 2 ⟨341, 357, 16, 19, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_70 :
    lm216a_odBoxOk 2 ⟨357, 389, 16, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_71 :
    lm216a_odBoxOk 2 ⟨389, 421, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_72 :
    lm216a_odBoxOk 2 ⟨421, 453, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_73 :
    lm216a_odBoxOk 2 ⟨453, 485, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_74 :
    lm216a_odBoxOk 2 ⟨485, 517, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_75 :
    lm216a_odBoxOk 2 ⟨517, 549, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_76 :
    lm216a_odBoxOk 2 ⟨549, 581, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_77 :
    lm216a_odBoxOk 2 ⟨1162, 1221, 32, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od2_78 :
    lm216a_odBoxOk 2 ⟨1221, 1280, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm216a_od2_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216a_pPos lm216a_pNeg
      lm216a_pPosCol lm216a_pNegCol 2018 2024 4660 4685 4000 2
      40 1 3 1 lm216a_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od2_78 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
