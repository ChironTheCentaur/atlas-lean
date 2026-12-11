/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR2L00Core

/-!
# Mixed Odd Chunk 1 for `[0.51425,0.5145]x[1.3695,1.37075]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `hr2l_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem hr2l_00_od1_0 :
    hr2l_00_odBoxOk 1
      ⟨32, 33, 16, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_1 :
    hr2l_00_odBoxOk 1
      ⟨33, 35, 16, 46, 12, 4, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_2 :
    hr2l_00_odBoxOk 1
      ⟨35, 37, 16, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_3 :
    hr2l_00_odBoxOk 1
      ⟨37, 39, 16, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_4 :
    hr2l_00_odBoxOk 1
      ⟨39, 41, 16, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_5 :
    hr2l_00_odBoxOk 1
      ⟨41, 42, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_6 :
    hr2l_00_odBoxOk 1
      ⟨42, 43, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_7 :
    hr2l_00_odBoxOk 1
      ⟨43, 44, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_8 :
    hr2l_00_odBoxOk 1
      ⟨44, 45, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_9 :
    hr2l_00_odBoxOk 1
      ⟨45, 47, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_10 :
    hr2l_00_odBoxOk 1
      ⟨47, 49, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_11 :
    hr2l_00_odBoxOk 1
      ⟨49, 51, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_12 :
    hr2l_00_odBoxOk 1
      ⟨51, 53, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_13 :
    hr2l_00_odBoxOk 1
      ⟨53, 55, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_14 :
    hr2l_00_odBoxOk 1
      ⟨55, 57, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_15 :
    hr2l_00_odBoxOk 1
      ⟨57, 59, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_16 :
    hr2l_00_odBoxOk 1
      ⟨59, 61, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_17 :
    hr2l_00_odBoxOk 1
      ⟨61, 63, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_18 :
    hr2l_00_odBoxOk 1
      ⟨63, 65, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_19 :
    hr2l_00_odBoxOk 1
      ⟨65, 67, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_20 :
    hr2l_00_odBoxOk 1
      ⟨67, 69, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_21 :
    hr2l_00_odBoxOk 1
      ⟨69, 71, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_22 :
    hr2l_00_odBoxOk 1
      ⟨71, 73, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_23 :
    hr2l_00_odBoxOk 1
      ⟨73, 75, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_24 :
    hr2l_00_odBoxOk 1
      ⟨75, 77, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_25 :
    hr2l_00_odBoxOk 1
      ⟨77, 79, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_26 :
    hr2l_00_odBoxOk 1
      ⟨79, 81, 16, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_27 :
    hr2l_00_odBoxOk 1
      ⟨81, 83, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_28 :
    hr2l_00_odBoxOk 1
      ⟨83, 85, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_29 :
    hr2l_00_odBoxOk 1
      ⟨85, 87, 16, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_30 :
    hr2l_00_odBoxOk 1
      ⟨87, 89, 16, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_31 :
    hr2l_00_odBoxOk 1
      ⟨89, 91, 16, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_32 :
    hr2l_00_odBoxOk 1
      ⟨91, 93, 16, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_33 :
    hr2l_00_odBoxOk 1
      ⟨93, 97, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_34 :
    hr2l_00_odBoxOk 1
      ⟨97, 101, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_35 :
    hr2l_00_odBoxOk 1
      ⟨101, 105, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_36 :
    hr2l_00_odBoxOk 1
      ⟨105, 109, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_37 :
    hr2l_00_odBoxOk 1
      ⟨109, 113, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_38 :
    hr2l_00_odBoxOk 1
      ⟨113, 117, 16, 41, 9, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_39 :
    hr2l_00_odBoxOk 1
      ⟨117, 121, 16, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_40 :
    hr2l_00_odBoxOk 1
      ⟨121, 125, 16, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_41 :
    hr2l_00_odBoxOk 1
      ⟨125, 129, 16, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_42 :
    hr2l_00_odBoxOk 1
      ⟨129, 133, 16, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_43 :
    hr2l_00_odBoxOk 1
      ⟨133, 137, 16, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_44 :
    hr2l_00_odBoxOk 1
      ⟨137, 141, 16, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_45 :
    hr2l_00_odBoxOk 1
      ⟨141, 149, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_46 :
    hr2l_00_odBoxOk 1
      ⟨149, 157, 16, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_47 :
    hr2l_00_odBoxOk 1
      ⟨157, 165, 16, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_48 :
    hr2l_00_odBoxOk 1
      ⟨165, 173, 16, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_49 :
    hr2l_00_odBoxOk 1
      ⟨173, 181, 16, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_50 :
    hr2l_00_odBoxOk 1
      ⟨181, 189, 16, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_51 :
    hr2l_00_odBoxOk 1
      ⟨189, 197, 16, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_52 :
    hr2l_00_odBoxOk 1
      ⟨197, 205, 16, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_53 :
    hr2l_00_odBoxOk 1
      ⟨205, 213, 16, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_54 :
    hr2l_00_odBoxOk 1
      ⟨213, 221, 16, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_55 :
    hr2l_00_odBoxOk 1
      ⟨221, 229, 16, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_56 :
    hr2l_00_odBoxOk 1
      ⟨229, 245, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_57 :
    hr2l_00_odBoxOk 1
      ⟨245, 261, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_58 :
    hr2l_00_odBoxOk 1
      ⟨261, 277, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_59 :
    hr2l_00_odBoxOk 1
      ⟨277, 293, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_60 :
    hr2l_00_odBoxOk 1
      ⟨293, 309, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_61 :
    hr2l_00_odBoxOk 1
      ⟨309, 325, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_62 :
    hr2l_00_odBoxOk 1
      ⟨325, 341, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_63 :
    hr2l_00_odBoxOk 1
      ⟨341, 357, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_64 :
    hr2l_00_odBoxOk 1
      ⟨357, 373, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_65 :
    hr2l_00_odBoxOk 1
      ⟨373, 389, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_66 :
    hr2l_00_odBoxOk 1
      ⟨389, 421, 16, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_67 :
    hr2l_00_odBoxOk 1
      ⟨421, 453, 16, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_68 :
    hr2l_00_odBoxOk 1
      ⟨453, 485, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_69 :
    hr2l_00_odBoxOk 1
      ⟨485, 517, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_70 :
    hr2l_00_odBoxOk 1
      ⟨517, 549, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_71 :
    hr2l_00_odBoxOk 1
      ⟨549, 581, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_72 :
    hr2l_00_odBoxOk 1
      ⟨581, 613, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_73 :
    hr2l_00_odBoxOk 1
      ⟨613, 645, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_74 :
    hr2l_00_odBoxOk 1
      ⟨645, 677, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_75 :
    hr2l_00_odBoxOk 1
      ⟨677, 709, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od1_76 :
    hr2l_00_odBoxOk 1
      ⟨709, 768, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem hr2l_00_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 1
      48 1 2 1 hr2l_00_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od1_76 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
