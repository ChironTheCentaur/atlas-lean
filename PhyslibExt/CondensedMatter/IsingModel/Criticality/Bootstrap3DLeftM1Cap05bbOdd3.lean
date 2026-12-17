/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Cap05bbCore

/-!
# Mixed Odd Continuum Chunk 3 for `[0.501875, 0.5030] x [1.147375, 1.1500]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `lm1Cap05bb` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Cap05bb_od3_0 :
    lm1Cap05bb_odBoxOk 3 ⟨128, 129, 32, 36, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_1 :
    lm1Cap05bb_odBoxOk 3 ⟨129, 130, 32, 36, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_2 :
    lm1Cap05bb_odBoxOk 3 ⟨65, 66, 16, 36, 12, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_3 :
    lm1Cap05bb_odBoxOk 3 ⟨66, 67, 16, 36, 12, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_4 :
    lm1Cap05bb_odBoxOk 3 ⟨67, 68, 16, 36, 13, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_5 :
    lm1Cap05bb_odBoxOk 3 ⟨136, 137, 32, 36, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_6 :
    lm1Cap05bb_odBoxOk 3 ⟨137, 138, 32, 36, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_7 :
    lm1Cap05bb_odBoxOk 3 ⟨69, 70, 16, 36, 13, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_8 :
    lm1Cap05bb_odBoxOk 3 ⟨70, 71, 16, 36, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_9 :
    lm1Cap05bb_odBoxOk 3 ⟨71, 72, 16, 36, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_10 :
    lm1Cap05bb_odBoxOk 3 ⟨144, 145, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_11 :
    lm1Cap05bb_odBoxOk 3 ⟨145, 146, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_12 :
    lm1Cap05bb_odBoxOk 3 ⟨73, 74, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_13 :
    lm1Cap05bb_odBoxOk 3 ⟨74, 75, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_14 :
    lm1Cap05bb_odBoxOk 3 ⟨75, 76, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_15 :
    lm1Cap05bb_odBoxOk 3 ⟨76, 77, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_16 :
    lm1Cap05bb_odBoxOk 3 ⟨77, 78, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_17 :
    lm1Cap05bb_odBoxOk 3 ⟨39, 40, 8, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_18 :
    lm1Cap05bb_odBoxOk 3 ⟨40, 41, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_19 :
    lm1Cap05bb_odBoxOk 3 ⟨41, 42, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_20 :
    lm1Cap05bb_odBoxOk 3 ⟨42, 43, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_21 :
    lm1Cap05bb_odBoxOk 3 ⟨43, 44, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_22 :
    lm1Cap05bb_odBoxOk 3 ⟨44, 45, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_23 :
    lm1Cap05bb_odBoxOk 3 ⟨45, 46, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_24 :
    lm1Cap05bb_odBoxOk 3 ⟨23, 24, 4, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_25 :
    lm1Cap05bb_odBoxOk 3 ⟨24, 25, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_26 :
    lm1Cap05bb_odBoxOk 3 ⟨25, 26, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_27 :
    lm1Cap05bb_odBoxOk 3 ⟨26, 27, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_28 :
    lm1Cap05bb_odBoxOk 3 ⟨27, 28, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_29 :
    lm1Cap05bb_odBoxOk 3 ⟨28, 29, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_30 :
    lm1Cap05bb_odBoxOk 3 ⟨29, 30, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_31 :
    lm1Cap05bb_odBoxOk 3 ⟨30, 31, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_32 :
    lm1Cap05bb_odBoxOk 3 ⟨31, 32, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_33 :
    lm1Cap05bb_odBoxOk 3 ⟨32, 33, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_34 :
    lm1Cap05bb_odBoxOk 3 ⟨33, 34, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_35 :
    lm1Cap05bb_odBoxOk 3 ⟨34, 35, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_36 :
    lm1Cap05bb_odBoxOk 3 ⟨35, 36, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_37 :
    lm1Cap05bb_odBoxOk 3 ⟨18, 19, 2, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_38 :
    lm1Cap05bb_odBoxOk 3 ⟨19, 20, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_39 :
    lm1Cap05bb_odBoxOk 3 ⟨20, 21, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_40 :
    lm1Cap05bb_odBoxOk 3 ⟨21, 22, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_41 :
    lm1Cap05bb_odBoxOk 3 ⟨22, 23, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_42 :
    lm1Cap05bb_odBoxOk 3 ⟨23, 24, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_43 :
    lm1Cap05bb_odBoxOk 3 ⟨24, 25, 2, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_44 :
    lm1Cap05bb_odBoxOk 3 ⟨25, 27, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_45 :
    lm1Cap05bb_odBoxOk 3 ⟨27, 29, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_46 :
    lm1Cap05bb_odBoxOk 3 ⟨29, 31, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_47 :
    lm1Cap05bb_odBoxOk 3 ⟨31, 33, 2, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_48 :
    lm1Cap05bb_odBoxOk 3 ⟨33, 35, 2, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_49 :
    lm1Cap05bb_odBoxOk 3 ⟨35, 37, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_50 :
    lm1Cap05bb_odBoxOk 3 ⟨37, 41, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_51 :
    lm1Cap05bb_odBoxOk 3 ⟨41, 45, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_52 :
    lm1Cap05bb_odBoxOk 3 ⟨45, 49, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_53 :
    lm1Cap05bb_odBoxOk 3 ⟨49, 53, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_54 :
    lm1Cap05bb_odBoxOk 3 ⟨53, 57, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_55 :
    lm1Cap05bb_odBoxOk 3 ⟨57, 61, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_56 :
    lm1Cap05bb_odBoxOk 3 ⟨61, 65, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_57 :
    lm1Cap05bb_odBoxOk 3 ⟨65, 73, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od3_58 :
    lm1Cap05bb_odBoxOk 3 ⟨73, 80, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm1Cap05bb_od3_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap05bb_pPos lm1Cap05bb_pNeg
      lm1Cap05bb_pPosCol lm1Cap05bb_pNegCol 4015 4024 9179 9200 8000 3
      40 1 4 1 lm1Cap05bb_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od3_58 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
