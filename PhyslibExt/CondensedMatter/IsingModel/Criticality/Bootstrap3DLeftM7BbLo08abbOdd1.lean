/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo08abbCore

/-!
# Mixed Odd Chunk 1 for `[0.51425,0.515]x[1.343438,1.344375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m7bblo_08abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bblo_08abb_od1_0 :
    m7bblo_08abb_odBoxOk 1
      ⟨16, 17, 8, 46, 10, 4, true⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_1 :
    m7bblo_08abb_odBoxOk 1
      ⟨17, 18, 8, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_2 :
    m7bblo_08abb_odBoxOk 1
      ⟨18, 19, 8, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_3 :
    m7bblo_08abb_odBoxOk 1
      ⟨19, 20, 8, 46, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_4 :
    m7bblo_08abb_odBoxOk 1
      ⟨20, 21, 8, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_5 :
    m7bblo_08abb_odBoxOk 1
      ⟨21, 22, 8, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_6 :
    m7bblo_08abb_odBoxOk 1
      ⟨22, 23, 8, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_7 :
    m7bblo_08abb_odBoxOk 1
      ⟨23, 24, 8, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_8 :
    m7bblo_08abb_odBoxOk 1
      ⟨24, 25, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_9 :
    m7bblo_08abb_odBoxOk 1
      ⟨25, 26, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_10 :
    m7bblo_08abb_odBoxOk 1
      ⟨26, 27, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_11 :
    m7bblo_08abb_odBoxOk 1
      ⟨27, 28, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_12 :
    m7bblo_08abb_odBoxOk 1
      ⟨28, 29, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_13 :
    m7bblo_08abb_odBoxOk 1
      ⟨29, 30, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_14 :
    m7bblo_08abb_odBoxOk 1
      ⟨30, 31, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_15 :
    m7bblo_08abb_odBoxOk 1
      ⟨31, 32, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_16 :
    m7bblo_08abb_odBoxOk 1
      ⟨32, 33, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_17 :
    m7bblo_08abb_odBoxOk 1
      ⟨33, 34, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_18 :
    m7bblo_08abb_odBoxOk 1
      ⟨34, 35, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_19 :
    m7bblo_08abb_odBoxOk 1
      ⟨35, 36, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_20 :
    m7bblo_08abb_odBoxOk 1
      ⟨36, 37, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_21 :
    m7bblo_08abb_odBoxOk 1
      ⟨37, 38, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_22 :
    m7bblo_08abb_odBoxOk 1
      ⟨38, 39, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_23 :
    m7bblo_08abb_odBoxOk 1
      ⟨39, 40, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_24 :
    m7bblo_08abb_odBoxOk 1
      ⟨40, 41, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_25 :
    m7bblo_08abb_odBoxOk 1
      ⟨41, 42, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_26 :
    m7bblo_08abb_odBoxOk 1
      ⟨21, 22, 4, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_27 :
    m7bblo_08abb_odBoxOk 1
      ⟨22, 23, 4, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_28 :
    m7bblo_08abb_odBoxOk 1
      ⟨23, 24, 4, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_29 :
    m7bblo_08abb_odBoxOk 1
      ⟨24, 25, 4, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_30 :
    m7bblo_08abb_odBoxOk 1
      ⟨25, 26, 4, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_31 :
    m7bblo_08abb_odBoxOk 1
      ⟨26, 27, 4, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_32 :
    m7bblo_08abb_odBoxOk 1
      ⟨27, 28, 4, 42, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_33 :
    m7bblo_08abb_odBoxOk 1
      ⟨28, 29, 4, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_34 :
    m7bblo_08abb_odBoxOk 1
      ⟨29, 30, 4, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_35 :
    m7bblo_08abb_odBoxOk 1
      ⟨15, 16, 2, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_36 :
    m7bblo_08abb_odBoxOk 1
      ⟨16, 17, 2, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_37 :
    m7bblo_08abb_odBoxOk 1
      ⟨17, 18, 2, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_38 :
    m7bblo_08abb_odBoxOk 1
      ⟨18, 19, 2, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_39 :
    m7bblo_08abb_odBoxOk 1
      ⟨19, 20, 2, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_40 :
    m7bblo_08abb_odBoxOk 1
      ⟨20, 21, 2, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_41 :
    m7bblo_08abb_odBoxOk 1
      ⟨21, 22, 2, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_42 :
    m7bblo_08abb_odBoxOk 1
      ⟨22, 23, 2, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_43 :
    m7bblo_08abb_odBoxOk 1
      ⟨23, 24, 2, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_44 :
    m7bblo_08abb_odBoxOk 1
      ⟨12, 13, 1, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_45 :
    m7bblo_08abb_odBoxOk 1
      ⟨13, 14, 1, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_46 :
    m7bblo_08abb_odBoxOk 1
      ⟨14, 15, 1, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_47 :
    m7bblo_08abb_odBoxOk 1
      ⟨15, 16, 1, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_48 :
    m7bblo_08abb_odBoxOk 1
      ⟨16, 17, 1, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_49 :
    m7bblo_08abb_odBoxOk 1
      ⟨17, 18, 1, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_50 :
    m7bblo_08abb_odBoxOk 1
      ⟨18, 19, 1, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_51 :
    m7bblo_08abb_odBoxOk 1
      ⟨19, 20, 1, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_52 :
    m7bblo_08abb_odBoxOk 1
      ⟨20, 22, 1, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_53 :
    m7bblo_08abb_odBoxOk 1
      ⟨22, 24, 1, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_54 :
    m7bblo_08abb_odBoxOk 1
      ⟨24, 26, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_55 :
    m7bblo_08abb_odBoxOk 1
      ⟨26, 28, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_56 :
    m7bblo_08abb_odBoxOk 1
      ⟨28, 30, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_57 :
    m7bblo_08abb_odBoxOk 1
      ⟨30, 32, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_58 :
    m7bblo_08abb_odBoxOk 1
      ⟨32, 34, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_59 :
    m7bblo_08abb_odBoxOk 1
      ⟨34, 36, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_60 :
    m7bblo_08abb_odBoxOk 1
      ⟨36, 40, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_61 :
    m7bblo_08abb_odBoxOk 1
      ⟨40, 44, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08abb_od1_62 :
    m7bblo_08abb_odBoxOk 1
      ⟨44, 48, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m7bblo_08abb_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_08abb_pPos m7bblo_08abb_pNeg m7bblo_08abb_pPosCol m7bblo_08abb_pNegCol
      8228 8240 21495 21510 16000 1
      48 1 2 1 m7bblo_08abb_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08abb_od1_62 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
