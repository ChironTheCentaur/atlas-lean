/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi04Core

/-!
# Mixed Odd Chunk 2 for `[0.507,0.5075]x[1.255,1.2625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m4hi_04` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4hi_04_od3_0 :
    m4hi_04_odBoxOk 3
      ⟨64, 65, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_1 :
    m4hi_04_odBoxOk 3
      ⟨65, 66, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_2 :
    m4hi_04_odBoxOk 3
      ⟨66, 67, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_3 :
    m4hi_04_odBoxOk 3
      ⟨67, 68, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_4 :
    m4hi_04_odBoxOk 3
      ⟨68, 69, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_5 :
    m4hi_04_odBoxOk 3
      ⟨69, 70, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_6 :
    m4hi_04_odBoxOk 3
      ⟨70, 71, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_7 :
    m4hi_04_odBoxOk 3
      ⟨71, 72, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_8 :
    m4hi_04_odBoxOk 3
      ⟨72, 73, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_9 :
    m4hi_04_odBoxOk 3
      ⟨73, 74, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_10 :
    m4hi_04_odBoxOk 3
      ⟨74, 75, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_11 :
    m4hi_04_odBoxOk 3
      ⟨75, 76, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_12 :
    m4hi_04_odBoxOk 3
      ⟨76, 77, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_13 :
    m4hi_04_odBoxOk 3
      ⟨77, 78, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_14 :
    m4hi_04_odBoxOk 3
      ⟨78, 79, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_15 :
    m4hi_04_odBoxOk 3
      ⟨79, 80, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_16 :
    m4hi_04_odBoxOk 3
      ⟨80, 81, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_17 :
    m4hi_04_odBoxOk 3
      ⟨81, 82, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_18 :
    m4hi_04_odBoxOk 3
      ⟨41, 42, 8, 35, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_19 :
    m4hi_04_odBoxOk 3
      ⟨42, 43, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_20 :
    m4hi_04_odBoxOk 3
      ⟨43, 44, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_21 :
    m4hi_04_odBoxOk 3
      ⟨44, 45, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_22 :
    m4hi_04_odBoxOk 3
      ⟨45, 46, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_23 :
    m4hi_04_odBoxOk 3
      ⟨46, 47, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_24 :
    m4hi_04_odBoxOk 3
      ⟨47, 48, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_25 :
    m4hi_04_odBoxOk 3
      ⟨24, 25, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_26 :
    m4hi_04_odBoxOk 3
      ⟨25, 26, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_27 :
    m4hi_04_odBoxOk 3
      ⟨26, 27, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_28 :
    m4hi_04_odBoxOk 3
      ⟨27, 28, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_29 :
    m4hi_04_odBoxOk 3
      ⟨28, 29, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_30 :
    m4hi_04_odBoxOk 3
      ⟨29, 31, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_31 :
    m4hi_04_odBoxOk 3
      ⟨31, 33, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_32 :
    m4hi_04_odBoxOk 3
      ⟨33, 35, 4, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_33 :
    m4hi_04_odBoxOk 3
      ⟨35, 37, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_34 :
    m4hi_04_odBoxOk 3
      ⟨37, 39, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_35 :
    m4hi_04_odBoxOk 3
      ⟨39, 41, 4, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_36 :
    m4hi_04_odBoxOk 3
      ⟨41, 45, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_37 :
    m4hi_04_odBoxOk 3
      ⟨45, 49, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_38 :
    m4hi_04_odBoxOk 3
      ⟨49, 53, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_39 :
    m4hi_04_odBoxOk 3
      ⟨53, 57, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_40 :
    m4hi_04_odBoxOk 3
      ⟨57, 61, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_41 :
    m4hi_04_odBoxOk 3
      ⟨61, 69, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_42 :
    m4hi_04_odBoxOk 3
      ⟨69, 77, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_43 :
    m4hi_04_odBoxOk 3
      ⟨77, 85, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_44 :
    m4hi_04_odBoxOk 3
      ⟨85, 93, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_45 :
    m4hi_04_odBoxOk 3
      ⟨93, 101, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_46 :
    m4hi_04_odBoxOk 3
      ⟨101, 109, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_47 :
    m4hi_04_odBoxOk 3
      ⟨109, 125, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_48 :
    m4hi_04_odBoxOk 3
      ⟨125, 141, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_49 :
    m4hi_04_odBoxOk 3
      ⟨141, 157, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_04_od3_50 :
    m4hi_04_odBoxOk 3
      ⟨157, 160, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_04_od3_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_04_pPos m4hi_04_pNeg m4hi_04_pPosCol m4hi_04_pNegCol
      1014 1015 2510 2525 2000 3
      40 1 4 1 m4hi_04_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_04_od3_50 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
