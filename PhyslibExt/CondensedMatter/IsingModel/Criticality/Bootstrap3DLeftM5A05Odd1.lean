/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A05Core

/-!
# Mixed Odd Chunk 1 for `[0.509,0.5105]x[1.2,1.21]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m5a_05` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_05_od1_0 :
    m5a_05_odBoxOk 1
      ⟨32, 33, 16, 38, 10, 4, true⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_1 :
    m5a_05_odBoxOk 1
      ⟨33, 34, 16, 38, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_2 :
    m5a_05_odBoxOk 1
      ⟨34, 35, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_3 :
    m5a_05_odBoxOk 1
      ⟨35, 36, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_4 :
    m5a_05_odBoxOk 1
      ⟨36, 37, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_5 :
    m5a_05_odBoxOk 1
      ⟨37, 39, 16, 38, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_6 :
    m5a_05_odBoxOk 1
      ⟨39, 41, 16, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_7 :
    m5a_05_odBoxOk 1
      ⟨41, 42, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_8 :
    m5a_05_odBoxOk 1
      ⟨42, 43, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_9 :
    m5a_05_odBoxOk 1
      ⟨43, 44, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_10 :
    m5a_05_odBoxOk 1
      ⟨22, 23, 8, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_11 :
    m5a_05_odBoxOk 1
      ⟨23, 24, 8, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_12 :
    m5a_05_odBoxOk 1
      ⟨24, 25, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_13 :
    m5a_05_odBoxOk 1
      ⟨25, 26, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_14 :
    m5a_05_odBoxOk 1
      ⟨26, 27, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_15 :
    m5a_05_odBoxOk 1
      ⟨27, 28, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_16 :
    m5a_05_odBoxOk 1
      ⟨28, 29, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_17 :
    m5a_05_odBoxOk 1
      ⟨29, 30, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_18 :
    m5a_05_odBoxOk 1
      ⟨30, 31, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_19 :
    m5a_05_odBoxOk 1
      ⟨31, 33, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_20 :
    m5a_05_odBoxOk 1
      ⟨33, 35, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_21 :
    m5a_05_odBoxOk 1
      ⟨35, 37, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_22 :
    m5a_05_odBoxOk 1
      ⟨37, 39, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_23 :
    m5a_05_odBoxOk 1
      ⟨39, 41, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_24 :
    m5a_05_odBoxOk 1
      ⟨41, 43, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_25 :
    m5a_05_odBoxOk 1
      ⟨43, 45, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_26 :
    m5a_05_odBoxOk 1
      ⟨45, 47, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_27 :
    m5a_05_odBoxOk 1
      ⟨47, 49, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_28 :
    m5a_05_odBoxOk 1
      ⟨49, 51, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_29 :
    m5a_05_odBoxOk 1
      ⟨51, 53, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_30 :
    m5a_05_odBoxOk 1
      ⟨53, 55, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_31 :
    m5a_05_odBoxOk 1
      ⟨55, 57, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_32 :
    m5a_05_odBoxOk 1
      ⟨57, 59, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_33 :
    m5a_05_odBoxOk 1
      ⟨59, 61, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_34 :
    m5a_05_odBoxOk 1
      ⟨61, 63, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_35 :
    m5a_05_odBoxOk 1
      ⟨63, 65, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_36 :
    m5a_05_odBoxOk 1
      ⟨65, 67, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_37 :
    m5a_05_odBoxOk 1
      ⟨67, 69, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_38 :
    m5a_05_odBoxOk 1
      ⟨69, 71, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_39 :
    m5a_05_odBoxOk 1
      ⟨71, 73, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_40 :
    m5a_05_odBoxOk 1
      ⟨73, 75, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_41 :
    m5a_05_odBoxOk 1
      ⟨75, 79, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_42 :
    m5a_05_odBoxOk 1
      ⟨79, 83, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_43 :
    m5a_05_odBoxOk 1
      ⟨83, 87, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_44 :
    m5a_05_odBoxOk 1
      ⟨87, 91, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_45 :
    m5a_05_odBoxOk 1
      ⟨91, 95, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_46 :
    m5a_05_odBoxOk 1
      ⟨95, 103, 8, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_47 :
    m5a_05_odBoxOk 1
      ⟨103, 111, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_48 :
    m5a_05_odBoxOk 1
      ⟨111, 119, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_49 :
    m5a_05_odBoxOk 1
      ⟨119, 127, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_50 :
    m5a_05_odBoxOk 1
      ⟨127, 135, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_51 :
    m5a_05_odBoxOk 1
      ⟨135, 143, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_52 :
    m5a_05_odBoxOk 1
      ⟨143, 159, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_53 :
    m5a_05_odBoxOk 1
      ⟨159, 175, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_54 :
    m5a_05_odBoxOk 1
      ⟨175, 191, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_55 :
    m5a_05_odBoxOk 1
      ⟨191, 207, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_56 :
    m5a_05_odBoxOk 1
      ⟨207, 223, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_57 :
    m5a_05_odBoxOk 1
      ⟨223, 239, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_58 :
    m5a_05_odBoxOk 1
      ⟨239, 271, 8, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_59 :
    m5a_05_odBoxOk 1
      ⟨271, 303, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_05_od1_60 :
    m5a_05_odBoxOk 1
      ⟨303, 320, 8, 3, 2, 0, false⟩ = true := by
  decide +kernel
theorem m5a_05_od1_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_05_pPos m5a_05_pNeg m5a_05_pPosCol m5a_05_pNegCol
      1018 1021 2400 2420 2000 1
      40 1 2 1 m5a_05_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_05_od1_60 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
