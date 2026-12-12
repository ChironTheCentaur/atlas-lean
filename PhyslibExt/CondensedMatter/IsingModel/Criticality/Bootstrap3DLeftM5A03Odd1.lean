/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A03Core

/-!
# Mixed Odd Chunk 1 for `[0.509,0.5105]x[1.18,1.19]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m5a_03` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_03_od1_0 :
    m5a_03_odBoxOk 1
      ⟨32, 33, 16, 38, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_1 :
    m5a_03_odBoxOk 1
      ⟨33, 34, 16, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_2 :
    m5a_03_odBoxOk 1
      ⟨34, 35, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_3 :
    m5a_03_odBoxOk 1
      ⟨35, 36, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_4 :
    m5a_03_odBoxOk 1
      ⟨36, 37, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_5 :
    m5a_03_odBoxOk 1
      ⟨37, 39, 16, 38, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_6 :
    m5a_03_odBoxOk 1
      ⟨39, 41, 16, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_7 :
    m5a_03_odBoxOk 1
      ⟨41, 42, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_8 :
    m5a_03_odBoxOk 1
      ⟨42, 43, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_9 :
    m5a_03_odBoxOk 1
      ⟨43, 44, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_10 :
    m5a_03_odBoxOk 1
      ⟨22, 23, 8, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_11 :
    m5a_03_odBoxOk 1
      ⟨23, 24, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_12 :
    m5a_03_odBoxOk 1
      ⟨24, 25, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_13 :
    m5a_03_odBoxOk 1
      ⟨25, 26, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_14 :
    m5a_03_odBoxOk 1
      ⟨26, 27, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_15 :
    m5a_03_odBoxOk 1
      ⟨27, 28, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_16 :
    m5a_03_odBoxOk 1
      ⟨28, 29, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_17 :
    m5a_03_odBoxOk 1
      ⟨29, 30, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_18 :
    m5a_03_odBoxOk 1
      ⟨15, 16, 4, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_19 :
    m5a_03_odBoxOk 1
      ⟨16, 17, 4, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_20 :
    m5a_03_odBoxOk 1
      ⟨17, 18, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_21 :
    m5a_03_odBoxOk 1
      ⟨18, 19, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_22 :
    m5a_03_odBoxOk 1
      ⟨19, 20, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_23 :
    m5a_03_odBoxOk 1
      ⟨20, 21, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_24 :
    m5a_03_odBoxOk 1
      ⟨21, 22, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_25 :
    m5a_03_odBoxOk 1
      ⟨22, 23, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_26 :
    m5a_03_odBoxOk 1
      ⟨23, 24, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_27 :
    m5a_03_odBoxOk 1
      ⟨24, 25, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_28 :
    m5a_03_odBoxOk 1
      ⟨25, 26, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_29 :
    m5a_03_odBoxOk 1
      ⟨26, 27, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_30 :
    m5a_03_odBoxOk 1
      ⟨27, 28, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_31 :
    m5a_03_odBoxOk 1
      ⟨28, 29, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_32 :
    m5a_03_odBoxOk 1
      ⟨29, 30, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_33 :
    m5a_03_odBoxOk 1
      ⟨30, 31, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_34 :
    m5a_03_odBoxOk 1
      ⟨31, 32, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_35 :
    m5a_03_odBoxOk 1
      ⟨32, 33, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_36 :
    m5a_03_odBoxOk 1
      ⟨33, 34, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_37 :
    m5a_03_odBoxOk 1
      ⟨34, 35, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_38 :
    m5a_03_odBoxOk 1
      ⟨35, 36, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_39 :
    m5a_03_odBoxOk 1
      ⟨36, 37, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_40 :
    m5a_03_odBoxOk 1
      ⟨37, 39, 4, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_41 :
    m5a_03_odBoxOk 1
      ⟨39, 41, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_42 :
    m5a_03_odBoxOk 1
      ⟨41, 43, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_43 :
    m5a_03_odBoxOk 1
      ⟨43, 45, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_44 :
    m5a_03_odBoxOk 1
      ⟨45, 47, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_45 :
    m5a_03_odBoxOk 1
      ⟨47, 51, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_46 :
    m5a_03_odBoxOk 1
      ⟨51, 55, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_47 :
    m5a_03_odBoxOk 1
      ⟨55, 59, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_48 :
    m5a_03_odBoxOk 1
      ⟨59, 63, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_49 :
    m5a_03_odBoxOk 1
      ⟨63, 67, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_50 :
    m5a_03_odBoxOk 1
      ⟨67, 71, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_51 :
    m5a_03_odBoxOk 1
      ⟨71, 79, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_52 :
    m5a_03_odBoxOk 1
      ⟨79, 87, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_53 :
    m5a_03_odBoxOk 1
      ⟨87, 95, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_54 :
    m5a_03_odBoxOk 1
      ⟨95, 103, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_55 :
    m5a_03_odBoxOk 1
      ⟨103, 111, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_56 :
    m5a_03_odBoxOk 1
      ⟨111, 119, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_57 :
    m5a_03_odBoxOk 1
      ⟨119, 135, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_58 :
    m5a_03_odBoxOk 1
      ⟨135, 151, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od1_59 :
    m5a_03_odBoxOk 1
      ⟨151, 160, 4, 3, 2, 0, false⟩ = true := by
  decide +kernel
theorem m5a_03_od1_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_03_pPos m5a_03_pNeg m5a_03_pPosCol m5a_03_pNegCol
      1018 1021 2360 2380 2000 1
      40 1 2 1 m5a_03_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od1_59 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
