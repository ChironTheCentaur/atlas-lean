/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A30bCore

/-!
# Mixed Odd Chunk 8 for `[0.516,0.517]x[1.2725,1.275]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m8a_30b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_30b_od8_0 :
    m8a_30b_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_1 :
    m8a_30b_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_2 :
    m8a_30b_odBoxOk 8
      ⟨74, 75, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_3 :
    m8a_30b_odBoxOk 8
      ⟨150, 151, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_4 :
    m8a_30b_odBoxOk 8
      ⟨151, 152, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_5 :
    m8a_30b_odBoxOk 8
      ⟨152, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_6 :
    m8a_30b_odBoxOk 8
      ⟨153, 154, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_7 :
    m8a_30b_odBoxOk 8
      ⟨154, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_8 :
    m8a_30b_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_9 :
    m8a_30b_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_10 :
    m8a_30b_odBoxOk 8
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_11 :
    m8a_30b_odBoxOk 8
      ⟨158, 159, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_12 :
    m8a_30b_odBoxOk 8
      ⟨159, 160, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_13 :
    m8a_30b_odBoxOk 8
      ⟨160, 161, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_14 :
    m8a_30b_odBoxOk 8
      ⟨161, 162, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_15 :
    m8a_30b_odBoxOk 8
      ⟨81, 82, 8, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_16 :
    m8a_30b_odBoxOk 8
      ⟨82, 83, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_17 :
    m8a_30b_odBoxOk 8
      ⟨83, 84, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_18 :
    m8a_30b_odBoxOk 8
      ⟨84, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_19 :
    m8a_30b_odBoxOk 8
      ⟨85, 86, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_20 :
    m8a_30b_odBoxOk 8
      ⟨43, 44, 4, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_21 :
    m8a_30b_odBoxOk 8
      ⟨44, 45, 4, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_22 :
    m8a_30b_odBoxOk 8
      ⟨45, 46, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_23 :
    m8a_30b_odBoxOk 8
      ⟨46, 47, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_24 :
    m8a_30b_odBoxOk 8
      ⟨47, 48, 4, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_25 :
    m8a_30b_odBoxOk 8
      ⟨48, 49, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_26 :
    m8a_30b_odBoxOk 8
      ⟨49, 51, 4, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_27 :
    m8a_30b_odBoxOk 8
      ⟨51, 53, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_28 :
    m8a_30b_odBoxOk 8
      ⟨53, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_29 :
    m8a_30b_odBoxOk 8
      ⟨55, 57, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_30 :
    m8a_30b_odBoxOk 8
      ⟨57, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_31 :
    m8a_30b_odBoxOk 8
      ⟨59, 61, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_32 :
    m8a_30b_odBoxOk 8
      ⟨61, 63, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_33 :
    m8a_30b_odBoxOk 8
      ⟨63, 67, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_34 :
    m8a_30b_odBoxOk 8
      ⟨67, 71, 4, 32, 11, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_35 :
    m8a_30b_odBoxOk 8
      ⟨71, 75, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_36 :
    m8a_30b_odBoxOk 8
      ⟨75, 79, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_37 :
    m8a_30b_odBoxOk 8
      ⟨79, 83, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_38 :
    m8a_30b_odBoxOk 8
      ⟨83, 87, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_39 :
    m8a_30b_odBoxOk 8
      ⟨87, 95, 4, 27, 12, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_40 :
    m8a_30b_odBoxOk 8
      ⟨95, 103, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_41 :
    m8a_30b_odBoxOk 8
      ⟨103, 111, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_42 :
    m8a_30b_odBoxOk 8
      ⟨111, 119, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_43 :
    m8a_30b_odBoxOk 8
      ⟨119, 127, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_44 :
    m8a_30b_odBoxOk 8
      ⟨127, 135, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_45 :
    m8a_30b_odBoxOk 8
      ⟨135, 143, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_46 :
    m8a_30b_odBoxOk 8
      ⟨143, 159, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_47 :
    m8a_30b_odBoxOk 8
      ⟨159, 175, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_48 :
    m8a_30b_odBoxOk 8
      ⟨175, 191, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od8_49 :
    m8a_30b_odBoxOk 8
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m8a_30b_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_30b_pPos m8a_30b_pNeg m8a_30b_pPosCol m8a_30b_pNegCol
      1032 1034 2545 2550 2000 8
      48 1 9 1 m8a_30b_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od8_49 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
