/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A00bCore

/-!
# Mixed Odd Chunk 8 for `[0.515,0.516]x[1.2025,1.205]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m8a_00b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_00b_od8_0 :
    m8a_00b_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_1 :
    m8a_00b_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_2 :
    m8a_00b_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_3 :
    m8a_00b_odBoxOk 8
      ⟨75, 76, 8, 39, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_4 :
    m8a_00b_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_5 :
    m8a_00b_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_6 :
    m8a_00b_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_7 :
    m8a_00b_odBoxOk 8
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_8 :
    m8a_00b_odBoxOk 8
      ⟨156, 157, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_9 :
    m8a_00b_odBoxOk 8
      ⟨157, 158, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_10 :
    m8a_00b_odBoxOk 8
      ⟨79, 80, 8, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_11 :
    m8a_00b_odBoxOk 8
      ⟨80, 81, 8, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_12 :
    m8a_00b_odBoxOk 8
      ⟨81, 82, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_13 :
    m8a_00b_odBoxOk 8
      ⟨82, 83, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_14 :
    m8a_00b_odBoxOk 8
      ⟨83, 84, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_15 :
    m8a_00b_odBoxOk 8
      ⟨84, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_16 :
    m8a_00b_odBoxOk 8
      ⟨85, 87, 8, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_17 :
    m8a_00b_odBoxOk 8
      ⟨87, 89, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_18 :
    m8a_00b_odBoxOk 8
      ⟨89, 91, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_19 :
    m8a_00b_odBoxOk 8
      ⟨91, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_20 :
    m8a_00b_odBoxOk 8
      ⟨93, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_21 :
    m8a_00b_odBoxOk 8
      ⟨95, 97, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_22 :
    m8a_00b_odBoxOk 8
      ⟨97, 101, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_23 :
    m8a_00b_odBoxOk 8
      ⟨101, 105, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_24 :
    m8a_00b_odBoxOk 8
      ⟨105, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_25 :
    m8a_00b_odBoxOk 8
      ⟨109, 113, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_26 :
    m8a_00b_odBoxOk 8
      ⟨113, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_27 :
    m8a_00b_odBoxOk 8
      ⟨117, 121, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_28 :
    m8a_00b_odBoxOk 8
      ⟨121, 125, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_29 :
    m8a_00b_odBoxOk 8
      ⟨125, 133, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_30 :
    m8a_00b_odBoxOk 8
      ⟨133, 141, 8, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_31 :
    m8a_00b_odBoxOk 8
      ⟨141, 149, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_32 :
    m8a_00b_odBoxOk 8
      ⟨149, 157, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_33 :
    m8a_00b_odBoxOk 8
      ⟨157, 165, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_34 :
    m8a_00b_odBoxOk 8
      ⟨165, 173, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_35 :
    m8a_00b_odBoxOk 8
      ⟨173, 189, 8, 27, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_36 :
    m8a_00b_odBoxOk 8
      ⟨189, 205, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_37 :
    m8a_00b_odBoxOk 8
      ⟨205, 221, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_38 :
    m8a_00b_odBoxOk 8
      ⟨221, 237, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_39 :
    m8a_00b_odBoxOk 8
      ⟨237, 253, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_40 :
    m8a_00b_odBoxOk 8
      ⟨253, 269, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_41 :
    m8a_00b_odBoxOk 8
      ⟨269, 285, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_42 :
    m8a_00b_odBoxOk 8
      ⟨285, 317, 8, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_43 :
    m8a_00b_odBoxOk 8
      ⟨317, 349, 8, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_44 :
    m8a_00b_odBoxOk 8
      ⟨349, 381, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_00b_od8_45 :
    m8a_00b_odBoxOk 8
      ⟨381, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m8a_00b_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_00b_pPos m8a_00b_pNeg m8a_00b_pPosCol m8a_00b_pNegCol
      1030 1032 2405 2410 2000 8
      48 1 9 1 m8a_00b_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_00b_od8_45 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
