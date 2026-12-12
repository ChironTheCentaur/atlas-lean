/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A18baCore

/-!
# Mixed Odd Chunk 8 for `[0.516,0.517]x[1.2125,1.21375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m8a_18ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_18ba_od8_0 :
    m8a_18ba_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_1 :
    m8a_18ba_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_2 :
    m8a_18ba_odBoxOk 8
      ⟨74, 75, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_3 :
    m8a_18ba_odBoxOk 8
      ⟨75, 76, 8, 39, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_4 :
    m8a_18ba_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_5 :
    m8a_18ba_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_6 :
    m8a_18ba_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_7 :
    m8a_18ba_odBoxOk 8
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_8 :
    m8a_18ba_odBoxOk 8
      ⟨156, 157, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_9 :
    m8a_18ba_odBoxOk 8
      ⟨157, 158, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_10 :
    m8a_18ba_odBoxOk 8
      ⟨158, 159, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_11 :
    m8a_18ba_odBoxOk 8
      ⟨159, 161, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_12 :
    m8a_18ba_odBoxOk 8
      ⟨161, 163, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_13 :
    m8a_18ba_odBoxOk 8
      ⟨163, 165, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_14 :
    m8a_18ba_odBoxOk 8
      ⟨165, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_15 :
    m8a_18ba_odBoxOk 8
      ⟨167, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_16 :
    m8a_18ba_odBoxOk 8
      ⟨169, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_17 :
    m8a_18ba_odBoxOk 8
      ⟨171, 175, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_18 :
    m8a_18ba_odBoxOk 8
      ⟨175, 179, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_19 :
    m8a_18ba_odBoxOk 8
      ⟨179, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_20 :
    m8a_18ba_odBoxOk 8
      ⟨183, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_21 :
    m8a_18ba_odBoxOk 8
      ⟨187, 191, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_22 :
    m8a_18ba_odBoxOk 8
      ⟨191, 195, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_23 :
    m8a_18ba_odBoxOk 8
      ⟨195, 203, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_24 :
    m8a_18ba_odBoxOk 8
      ⟨203, 211, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_25 :
    m8a_18ba_odBoxOk 8
      ⟨211, 219, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_26 :
    m8a_18ba_odBoxOk 8
      ⟨219, 227, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_27 :
    m8a_18ba_odBoxOk 8
      ⟨227, 235, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_28 :
    m8a_18ba_odBoxOk 8
      ⟨235, 243, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_29 :
    m8a_18ba_odBoxOk 8
      ⟨243, 251, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_30 :
    m8a_18ba_odBoxOk 8
      ⟨251, 267, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_31 :
    m8a_18ba_odBoxOk 8
      ⟨267, 283, 16, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_32 :
    m8a_18ba_odBoxOk 8
      ⟨283, 299, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_33 :
    m8a_18ba_odBoxOk 8
      ⟨299, 315, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_34 :
    m8a_18ba_odBoxOk 8
      ⟨315, 331, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_35 :
    m8a_18ba_odBoxOk 8
      ⟨331, 347, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_36 :
    m8a_18ba_odBoxOk 8
      ⟨347, 379, 16, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_37 :
    m8a_18ba_odBoxOk 8
      ⟨379, 411, 16, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_38 :
    m8a_18ba_odBoxOk 8
      ⟨411, 443, 16, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_39 :
    m8a_18ba_odBoxOk 8
      ⟨443, 475, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_40 :
    m8a_18ba_odBoxOk 8
      ⟨475, 507, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_41 :
    m8a_18ba_odBoxOk 8
      ⟨507, 539, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_42 :
    m8a_18ba_odBoxOk 8
      ⟨539, 571, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_43 :
    m8a_18ba_odBoxOk 8
      ⟨571, 635, 16, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_44 :
    m8a_18ba_odBoxOk 8
      ⟨635, 699, 16, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_45 :
    m8a_18ba_odBoxOk 8
      ⟨699, 763, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od8_46 :
    m8a_18ba_odBoxOk 8
      ⟨763, 768, 16, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m8a_18ba_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_18ba_pPos m8a_18ba_pNeg m8a_18ba_pPosCol m8a_18ba_pNegCol
      2064 2068 4850 4855 4000 8
      48 1 9 1 m8a_18ba_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od8_46 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
