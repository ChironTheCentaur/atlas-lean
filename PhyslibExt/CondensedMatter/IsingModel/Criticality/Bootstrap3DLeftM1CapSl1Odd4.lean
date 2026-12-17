/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl1Core

/-!
# Mixed Odd Continuum Chunk 4 for `[0.501828125, 0.501875] x [1.1055, 1.1205]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `lm1CapSl1` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1CapSl1_od4_0 :
    lm1CapSl1_odBoxOk 4 ⟨40, 41, 8, 35, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_1 :
    lm1CapSl1_odBoxOk 4 ⟨41, 42, 8, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_2 :
    lm1CapSl1_odBoxOk 4 ⟨42, 43, 8, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_3 :
    lm1CapSl1_odBoxOk 4 ⟨43, 44, 8, 35, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_4 :
    lm1CapSl1_odBoxOk 4 ⟨88, 89, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_5 :
    lm1CapSl1_odBoxOk 4 ⟨89, 90, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_6 :
    lm1CapSl1_odBoxOk 4 ⟨90, 91, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_7 :
    lm1CapSl1_odBoxOk 4 ⟨91, 92, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_8 :
    lm1CapSl1_odBoxOk 4 ⟨92, 93, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_9 :
    lm1CapSl1_odBoxOk 4 ⟨93, 94, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_10 :
    lm1CapSl1_odBoxOk 4 ⟨94, 95, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_11 :
    lm1CapSl1_odBoxOk 4 ⟨95, 96, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_12 :
    lm1CapSl1_odBoxOk 4 ⟨96, 97, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_13 :
    lm1CapSl1_odBoxOk 4 ⟨97, 99, 16, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_14 :
    lm1CapSl1_odBoxOk 4 ⟨99, 101, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_15 :
    lm1CapSl1_odBoxOk 4 ⟨101, 103, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_16 :
    lm1CapSl1_odBoxOk 4 ⟨103, 105, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_17 :
    lm1CapSl1_odBoxOk 4 ⟨105, 109, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_18 :
    lm1CapSl1_odBoxOk 4 ⟨109, 113, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_19 :
    lm1CapSl1_odBoxOk 4 ⟨113, 117, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_20 :
    lm1CapSl1_odBoxOk 4 ⟨117, 121, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_21 :
    lm1CapSl1_odBoxOk 4 ⟨121, 125, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_22 :
    lm1CapSl1_odBoxOk 4 ⟨125, 129, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_23 :
    lm1CapSl1_odBoxOk 4 ⟨129, 137, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_24 :
    lm1CapSl1_odBoxOk 4 ⟨137, 145, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_25 :
    lm1CapSl1_odBoxOk 4 ⟨145, 153, 16, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_26 :
    lm1CapSl1_odBoxOk 4 ⟨153, 161, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_27 :
    lm1CapSl1_odBoxOk 4 ⟨161, 169, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_28 :
    lm1CapSl1_odBoxOk 4 ⟨169, 177, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_29 :
    lm1CapSl1_odBoxOk 4 ⟨177, 185, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_30 :
    lm1CapSl1_odBoxOk 4 ⟨185, 201, 16, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_31 :
    lm1CapSl1_odBoxOk 4 ⟨201, 217, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_32 :
    lm1CapSl1_odBoxOk 4 ⟨217, 233, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_33 :
    lm1CapSl1_odBoxOk 4 ⟨233, 249, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_34 :
    lm1CapSl1_odBoxOk 4 ⟨249, 265, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_35 :
    lm1CapSl1_odBoxOk 4 ⟨265, 281, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_36 :
    lm1CapSl1_odBoxOk 4 ⟨281, 297, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_37 :
    lm1CapSl1_odBoxOk 4 ⟨297, 313, 16, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_38 :
    lm1CapSl1_odBoxOk 4 ⟨313, 329, 16, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_39 :
    lm1CapSl1_odBoxOk 4 ⟨329, 361, 16, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_40 :
    lm1CapSl1_odBoxOk 4 ⟨361, 393, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_41 :
    lm1CapSl1_odBoxOk 4 ⟨393, 425, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_42 :
    lm1CapSl1_odBoxOk 4 ⟨425, 457, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_43 :
    lm1CapSl1_odBoxOk 4 ⟨457, 489, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_44 :
    lm1CapSl1_odBoxOk 4 ⟨489, 521, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_45 :
    lm1CapSl1_odBoxOk 4 ⟨521, 553, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_46 :
    lm1CapSl1_odBoxOk 4 ⟨553, 585, 16, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_od4_47 :
    lm1CapSl1_odBoxOk 4 ⟨585, 640, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm1CapSl1_od4_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl1_pPos lm1CapSl1_pNeg
      lm1CapSl1_pPosCol lm1CapSl1_pNegCol 32117 32120 70752 71712 64000 4
      40 1 5 1 lm1CapSl1_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_od4_47 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
