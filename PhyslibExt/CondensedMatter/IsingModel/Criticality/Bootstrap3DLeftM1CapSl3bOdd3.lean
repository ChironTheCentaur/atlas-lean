/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl3bCore

/-!
# Mixed Odd Continuum Chunk 3 for `[0.501828125, 0.501875] x [1.1450, 1.1500]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `lm1CapSl3b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1CapSl3b_od3_0 :
    lm1CapSl3b_odBoxOk 3 ⟨128, 129, 32, 36, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_1 :
    lm1CapSl3b_odBoxOk 3 ⟨129, 131, 32, 36, 12, 4, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_2 :
    lm1CapSl3b_odBoxOk 3 ⟨131, 133, 32, 36, 12, 4, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_3 :
    lm1CapSl3b_odBoxOk 3 ⟨133, 135, 32, 36, 12, 4, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_4 :
    lm1CapSl3b_odBoxOk 3 ⟨135, 137, 32, 36, 12, 4, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_5 :
    lm1CapSl3b_odBoxOk 3 ⟨137, 139, 32, 36, 12, 4, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_6 :
    lm1CapSl3b_odBoxOk 3 ⟨139, 141, 32, 36, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_7 :
    lm1CapSl3b_odBoxOk 3 ⟨141, 143, 32, 36, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_8 :
    lm1CapSl3b_odBoxOk 3 ⟨143, 145, 32, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_9 :
    lm1CapSl3b_odBoxOk 3 ⟨145, 147, 32, 36, 12, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_10 :
    lm1CapSl3b_odBoxOk 3 ⟨147, 149, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_11 :
    lm1CapSl3b_odBoxOk 3 ⟨149, 151, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_12 :
    lm1CapSl3b_odBoxOk 3 ⟨151, 153, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_13 :
    lm1CapSl3b_odBoxOk 3 ⟨153, 155, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_14 :
    lm1CapSl3b_odBoxOk 3 ⟨155, 159, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_15 :
    lm1CapSl3b_odBoxOk 3 ⟨159, 163, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_16 :
    lm1CapSl3b_odBoxOk 3 ⟨163, 167, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_17 :
    lm1CapSl3b_odBoxOk 3 ⟨167, 171, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_18 :
    lm1CapSl3b_odBoxOk 3 ⟨171, 175, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_19 :
    lm1CapSl3b_odBoxOk 3 ⟨175, 179, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_20 :
    lm1CapSl3b_odBoxOk 3 ⟨179, 183, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_21 :
    lm1CapSl3b_odBoxOk 3 ⟨183, 187, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_22 :
    lm1CapSl3b_odBoxOk 3 ⟨187, 195, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_23 :
    lm1CapSl3b_odBoxOk 3 ⟨195, 203, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_24 :
    lm1CapSl3b_odBoxOk 3 ⟨203, 211, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_25 :
    lm1CapSl3b_odBoxOk 3 ⟨211, 219, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_26 :
    lm1CapSl3b_odBoxOk 3 ⟨219, 227, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_27 :
    lm1CapSl3b_odBoxOk 3 ⟨227, 235, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_28 :
    lm1CapSl3b_odBoxOk 3 ⟨235, 243, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_29 :
    lm1CapSl3b_odBoxOk 3 ⟨243, 251, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_30 :
    lm1CapSl3b_odBoxOk 3 ⟨251, 259, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_31 :
    lm1CapSl3b_odBoxOk 3 ⟨259, 267, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_32 :
    lm1CapSl3b_odBoxOk 3 ⟨267, 275, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_33 :
    lm1CapSl3b_odBoxOk 3 ⟨275, 283, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_34 :
    lm1CapSl3b_odBoxOk 3 ⟨283, 291, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_35 :
    lm1CapSl3b_odBoxOk 3 ⟨291, 307, 32, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_36 :
    lm1CapSl3b_odBoxOk 3 ⟨307, 323, 32, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_37 :
    lm1CapSl3b_odBoxOk 3 ⟨323, 339, 32, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_38 :
    lm1CapSl3b_odBoxOk 3 ⟨339, 355, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_39 :
    lm1CapSl3b_odBoxOk 3 ⟨355, 371, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_40 :
    lm1CapSl3b_odBoxOk 3 ⟨371, 387, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_41 :
    lm1CapSl3b_odBoxOk 3 ⟨387, 419, 32, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_42 :
    lm1CapSl3b_odBoxOk 3 ⟨419, 451, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_43 :
    lm1CapSl3b_odBoxOk 3 ⟨451, 483, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_44 :
    lm1CapSl3b_odBoxOk 3 ⟨483, 515, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_45 :
    lm1CapSl3b_odBoxOk 3 ⟨515, 547, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_46 :
    lm1CapSl3b_odBoxOk 3 ⟨547, 579, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_47 :
    lm1CapSl3b_odBoxOk 3 ⟨579, 643, 32, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_48 :
    lm1CapSl3b_odBoxOk 3 ⟨643, 707, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_49 :
    lm1CapSl3b_odBoxOk 3 ⟨707, 771, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_50 :
    lm1CapSl3b_odBoxOk 3 ⟨771, 835, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_51 :
    lm1CapSl3b_odBoxOk 3 ⟨835, 899, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_52 :
    lm1CapSl3b_odBoxOk 3 ⟨899, 963, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_53 :
    lm1CapSl3b_odBoxOk 3 ⟨963, 1027, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_54 :
    lm1CapSl3b_odBoxOk 3 ⟨1027, 1155, 32, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od3_55 :
    lm1CapSl3b_odBoxOk 3 ⟨1155, 1280, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm1CapSl3b_od3_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl3b_pPos lm1CapSl3b_pNeg
      lm1CapSl3b_pPosCol lm1CapSl3b_pNegCol 32117 32120 73280 73600 64000 3
      40 1 4 1 lm1CapSl3b_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od3_55 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
