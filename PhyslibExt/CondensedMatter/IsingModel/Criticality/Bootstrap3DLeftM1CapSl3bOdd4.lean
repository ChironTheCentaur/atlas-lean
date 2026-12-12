/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl3bCore

/-!
# Mixed Odd Continuum Chunk 4 for `[0.501828125, 0.501875] x [1.1450, 1.1500]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `lm1CapSl3b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1CapSl3b_od4_0 :
    lm1CapSl3b_odBoxOk 4 ⟨40, 41, 8, 35, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_1 :
    lm1CapSl3b_odBoxOk 4 ⟨41, 42, 8, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_2 :
    lm1CapSl3b_odBoxOk 4 ⟨42, 43, 8, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_3 :
    lm1CapSl3b_odBoxOk 4 ⟨43, 44, 8, 35, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_4 :
    lm1CapSl3b_odBoxOk 4 ⟨88, 89, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_5 :
    lm1CapSl3b_odBoxOk 4 ⟨89, 90, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_6 :
    lm1CapSl3b_odBoxOk 4 ⟨90, 91, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_7 :
    lm1CapSl3b_odBoxOk 4 ⟨91, 92, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_8 :
    lm1CapSl3b_odBoxOk 4 ⟨92, 93, 16, 35, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_9 :
    lm1CapSl3b_odBoxOk 4 ⟨186, 187, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_10 :
    lm1CapSl3b_odBoxOk 4 ⟨187, 188, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_11 :
    lm1CapSl3b_odBoxOk 4 ⟨188, 189, 32, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_12 :
    lm1CapSl3b_odBoxOk 4 ⟨189, 190, 32, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_13 :
    lm1CapSl3b_odBoxOk 4 ⟨190, 191, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_14 :
    lm1CapSl3b_odBoxOk 4 ⟨191, 193, 32, 35, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_15 :
    lm1CapSl3b_odBoxOk 4 ⟨193, 195, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_16 :
    lm1CapSl3b_odBoxOk 4 ⟨195, 197, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_17 :
    lm1CapSl3b_odBoxOk 4 ⟨197, 201, 32, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_18 :
    lm1CapSl3b_odBoxOk 4 ⟨201, 205, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_19 :
    lm1CapSl3b_odBoxOk 4 ⟨205, 209, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_20 :
    lm1CapSl3b_odBoxOk 4 ⟨209, 213, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_21 :
    lm1CapSl3b_odBoxOk 4 ⟨213, 221, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_22 :
    lm1CapSl3b_odBoxOk 4 ⟨221, 229, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_23 :
    lm1CapSl3b_odBoxOk 4 ⟨229, 237, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_24 :
    lm1CapSl3b_odBoxOk 4 ⟨237, 245, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_25 :
    lm1CapSl3b_odBoxOk 4 ⟨245, 253, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_26 :
    lm1CapSl3b_odBoxOk 4 ⟨253, 269, 32, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_27 :
    lm1CapSl3b_odBoxOk 4 ⟨269, 285, 32, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_28 :
    lm1CapSl3b_odBoxOk 4 ⟨285, 301, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_29 :
    lm1CapSl3b_odBoxOk 4 ⟨301, 317, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_30 :
    lm1CapSl3b_odBoxOk 4 ⟨317, 333, 32, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_31 :
    lm1CapSl3b_odBoxOk 4 ⟨333, 349, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_32 :
    lm1CapSl3b_odBoxOk 4 ⟨349, 365, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_33 :
    lm1CapSl3b_odBoxOk 4 ⟨365, 381, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_34 :
    lm1CapSl3b_odBoxOk 4 ⟨381, 413, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_35 :
    lm1CapSl3b_odBoxOk 4 ⟨413, 445, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_36 :
    lm1CapSl3b_odBoxOk 4 ⟨445, 477, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_37 :
    lm1CapSl3b_odBoxOk 4 ⟨477, 509, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_38 :
    lm1CapSl3b_odBoxOk 4 ⟨509, 541, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_39 :
    lm1CapSl3b_odBoxOk 4 ⟨541, 573, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_40 :
    lm1CapSl3b_odBoxOk 4 ⟨573, 605, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_41 :
    lm1CapSl3b_odBoxOk 4 ⟨605, 637, 32, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_42 :
    lm1CapSl3b_odBoxOk 4 ⟨637, 669, 32, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_43 :
    lm1CapSl3b_odBoxOk 4 ⟨669, 733, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_44 :
    lm1CapSl3b_odBoxOk 4 ⟨733, 797, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_45 :
    lm1CapSl3b_odBoxOk 4 ⟨797, 861, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_46 :
    lm1CapSl3b_odBoxOk 4 ⟨861, 925, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_47 :
    lm1CapSl3b_odBoxOk 4 ⟨925, 989, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_48 :
    lm1CapSl3b_odBoxOk 4 ⟨989, 1053, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_49 :
    lm1CapSl3b_odBoxOk 4 ⟨1053, 1117, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_50 :
    lm1CapSl3b_odBoxOk 4 ⟨1117, 1181, 32, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od4_51 :
    lm1CapSl3b_odBoxOk 4 ⟨1181, 1280, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm1CapSl3b_od4_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl3b_pPos lm1CapSl3b_pNeg
      lm1CapSl3b_pPosCol lm1CapSl3b_pNegCol 32117 32120 73280 73600 64000 4
      40 1 5 1 lm1CapSl3b_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od4_51 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
