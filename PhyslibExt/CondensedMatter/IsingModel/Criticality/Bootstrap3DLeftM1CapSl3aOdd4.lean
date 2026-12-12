/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl3aCore

/-!
# Mixed Odd Continuum Chunk 4 for `[0.501828125, 0.501875] x [1.1355, 1.1450]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `lm1CapSl3a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1CapSl3a_od4_0 :
    lm1CapSl3a_odBoxOk 4 ⟨40, 41, 8, 35, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_1 :
    lm1CapSl3a_odBoxOk 4 ⟨41, 42, 8, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_2 :
    lm1CapSl3a_odBoxOk 4 ⟨42, 43, 8, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_3 :
    lm1CapSl3a_odBoxOk 4 ⟨43, 44, 8, 35, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_4 :
    lm1CapSl3a_odBoxOk 4 ⟨88, 89, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_5 :
    lm1CapSl3a_odBoxOk 4 ⟨89, 90, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_6 :
    lm1CapSl3a_odBoxOk 4 ⟨90, 91, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_7 :
    lm1CapSl3a_odBoxOk 4 ⟨91, 92, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_8 :
    lm1CapSl3a_odBoxOk 4 ⟨92, 93, 16, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_9 :
    lm1CapSl3a_odBoxOk 4 ⟨93, 94, 16, 35, 12, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_10 :
    lm1CapSl3a_odBoxOk 4 ⟨188, 189, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_11 :
    lm1CapSl3a_odBoxOk 4 ⟨189, 191, 32, 35, 12, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_12 :
    lm1CapSl3a_odBoxOk 4 ⟨191, 193, 32, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_13 :
    lm1CapSl3a_odBoxOk 4 ⟨193, 195, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_14 :
    lm1CapSl3a_odBoxOk 4 ⟨195, 197, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_15 :
    lm1CapSl3a_odBoxOk 4 ⟨197, 201, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_16 :
    lm1CapSl3a_odBoxOk 4 ⟨201, 205, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_17 :
    lm1CapSl3a_odBoxOk 4 ⟨205, 209, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_18 :
    lm1CapSl3a_odBoxOk 4 ⟨209, 213, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_19 :
    lm1CapSl3a_odBoxOk 4 ⟨213, 221, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_20 :
    lm1CapSl3a_odBoxOk 4 ⟨221, 229, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_21 :
    lm1CapSl3a_odBoxOk 4 ⟨229, 237, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_22 :
    lm1CapSl3a_odBoxOk 4 ⟨237, 245, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_23 :
    lm1CapSl3a_odBoxOk 4 ⟨245, 253, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_24 :
    lm1CapSl3a_odBoxOk 4 ⟨253, 269, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_25 :
    lm1CapSl3a_odBoxOk 4 ⟨269, 285, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_26 :
    lm1CapSl3a_odBoxOk 4 ⟨285, 301, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_27 :
    lm1CapSl3a_odBoxOk 4 ⟨301, 317, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_28 :
    lm1CapSl3a_odBoxOk 4 ⟨317, 333, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_29 :
    lm1CapSl3a_odBoxOk 4 ⟨333, 349, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_30 :
    lm1CapSl3a_odBoxOk 4 ⟨349, 365, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_31 :
    lm1CapSl3a_odBoxOk 4 ⟨365, 397, 32, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_32 :
    lm1CapSl3a_odBoxOk 4 ⟨397, 429, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_33 :
    lm1CapSl3a_odBoxOk 4 ⟨429, 461, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_34 :
    lm1CapSl3a_odBoxOk 4 ⟨461, 493, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_35 :
    lm1CapSl3a_odBoxOk 4 ⟨493, 525, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_36 :
    lm1CapSl3a_odBoxOk 4 ⟨525, 557, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_37 :
    lm1CapSl3a_odBoxOk 4 ⟨557, 589, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_38 :
    lm1CapSl3a_odBoxOk 4 ⟨589, 621, 32, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_39 :
    lm1CapSl3a_odBoxOk 4 ⟨621, 653, 32, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_40 :
    lm1CapSl3a_odBoxOk 4 ⟨653, 717, 32, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_41 :
    lm1CapSl3a_odBoxOk 4 ⟨717, 781, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_42 :
    lm1CapSl3a_odBoxOk 4 ⟨781, 845, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_43 :
    lm1CapSl3a_odBoxOk 4 ⟨845, 909, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_44 :
    lm1CapSl3a_odBoxOk 4 ⟨909, 973, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_45 :
    lm1CapSl3a_odBoxOk 4 ⟨973, 1037, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_46 :
    lm1CapSl3a_odBoxOk 4 ⟨1037, 1101, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_47 :
    lm1CapSl3a_odBoxOk 4 ⟨1101, 1165, 32, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od4_48 :
    lm1CapSl3a_odBoxOk 4 ⟨1165, 1280, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm1CapSl3a_od4_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl3a_pPos lm1CapSl3a_pNeg
      lm1CapSl3a_pPosCol lm1CapSl3a_pNegCol 32117 32120 72672 73280 64000 4
      40 1 5 1 lm1CapSl3a_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od4_48 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
