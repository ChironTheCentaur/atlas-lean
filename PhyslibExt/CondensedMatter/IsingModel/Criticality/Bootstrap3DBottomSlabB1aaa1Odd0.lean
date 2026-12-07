/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1aaa1Core

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5170, 0.5184] x [0.5250, 0.5500]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..1]` for `botB1aaa1` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB1aaa1_od0_0 :
    botB1aaa1_odBoxOk 0 ⟨24, 25, 8, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od0_1 :
    botB1aaa1_odBoxOk 0 ⟨25, 27, 8, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od0_2 :
    botB1aaa1_odBoxOk 0 ⟨27, 29, 8, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od0_3 :
    botB1aaa1_odBoxOk 0 ⟨29, 31, 8, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od0_4 :
    botB1aaa1_odBoxOk 0 ⟨31, 33, 8, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od0_5 :
    botB1aaa1_odBoxOk 0 ⟨33, 35, 8, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od0_6 :
    botB1aaa1_odBoxOk 0 ⟨35, 37, 8, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od0_7 :
    botB1aaa1_odBoxOk 0 ⟨37, 41, 8, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od0_8 :
    botB1aaa1_odBoxOk 0 ⟨41, 45, 8, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od0_9 :
    botB1aaa1_odBoxOk 0 ⟨45, 49, 8, 7, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od0_10 :
    botB1aaa1_odBoxOk 0 ⟨49, 53, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od0_11 :
    botB1aaa1_odBoxOk 0 ⟨53, 57, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od0_12 :
    botB1aaa1_odBoxOk 0 ⟨57, 65, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od0_13 :
    botB1aaa1_odBoxOk 0 ⟨65, 73, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od0_14 :
    botB1aaa1_odBoxOk 0 ⟨73, 81, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od0_15 :
    botB1aaa1_odBoxOk 0 ⟨81, 96, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB1aaa1_od0_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I botB1aaa1_pPos botB1aaa1_pNeg
      botB1aaa1_pPosCol botB1aaa1_pNegCol 2585 2592 2625 2750 5000 0
      12 1 3 1 botB1aaa1_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od0_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB1aaa1_od1_0 :
    botB1aaa1_odBoxOk 1 ⟨16, 17, 8, 10, 8, 4, true⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od1_1 :
    botB1aaa1_odBoxOk 1 ⟨17, 18, 8, 10, 7, 4, true⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od1_2 :
    botB1aaa1_odBoxOk 1 ⟨18, 19, 8, 10, 10, 1, true⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od1_3 :
    botB1aaa1_odBoxOk 1 ⟨19, 20, 8, 10, 8, 4, true⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od1_4 :
    botB1aaa1_odBoxOk 1 ⟨40, 41, 16, 10, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od1_5 :
    botB1aaa1_odBoxOk 1 ⟨41, 42, 16, 10, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od1_6 :
    botB1aaa1_odBoxOk 1 ⟨42, 43, 16, 10, 9, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od1_7 :
    botB1aaa1_odBoxOk 1 ⟨86, 87, 32, 10, 9, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od1_8 :
    botB1aaa1_odBoxOk 1 ⟨87, 88, 32, 10, 10, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od1_9 :
    botB1aaa1_odBoxOk 1 ⟨176, 177, 64, 10, 10, 2, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od1_10 :
    botB1aaa1_odBoxOk 1 ⟨177, 179, 64, 12, 9, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od1_11 :
    botB1aaa1_odBoxOk 1 ⟨179, 181, 64, 12, 10, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od1_12 :
    botB1aaa1_odBoxOk 1 ⟨181, 183, 64, 12, 10, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od1_13 :
    botB1aaa1_odBoxOk 1 ⟨183, 185, 64, 12, 10, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od1_14 :
    botB1aaa1_odBoxOk 1 ⟨185, 189, 64, 12, 10, 2, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od1_15 :
    botB1aaa1_odBoxOk 1 ⟨189, 191, 64, 10, 10, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od1_16 :
    botB1aaa1_odBoxOk 1 ⟨191, 195, 64, 10, 9, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od1_17 :
    botB1aaa1_odBoxOk 1 ⟨195, 199, 64, 9, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od1_18 :
    botB1aaa1_odBoxOk 1 ⟨199, 207, 64, 9, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od1_19 :
    botB1aaa1_odBoxOk 1 ⟨207, 215, 64, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od1_20 :
    botB1aaa1_odBoxOk 1 ⟨215, 223, 64, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od1_21 :
    botB1aaa1_odBoxOk 1 ⟨223, 231, 64, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od1_22 :
    botB1aaa1_odBoxOk 1 ⟨231, 247, 64, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od1_23 :
    botB1aaa1_odBoxOk 1 ⟨247, 263, 64, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od1_24 :
    botB1aaa1_odBoxOk 1 ⟨263, 279, 64, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od1_25 :
    botB1aaa1_odBoxOk 1 ⟨279, 295, 64, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od1_26 :
    botB1aaa1_odBoxOk 1 ⟨295, 327, 64, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od1_27 :
    botB1aaa1_odBoxOk 1 ⟨327, 359, 64, 7, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od1_28 :
    botB1aaa1_odBoxOk 1 ⟨359, 391, 64, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od1_29 :
    botB1aaa1_odBoxOk 1 ⟨391, 423, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od1_30 :
    botB1aaa1_odBoxOk 1 ⟨423, 455, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od1_31 :
    botB1aaa1_odBoxOk 1 ⟨455, 519, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od1_32 :
    botB1aaa1_odBoxOk 1 ⟨519, 583, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od1_33 :
    botB1aaa1_odBoxOk 1 ⟨583, 647, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od1_34 :
    botB1aaa1_odBoxOk 1 ⟨1294, 1415, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od1_35 :
    botB1aaa1_odBoxOk 1 ⟨1415, 1536, 128, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB1aaa1_od1_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I botB1aaa1_pPos botB1aaa1_pNeg
      botB1aaa1_pPosCol botB1aaa1_pNegCol 2585 2592 2625 2750 5000 1
      12 1 2 1 botB1aaa1_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od1_35 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
