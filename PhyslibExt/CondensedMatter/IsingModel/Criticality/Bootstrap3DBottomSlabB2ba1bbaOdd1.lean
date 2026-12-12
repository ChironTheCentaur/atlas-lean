/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbaCore

/-!
# Mixed Odd Continuum Chunk 1 for `[0.5170, 0.5184] x [1.115625, 1.120313]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `botB2ba1bba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2ba1bba_od1_0 :
    botB2ba1bba_odBoxOk 1 ⟨128, 129, 64, 42, 17, 4, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_1 :
    botB2ba1bba_odBoxOk 1 ⟨129, 131, 64, 42, 15, 4, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_2 :
    botB2ba1bba_odBoxOk 1 ⟨131, 133, 64, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_3 :
    botB2ba1bba_odBoxOk 1 ⟨133, 135, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_4 :
    botB2ba1bba_odBoxOk 1 ⟨135, 137, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_5 :
    botB2ba1bba_odBoxOk 1 ⟨137, 141, 64, 42, 14, 4, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_6 :
    botB2ba1bba_odBoxOk 1 ⟨141, 145, 64, 42, 13, 4, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_7 :
    botB2ba1bba_odBoxOk 1 ⟨145, 149, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_8 :
    botB2ba1bba_odBoxOk 1 ⟨149, 153, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_9 :
    botB2ba1bba_odBoxOk 1 ⟨153, 157, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_10 :
    botB2ba1bba_odBoxOk 1 ⟨157, 161, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_11 :
    botB2ba1bba_odBoxOk 1 ⟨161, 163, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_12 :
    botB2ba1bba_odBoxOk 1 ⟨163, 165, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_13 :
    botB2ba1bba_odBoxOk 1 ⟨165, 169, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_14 :
    botB2ba1bba_odBoxOk 1 ⟨169, 173, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_15 :
    botB2ba1bba_odBoxOk 1 ⟨173, 177, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_16 :
    botB2ba1bba_odBoxOk 1 ⟨177, 181, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_17 :
    botB2ba1bba_odBoxOk 1 ⟨181, 185, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_18 :
    botB2ba1bba_odBoxOk 1 ⟨185, 189, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_19 :
    botB2ba1bba_odBoxOk 1 ⟨189, 193, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_20 :
    botB2ba1bba_odBoxOk 1 ⟨193, 201, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_21 :
    botB2ba1bba_odBoxOk 1 ⟨201, 209, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_22 :
    botB2ba1bba_odBoxOk 1 ⟨209, 217, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_23 :
    botB2ba1bba_odBoxOk 1 ⟨217, 225, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_24 :
    botB2ba1bba_odBoxOk 1 ⟨225, 233, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_25 :
    botB2ba1bba_odBoxOk 1 ⟨233, 241, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_26 :
    botB2ba1bba_odBoxOk 1 ⟨241, 249, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_27 :
    botB2ba1bba_odBoxOk 1 ⟨249, 257, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_28 :
    botB2ba1bba_odBoxOk 1 ⟨257, 273, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_29 :
    botB2ba1bba_odBoxOk 1 ⟨273, 289, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_30 :
    botB2ba1bba_odBoxOk 1 ⟨289, 305, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_31 :
    botB2ba1bba_odBoxOk 1 ⟨305, 321, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_32 :
    botB2ba1bba_odBoxOk 1 ⟨321, 353, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_33 :
    botB2ba1bba_odBoxOk 1 ⟨353, 385, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_34 :
    botB2ba1bba_odBoxOk 1 ⟨385, 417, 64, 38, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_35 :
    botB2ba1bba_odBoxOk 1 ⟨417, 449, 64, 38, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_36 :
    botB2ba1bba_odBoxOk 1 ⟨449, 513, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_37 :
    botB2ba1bba_odBoxOk 1 ⟨513, 577, 64, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_38 :
    botB2ba1bba_odBoxOk 1 ⟨577, 641, 64, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_39 :
    botB2ba1bba_odBoxOk 1 ⟨641, 705, 64, 34, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_40 :
    botB2ba1bba_odBoxOk 1 ⟨705, 833, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_41 :
    botB2ba1bba_odBoxOk 1 ⟨833, 961, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_42 :
    botB2ba1bba_odBoxOk 1 ⟨961, 1089, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_43 :
    botB2ba1bba_odBoxOk 1 ⟨1089, 1217, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_44 :
    botB2ba1bba_odBoxOk 1 ⟨1217, 1345, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_45 :
    botB2ba1bba_odBoxOk 1 ⟨1345, 1473, 64, 23, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_46 :
    botB2ba1bba_odBoxOk 1 ⟨1473, 1729, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_47 :
    botB2ba1bba_odBoxOk 1 ⟨1729, 1985, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_48 :
    botB2ba1bba_odBoxOk 1 ⟨1985, 2241, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_49 :
    botB2ba1bba_odBoxOk 1 ⟨2241, 2497, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_50 :
    botB2ba1bba_odBoxOk 1 ⟨2497, 2753, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od1_51 :
    botB2ba1bba_odBoxOk 1 ⟨2753, 2816, 64, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bba_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 1
      44 1 2 1 botB2ba1bba_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od1_51 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
