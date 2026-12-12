/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2a1Core

/-!
# Mixed Even Continuum Chunk 1 for `[0.5170, 0.5184] x [0.9500, 1.0000]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `botB2a1` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2a1_ev2_0 :
    botB2a1_evBoxOk 2 ⟨48, 49, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_1 :
    botB2a1_evBoxOk 2 ⟨49, 51, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_2 :
    botB2a1_evBoxOk 2 ⟨51, 53, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_3 :
    botB2a1_evBoxOk 2 ⟨53, 55, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_4 :
    botB2a1_evBoxOk 2 ⟨55, 57, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_5 :
    botB2a1_evBoxOk 2 ⟨57, 59, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_6 :
    botB2a1_evBoxOk 2 ⟨59, 61, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_7 :
    botB2a1_evBoxOk 2 ⟨61, 63, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_8 :
    botB2a1_evBoxOk 2 ⟨63, 65, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_9 :
    botB2a1_evBoxOk 2 ⟨65, 67, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_10 :
    botB2a1_evBoxOk 2 ⟨67, 69, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_11 :
    botB2a1_evBoxOk 2 ⟨69, 71, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_12 :
    botB2a1_evBoxOk 2 ⟨71, 73, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_13 :
    botB2a1_evBoxOk 2 ⟨73, 75, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_14 :
    botB2a1_evBoxOk 2 ⟨75, 77, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_15 :
    botB2a1_evBoxOk 2 ⟨77, 79, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_16 :
    botB2a1_evBoxOk 2 ⟨79, 81, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_17 :
    botB2a1_evBoxOk 2 ⟨81, 83, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_18 :
    botB2a1_evBoxOk 2 ⟨83, 85, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_19 :
    botB2a1_evBoxOk 2 ⟨85, 87, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_20 :
    botB2a1_evBoxOk 2 ⟨87, 89, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_21 :
    botB2a1_evBoxOk 2 ⟨89, 91, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_22 :
    botB2a1_evBoxOk 2 ⟨91, 93, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_23 :
    botB2a1_evBoxOk 2 ⟨93, 95, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_24 :
    botB2a1_evBoxOk 2 ⟨95, 97, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_25 :
    botB2a1_evBoxOk 2 ⟨97, 101, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_26 :
    botB2a1_evBoxOk 2 ⟨101, 105, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_27 :
    botB2a1_evBoxOk 2 ⟨105, 109, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_28 :
    botB2a1_evBoxOk 2 ⟨109, 113, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_29 :
    botB2a1_evBoxOk 2 ⟨113, 117, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_30 :
    botB2a1_evBoxOk 2 ⟨117, 125, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_31 :
    botB2a1_evBoxOk 2 ⟨125, 133, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_32 :
    botB2a1_evBoxOk 2 ⟨133, 141, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_33 :
    botB2a1_evBoxOk 2 ⟨141, 149, 16, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_34 :
    botB2a1_evBoxOk 2 ⟨149, 157, 16, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_35 :
    botB2a1_evBoxOk 2 ⟨157, 165, 16, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_36 :
    botB2a1_evBoxOk 2 ⟨165, 181, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_37 :
    botB2a1_evBoxOk 2 ⟨181, 197, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_38 :
    botB2a1_evBoxOk 2 ⟨197, 213, 16, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_39 :
    botB2a1_evBoxOk 2 ⟨213, 229, 16, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_40 :
    botB2a1_evBoxOk 2 ⟨229, 245, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_41 :
    botB2a1_evBoxOk 2 ⟨245, 261, 16, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_42 :
    botB2a1_evBoxOk 2 ⟨261, 293, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_43 :
    botB2a1_evBoxOk 2 ⟨293, 325, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_44 :
    botB2a1_evBoxOk 2 ⟨325, 357, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_45 :
    botB2a1_evBoxOk 2 ⟨357, 389, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_46 :
    botB2a1_evBoxOk 2 ⟨389, 421, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_47 :
    botB2a1_evBoxOk 2 ⟨421, 453, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_48 :
    botB2a1_evBoxOk 2 ⟨453, 485, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_49 :
    botB2a1_evBoxOk 2 ⟨485, 549, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a1_ev2_50 :
    botB2a1_evBoxOk 2 ⟨549, 608, 16, 2, 2, 0⟩ = true := by
  decide +kernel
theorem botB2a1_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a1_m11 botB2a1_m12 botB2a1_m22
      botB2a1_m11Col botB2a1_m12Col botB2a1_m22Col
      botB2a1_hsI botB2a1_hσI botB2a1_heI
      2 38 1 3 1 botB2a1_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev2_50 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
