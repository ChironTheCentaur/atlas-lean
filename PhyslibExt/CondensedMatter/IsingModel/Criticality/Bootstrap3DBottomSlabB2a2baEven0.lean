/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2a2baCore

/-!
# Mixed Even Continuum Chunk 0 for `[0.5170, 0.5184] x [1.0250, 1.0375]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..0]` for `botB2a2ba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2a2ba_ev0_0 :
    botB2a2ba_evBoxOk 0 ⟨48, 49, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_1 :
    botB2a2ba_evBoxOk 0 ⟨49, 51, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_2 :
    botB2a2ba_evBoxOk 0 ⟨51, 53, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_3 :
    botB2a2ba_evBoxOk 0 ⟨53, 55, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_4 :
    botB2a2ba_evBoxOk 0 ⟨55, 57, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_5 :
    botB2a2ba_evBoxOk 0 ⟨57, 59, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_6 :
    botB2a2ba_evBoxOk 0 ⟨59, 63, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_7 :
    botB2a2ba_evBoxOk 0 ⟨63, 67, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_8 :
    botB2a2ba_evBoxOk 0 ⟨67, 71, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_9 :
    botB2a2ba_evBoxOk 0 ⟨71, 75, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_10 :
    botB2a2ba_evBoxOk 0 ⟨75, 79, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_11 :
    botB2a2ba_evBoxOk 0 ⟨79, 83, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_12 :
    botB2a2ba_evBoxOk 0 ⟨83, 87, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_13 :
    botB2a2ba_evBoxOk 0 ⟨87, 91, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_14 :
    botB2a2ba_evBoxOk 0 ⟨91, 95, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_15 :
    botB2a2ba_evBoxOk 0 ⟨95, 99, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_16 :
    botB2a2ba_evBoxOk 0 ⟨99, 103, 16, 16, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_17 :
    botB2a2ba_evBoxOk 0 ⟨103, 107, 16, 16, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_18 :
    botB2a2ba_evBoxOk 0 ⟨107, 115, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_19 :
    botB2a2ba_evBoxOk 0 ⟨115, 123, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_20 :
    botB2a2ba_evBoxOk 0 ⟨123, 131, 16, 16, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_21 :
    botB2a2ba_evBoxOk 0 ⟨131, 139, 16, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_22 :
    botB2a2ba_evBoxOk 0 ⟨139, 147, 16, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_23 :
    botB2a2ba_evBoxOk 0 ⟨147, 155, 16, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_24 :
    botB2a2ba_evBoxOk 0 ⟨155, 163, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_25 :
    botB2a2ba_evBoxOk 0 ⟨163, 179, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_26 :
    botB2a2ba_evBoxOk 0 ⟨179, 195, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_27 :
    botB2a2ba_evBoxOk 0 ⟨195, 211, 16, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_28 :
    botB2a2ba_evBoxOk 0 ⟨211, 227, 16, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_29 :
    botB2a2ba_evBoxOk 0 ⟨227, 243, 16, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_30 :
    botB2a2ba_evBoxOk 0 ⟨243, 259, 16, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_31 :
    botB2a2ba_evBoxOk 0 ⟨259, 291, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_32 :
    botB2a2ba_evBoxOk 0 ⟨291, 323, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_33 :
    botB2a2ba_evBoxOk 0 ⟨323, 355, 16, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_34 :
    botB2a2ba_evBoxOk 0 ⟨355, 387, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_35 :
    botB2a2ba_evBoxOk 0 ⟨387, 419, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_36 :
    botB2a2ba_evBoxOk 0 ⟨419, 451, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_37 :
    botB2a2ba_evBoxOk 0 ⟨451, 483, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_38 :
    botB2a2ba_evBoxOk 0 ⟨483, 547, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev0_39 :
    botB2a2ba_evBoxOk 0 ⟨547, 608, 16, 2, 2, 0⟩ = true := by
  decide +kernel
theorem botB2a2ba_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2ba_m11 botB2a2ba_m12 botB2a2ba_m22
      botB2a2ba_m11Col botB2a2ba_m12Col botB2a2ba_m22Col
      botB2a2ba_hsI botB2a2ba_hσI botB2a2ba_heI
      0 38 1 3 1 botB2a2ba_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev0_39 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
