/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A17bababCore

/-!
# Mixed Even Chunk 7 for `[0.512,0.512375]x[1.289375,1.29]` (`P46-C2b-7`)

Even spins `ℓ ∈ [16..24]` for `m7a_17babab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_17babab_ev16_0 :
    m7a_17babab_evBoxOk 16 ⟨34, 35, 2, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_1 :
    m7a_17babab_evBoxOk 16 ⟨35, 36, 2, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_2 :
    m7a_17babab_evBoxOk 16 ⟨36, 37, 2, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_3 :
    m7a_17babab_evBoxOk 16 ⟨37, 38, 2, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_4 :
    m7a_17babab_evBoxOk 16 ⟨38, 39, 2, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_5 :
    m7a_17babab_evBoxOk 16 ⟨39, 40, 2, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_6 :
    m7a_17babab_evBoxOk 16 ⟨40, 41, 2, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_7 :
    m7a_17babab_evBoxOk 16 ⟨41, 42, 2, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_8 :
    m7a_17babab_evBoxOk 16 ⟨42, 43, 2, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_9 :
    m7a_17babab_evBoxOk 16 ⟨43, 44, 2, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_10 :
    m7a_17babab_evBoxOk 16 ⟨44, 45, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_11 :
    m7a_17babab_evBoxOk 16 ⟨45, 46, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_12 :
    m7a_17babab_evBoxOk 16 ⟨46, 47, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_13 :
    m7a_17babab_evBoxOk 16 ⟨47, 48, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_14 :
    m7a_17babab_evBoxOk 16 ⟨48, 49, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_15 :
    m7a_17babab_evBoxOk 16 ⟨49, 50, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_16 :
    m7a_17babab_evBoxOk 16 ⟨50, 51, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_17 :
    m7a_17babab_evBoxOk 16 ⟨51, 52, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_18 :
    m7a_17babab_evBoxOk 16 ⟨52, 53, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_19 :
    m7a_17babab_evBoxOk 16 ⟨53, 54, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_20 :
    m7a_17babab_evBoxOk 16 ⟨54, 55, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_21 :
    m7a_17babab_evBoxOk 16 ⟨55, 56, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_22 :
    m7a_17babab_evBoxOk 16 ⟨56, 57, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_23 :
    m7a_17babab_evBoxOk 16 ⟨57, 59, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_24 :
    m7a_17babab_evBoxOk 16 ⟨59, 61, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_25 :
    m7a_17babab_evBoxOk 16 ⟨61, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_26 :
    m7a_17babab_evBoxOk 16 ⟨63, 65, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_27 :
    m7a_17babab_evBoxOk 16 ⟨65, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_28 :
    m7a_17babab_evBoxOk 16 ⟨67, 69, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_29 :
    m7a_17babab_evBoxOk 16 ⟨69, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_30 :
    m7a_17babab_evBoxOk 16 ⟨71, 73, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_31 :
    m7a_17babab_evBoxOk 16 ⟨73, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_32 :
    m7a_17babab_evBoxOk 16 ⟨75, 77, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_33 :
    m7a_17babab_evBoxOk 16 ⟨77, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_34 :
    m7a_17babab_evBoxOk 16 ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_35 :
    m7a_17babab_evBoxOk 16 ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_36 :
    m7a_17babab_evBoxOk 16 ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_37 :
    m7a_17babab_evBoxOk 16 ⟨85, 87, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_38 :
    m7a_17babab_evBoxOk 16 ⟨87, 89, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_39 :
    m7a_17babab_evBoxOk 16 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_40 :
    m7a_17babab_evBoxOk 16 ⟨91, 95, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev16_41 :
    m7a_17babab_evBoxOk 16 ⟨95, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m7a_17babab_ev16_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babab_m11 m7a_17babab_m12 m7a_17babab_m22
      m7a_17babab_m11Col m7a_17babab_m12Col m7a_17babab_m22Col
      m7a_17babab_hsI m7a_17babab_hσI m7a_17babab_heI
      16 48 1 17 1 m7a_17babab_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev16_41 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7a_17babab_ev18_0 :
    m7a_17babab_evBoxOk 18 ⟨38, 39, 2, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_1 :
    m7a_17babab_evBoxOk 18 ⟨39, 40, 2, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_2 :
    m7a_17babab_evBoxOk 18 ⟨40, 41, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_3 :
    m7a_17babab_evBoxOk 18 ⟨41, 42, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_4 :
    m7a_17babab_evBoxOk 18 ⟨42, 43, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_5 :
    m7a_17babab_evBoxOk 18 ⟨43, 44, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_6 :
    m7a_17babab_evBoxOk 18 ⟨44, 45, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_7 :
    m7a_17babab_evBoxOk 18 ⟨45, 46, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_8 :
    m7a_17babab_evBoxOk 18 ⟨46, 47, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_9 :
    m7a_17babab_evBoxOk 18 ⟨47, 48, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_10 :
    m7a_17babab_evBoxOk 18 ⟨48, 49, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_11 :
    m7a_17babab_evBoxOk 18 ⟨49, 50, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_12 :
    m7a_17babab_evBoxOk 18 ⟨50, 51, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_13 :
    m7a_17babab_evBoxOk 18 ⟨51, 52, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_14 :
    m7a_17babab_evBoxOk 18 ⟨52, 53, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_15 :
    m7a_17babab_evBoxOk 18 ⟨53, 54, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_16 :
    m7a_17babab_evBoxOk 18 ⟨54, 55, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_17 :
    m7a_17babab_evBoxOk 18 ⟨55, 56, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_18 :
    m7a_17babab_evBoxOk 18 ⟨28, 29, 1, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_19 :
    m7a_17babab_evBoxOk 18 ⟨29, 30, 1, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_20 :
    m7a_17babab_evBoxOk 18 ⟨30, 31, 1, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_21 :
    m7a_17babab_evBoxOk 18 ⟨31, 32, 1, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_22 :
    m7a_17babab_evBoxOk 18 ⟨32, 33, 1, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_23 :
    m7a_17babab_evBoxOk 18 ⟨33, 34, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_24 :
    m7a_17babab_evBoxOk 18 ⟨34, 35, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_25 :
    m7a_17babab_evBoxOk 18 ⟨35, 36, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_26 :
    m7a_17babab_evBoxOk 18 ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_27 :
    m7a_17babab_evBoxOk 18 ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_28 :
    m7a_17babab_evBoxOk 18 ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_29 :
    m7a_17babab_evBoxOk 18 ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_30 :
    m7a_17babab_evBoxOk 18 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_31 :
    m7a_17babab_evBoxOk 18 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_32 :
    m7a_17babab_evBoxOk 18 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_33 :
    m7a_17babab_evBoxOk 18 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_34 :
    m7a_17babab_evBoxOk 18 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_35 :
    m7a_17babab_evBoxOk 18 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_36 :
    m7a_17babab_evBoxOk 18 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev18_37 :
    m7a_17babab_evBoxOk 18 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m7a_17babab_ev18_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babab_m11 m7a_17babab_m12 m7a_17babab_m22
      m7a_17babab_m11Col m7a_17babab_m12Col m7a_17babab_m22Col
      m7a_17babab_hsI m7a_17babab_hσI m7a_17babab_heI
      18 48 1 19 1 m7a_17babab_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev18_37 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7a_17babab_ev20_0 :
    m7a_17babab_evBoxOk 20 ⟨42, 43, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev20_1 :
    m7a_17babab_evBoxOk 20 ⟨43, 44, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev20_2 :
    m7a_17babab_evBoxOk 20 ⟨44, 45, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev20_3 :
    m7a_17babab_evBoxOk 20 ⟨45, 46, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev20_4 :
    m7a_17babab_evBoxOk 20 ⟨46, 47, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev20_5 :
    m7a_17babab_evBoxOk 20 ⟨47, 48, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev20_6 :
    m7a_17babab_evBoxOk 20 ⟨48, 49, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev20_7 :
    m7a_17babab_evBoxOk 20 ⟨49, 50, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev20_8 :
    m7a_17babab_evBoxOk 20 ⟨50, 51, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev20_9 :
    m7a_17babab_evBoxOk 20 ⟨51, 53, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev20_10 :
    m7a_17babab_evBoxOk 20 ⟨53, 55, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev20_11 :
    m7a_17babab_evBoxOk 20 ⟨55, 57, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev20_12 :
    m7a_17babab_evBoxOk 20 ⟨57, 59, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev20_13 :
    m7a_17babab_evBoxOk 20 ⟨59, 61, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev20_14 :
    m7a_17babab_evBoxOk 20 ⟨61, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev20_15 :
    m7a_17babab_evBoxOk 20 ⟨63, 65, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev20_16 :
    m7a_17babab_evBoxOk 20 ⟨65, 67, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev20_17 :
    m7a_17babab_evBoxOk 20 ⟨67, 69, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev20_18 :
    m7a_17babab_evBoxOk 20 ⟨69, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev20_19 :
    m7a_17babab_evBoxOk 20 ⟨71, 73, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev20_20 :
    m7a_17babab_evBoxOk 20 ⟨73, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev20_21 :
    m7a_17babab_evBoxOk 20 ⟨75, 77, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev20_22 :
    m7a_17babab_evBoxOk 20 ⟨77, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev20_23 :
    m7a_17babab_evBoxOk 20 ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev20_24 :
    m7a_17babab_evBoxOk 20 ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev20_25 :
    m7a_17babab_evBoxOk 20 ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev20_26 :
    m7a_17babab_evBoxOk 20 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev20_27 :
    m7a_17babab_evBoxOk 20 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev20_28 :
    m7a_17babab_evBoxOk 20 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev20_29 :
    m7a_17babab_evBoxOk 20 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev20_30 :
    m7a_17babab_evBoxOk 20 ⟨93, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m7a_17babab_ev20_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babab_m11 m7a_17babab_m12 m7a_17babab_m22
      m7a_17babab_m11Col m7a_17babab_m12Col m7a_17babab_m22Col
      m7a_17babab_hsI m7a_17babab_hσI m7a_17babab_heI
      20 48 1 21 1 m7a_17babab_ev20_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev20_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev20_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev20_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev20_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev20_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev20_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev20_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev20_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev20_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev20_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev20_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev20_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev20_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev20_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev20_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev20_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev20_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev20_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev20_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev20_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev20_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev20_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev20_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev20_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev20_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev20_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev20_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev20_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev20_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev20_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev20_30 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7a_17babab_ev22_0 :
    m7a_17babab_evBoxOk 22 ⟨46, 47, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev22_1 :
    m7a_17babab_evBoxOk 22 ⟨47, 48, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev22_2 :
    m7a_17babab_evBoxOk 22 ⟨48, 49, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev22_3 :
    m7a_17babab_evBoxOk 22 ⟨49, 51, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev22_4 :
    m7a_17babab_evBoxOk 22 ⟨51, 53, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev22_5 :
    m7a_17babab_evBoxOk 22 ⟨53, 55, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev22_6 :
    m7a_17babab_evBoxOk 22 ⟨55, 57, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev22_7 :
    m7a_17babab_evBoxOk 22 ⟨57, 59, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev22_8 :
    m7a_17babab_evBoxOk 22 ⟨59, 61, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev22_9 :
    m7a_17babab_evBoxOk 22 ⟨61, 63, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev22_10 :
    m7a_17babab_evBoxOk 22 ⟨63, 65, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev22_11 :
    m7a_17babab_evBoxOk 22 ⟨65, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev22_12 :
    m7a_17babab_evBoxOk 22 ⟨67, 69, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev22_13 :
    m7a_17babab_evBoxOk 22 ⟨69, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev22_14 :
    m7a_17babab_evBoxOk 22 ⟨71, 73, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev22_15 :
    m7a_17babab_evBoxOk 22 ⟨73, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev22_16 :
    m7a_17babab_evBoxOk 22 ⟨75, 77, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev22_17 :
    m7a_17babab_evBoxOk 22 ⟨77, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev22_18 :
    m7a_17babab_evBoxOk 22 ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev22_19 :
    m7a_17babab_evBoxOk 22 ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev22_20 :
    m7a_17babab_evBoxOk 22 ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev22_21 :
    m7a_17babab_evBoxOk 22 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev22_22 :
    m7a_17babab_evBoxOk 22 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev22_23 :
    m7a_17babab_evBoxOk 22 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev22_24 :
    m7a_17babab_evBoxOk 22 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev22_25 :
    m7a_17babab_evBoxOk 22 ⟨93, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m7a_17babab_ev22_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babab_m11 m7a_17babab_m12 m7a_17babab_m22
      m7a_17babab_m11Col m7a_17babab_m12Col m7a_17babab_m22Col
      m7a_17babab_hsI m7a_17babab_hσI m7a_17babab_heI
      22 48 1 23 1 m7a_17babab_ev22_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev22_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev22_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev22_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev22_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev22_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev22_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev22_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev22_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev22_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev22_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev22_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev22_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev22_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev22_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev22_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev22_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev22_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev22_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev22_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev22_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev22_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev22_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev22_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev22_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev22_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev22_25 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7a_17babab_ev24_0 :
    m7a_17babab_evBoxOk 24 ⟨50, 51, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev24_1 :
    m7a_17babab_evBoxOk 24 ⟨51, 53, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev24_2 :
    m7a_17babab_evBoxOk 24 ⟨53, 55, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev24_3 :
    m7a_17babab_evBoxOk 24 ⟨55, 57, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev24_4 :
    m7a_17babab_evBoxOk 24 ⟨57, 59, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev24_5 :
    m7a_17babab_evBoxOk 24 ⟨59, 61, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev24_6 :
    m7a_17babab_evBoxOk 24 ⟨61, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev24_7 :
    m7a_17babab_evBoxOk 24 ⟨63, 65, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev24_8 :
    m7a_17babab_evBoxOk 24 ⟨65, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev24_9 :
    m7a_17babab_evBoxOk 24 ⟨67, 69, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev24_10 :
    m7a_17babab_evBoxOk 24 ⟨69, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev24_11 :
    m7a_17babab_evBoxOk 24 ⟨71, 73, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev24_12 :
    m7a_17babab_evBoxOk 24 ⟨73, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev24_13 :
    m7a_17babab_evBoxOk 24 ⟨75, 77, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev24_14 :
    m7a_17babab_evBoxOk 24 ⟨77, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev24_15 :
    m7a_17babab_evBoxOk 24 ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev24_16 :
    m7a_17babab_evBoxOk 24 ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev24_17 :
    m7a_17babab_evBoxOk 24 ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev24_18 :
    m7a_17babab_evBoxOk 24 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev24_19 :
    m7a_17babab_evBoxOk 24 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev24_20 :
    m7a_17babab_evBoxOk 24 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev24_21 :
    m7a_17babab_evBoxOk 24 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_17babab_ev24_22 :
    m7a_17babab_evBoxOk 24 ⟨93, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m7a_17babab_ev24_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babab_m11 m7a_17babab_m12 m7a_17babab_m22
      m7a_17babab_m11Col m7a_17babab_m12Col m7a_17babab_m22Col
      m7a_17babab_hsI m7a_17babab_hσI m7a_17babab_heI
      24 48 1 25 1 m7a_17babab_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev24_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev24_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev24_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev24_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev24_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev24_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev24_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev24_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev24_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev24_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev24_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev24_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev24_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev24_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev24_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev24_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev24_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev24_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_ev24_22 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
