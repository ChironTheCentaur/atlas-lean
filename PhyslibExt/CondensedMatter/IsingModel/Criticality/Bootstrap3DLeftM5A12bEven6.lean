/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A12bCore

/-!
# Mixed Even Chunk 6 for `[0.5105,0.512]x[1.185,1.19]` (`P46-C2b-7`)

Even spins `ℓ ∈ [14..18]` for `m5a_12b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_12b_ev14_0 :
    m5a_12b_evBoxOk 14 ⟨60, 61, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_1 :
    m5a_12b_evBoxOk 14 ⟨61, 63, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_2 :
    m5a_12b_evBoxOk 14 ⟨63, 65, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_3 :
    m5a_12b_evBoxOk 14 ⟨65, 67, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_4 :
    m5a_12b_evBoxOk 14 ⟨67, 68, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_5 :
    m5a_12b_evBoxOk 14 ⟨68, 69, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_6 :
    m5a_12b_evBoxOk 14 ⟨69, 70, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_7 :
    m5a_12b_evBoxOk 14 ⟨70, 71, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_8 :
    m5a_12b_evBoxOk 14 ⟨71, 72, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_9 :
    m5a_12b_evBoxOk 14 ⟨72, 73, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_10 :
    m5a_12b_evBoxOk 14 ⟨73, 74, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_11 :
    m5a_12b_evBoxOk 14 ⟨74, 75, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_12 :
    m5a_12b_evBoxOk 14 ⟨75, 76, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_13 :
    m5a_12b_evBoxOk 14 ⟨38, 39, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_14 :
    m5a_12b_evBoxOk 14 ⟨39, 40, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_15 :
    m5a_12b_evBoxOk 14 ⟨40, 41, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_16 :
    m5a_12b_evBoxOk 14 ⟨41, 42, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_17 :
    m5a_12b_evBoxOk 14 ⟨42, 43, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_18 :
    m5a_12b_evBoxOk 14 ⟨43, 44, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_19 :
    m5a_12b_evBoxOk 14 ⟨44, 45, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_20 :
    m5a_12b_evBoxOk 14 ⟨45, 46, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_21 :
    m5a_12b_evBoxOk 14 ⟨46, 47, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_22 :
    m5a_12b_evBoxOk 14 ⟨47, 49, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_23 :
    m5a_12b_evBoxOk 14 ⟨49, 51, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_24 :
    m5a_12b_evBoxOk 14 ⟨51, 53, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_25 :
    m5a_12b_evBoxOk 14 ⟨53, 55, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_26 :
    m5a_12b_evBoxOk 14 ⟨55, 57, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_27 :
    m5a_12b_evBoxOk 14 ⟨57, 59, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_28 :
    m5a_12b_evBoxOk 14 ⟨59, 61, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_29 :
    m5a_12b_evBoxOk 14 ⟨61, 63, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_30 :
    m5a_12b_evBoxOk 14 ⟨63, 65, 2, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_31 :
    m5a_12b_evBoxOk 14 ⟨65, 67, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_32 :
    m5a_12b_evBoxOk 14 ⟨67, 69, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_33 :
    m5a_12b_evBoxOk 14 ⟨69, 71, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_34 :
    m5a_12b_evBoxOk 14 ⟨71, 73, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_35 :
    m5a_12b_evBoxOk 14 ⟨73, 75, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_36 :
    m5a_12b_evBoxOk 14 ⟨75, 79, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev14_37 :
    m5a_12b_evBoxOk 14 ⟨79, 80, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m5a_12b_ev14_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_12b_m11 m5a_12b_m12 m5a_12b_m22
      m5a_12b_m11Col m5a_12b_m12Col m5a_12b_m22Col
      m5a_12b_hsI m5a_12b_hσI m5a_12b_heI
      14 40 1 15 1 m5a_12b_ev14_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev14_37 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m5a_12b_ev16_0 :
    m5a_12b_evBoxOk 16 ⟨34, 35, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev16_1 :
    m5a_12b_evBoxOk 16 ⟨35, 36, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev16_2 :
    m5a_12b_evBoxOk 16 ⟨36, 37, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev16_3 :
    m5a_12b_evBoxOk 16 ⟨37, 38, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev16_4 :
    m5a_12b_evBoxOk 16 ⟨38, 39, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev16_5 :
    m5a_12b_evBoxOk 16 ⟨78, 79, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev16_6 :
    m5a_12b_evBoxOk 16 ⟨79, 80, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev16_7 :
    m5a_12b_evBoxOk 16 ⟨80, 81, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev16_8 :
    m5a_12b_evBoxOk 16 ⟨81, 82, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev16_9 :
    m5a_12b_evBoxOk 16 ⟨82, 83, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev16_10 :
    m5a_12b_evBoxOk 16 ⟨83, 85, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev16_11 :
    m5a_12b_evBoxOk 16 ⟨85, 87, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev16_12 :
    m5a_12b_evBoxOk 16 ⟨87, 89, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev16_13 :
    m5a_12b_evBoxOk 16 ⟨89, 91, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev16_14 :
    m5a_12b_evBoxOk 16 ⟨91, 93, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev16_15 :
    m5a_12b_evBoxOk 16 ⟨93, 95, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev16_16 :
    m5a_12b_evBoxOk 16 ⟨95, 97, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev16_17 :
    m5a_12b_evBoxOk 16 ⟨97, 99, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev16_18 :
    m5a_12b_evBoxOk 16 ⟨99, 103, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev16_19 :
    m5a_12b_evBoxOk 16 ⟨103, 107, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev16_20 :
    m5a_12b_evBoxOk 16 ⟨107, 111, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev16_21 :
    m5a_12b_evBoxOk 16 ⟨111, 115, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev16_22 :
    m5a_12b_evBoxOk 16 ⟨115, 119, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev16_23 :
    m5a_12b_evBoxOk 16 ⟨119, 123, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev16_24 :
    m5a_12b_evBoxOk 16 ⟨123, 127, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev16_25 :
    m5a_12b_evBoxOk 16 ⟨127, 131, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev16_26 :
    m5a_12b_evBoxOk 16 ⟨131, 135, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev16_27 :
    m5a_12b_evBoxOk 16 ⟨135, 139, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev16_28 :
    m5a_12b_evBoxOk 16 ⟨139, 143, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev16_29 :
    m5a_12b_evBoxOk 16 ⟨143, 147, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev16_30 :
    m5a_12b_evBoxOk 16 ⟨147, 151, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev16_31 :
    m5a_12b_evBoxOk 16 ⟨151, 159, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev16_32 :
    m5a_12b_evBoxOk 16 ⟨159, 160, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m5a_12b_ev16_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_12b_m11 m5a_12b_m12 m5a_12b_m22
      m5a_12b_m11Col m5a_12b_m12Col m5a_12b_m22Col
      m5a_12b_hsI m5a_12b_hσI m5a_12b_heI
      16 40 1 17 1 m5a_12b_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev16_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev16_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev16_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev16_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev16_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev16_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev16_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev16_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev16_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev16_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev16_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev16_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev16_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev16_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev16_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev16_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev16_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev16_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev16_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev16_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev16_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev16_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev16_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev16_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev16_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev16_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev16_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev16_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev16_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev16_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev16_32 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m5a_12b_ev18_0 :
    m5a_12b_evBoxOk 18 ⟨38, 39, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev18_1 :
    m5a_12b_evBoxOk 18 ⟨39, 40, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev18_2 :
    m5a_12b_evBoxOk 18 ⟨40, 41, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev18_3 :
    m5a_12b_evBoxOk 18 ⟨41, 42, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev18_4 :
    m5a_12b_evBoxOk 18 ⟨42, 43, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev18_5 :
    m5a_12b_evBoxOk 18 ⟨43, 44, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev18_6 :
    m5a_12b_evBoxOk 18 ⟨44, 45, 2, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev18_7 :
    m5a_12b_evBoxOk 18 ⟨45, 46, 2, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev18_8 :
    m5a_12b_evBoxOk 18 ⟨46, 47, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev18_9 :
    m5a_12b_evBoxOk 18 ⟨47, 48, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev18_10 :
    m5a_12b_evBoxOk 18 ⟨48, 49, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev18_11 :
    m5a_12b_evBoxOk 18 ⟨49, 50, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev18_12 :
    m5a_12b_evBoxOk 18 ⟨50, 51, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev18_13 :
    m5a_12b_evBoxOk 18 ⟨51, 52, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev18_14 :
    m5a_12b_evBoxOk 18 ⟨52, 53, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev18_15 :
    m5a_12b_evBoxOk 18 ⟨53, 55, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev18_16 :
    m5a_12b_evBoxOk 18 ⟨55, 57, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev18_17 :
    m5a_12b_evBoxOk 18 ⟨57, 59, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev18_18 :
    m5a_12b_evBoxOk 18 ⟨59, 61, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev18_19 :
    m5a_12b_evBoxOk 18 ⟨61, 63, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev18_20 :
    m5a_12b_evBoxOk 18 ⟨63, 65, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev18_21 :
    m5a_12b_evBoxOk 18 ⟨65, 67, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev18_22 :
    m5a_12b_evBoxOk 18 ⟨67, 69, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev18_23 :
    m5a_12b_evBoxOk 18 ⟨69, 71, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev18_24 :
    m5a_12b_evBoxOk 18 ⟨71, 73, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev18_25 :
    m5a_12b_evBoxOk 18 ⟨73, 75, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev18_26 :
    m5a_12b_evBoxOk 18 ⟨75, 77, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_12b_ev18_27 :
    m5a_12b_evBoxOk 18 ⟨77, 80, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m5a_12b_ev18_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_12b_m11 m5a_12b_m12 m5a_12b_m22
      m5a_12b_m11Col m5a_12b_m12Col m5a_12b_m22Col
      m5a_12b_hsI m5a_12b_hσI m5a_12b_heI
      18 40 1 19 1 m5a_12b_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev18_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev18_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev18_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev18_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev18_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev18_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev18_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev18_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev18_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev18_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev18_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev18_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev18_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev18_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev18_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev18_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev18_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev18_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev18_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev18_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev18_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev18_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev18_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev18_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev18_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev18_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev18_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_12b_ev18_27 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
