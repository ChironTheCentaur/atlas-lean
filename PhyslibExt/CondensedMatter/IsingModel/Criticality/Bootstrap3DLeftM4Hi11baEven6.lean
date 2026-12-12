/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi11baCore

/-!
# Mixed Even Chunk 6 for `[0.5085,0.509]x[1.26625,1.268125]` (`P46-C2b-7`)

Even spins `ℓ ∈ [14..20]` for `m4hi_11ba` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4hi_11ba_ev14_0 :
    m4hi_11ba_evBoxOk 14 ⟨60, 61, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_1 :
    m4hi_11ba_evBoxOk 14 ⟨61, 62, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_2 :
    m4hi_11ba_evBoxOk 14 ⟨62, 63, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_3 :
    m4hi_11ba_evBoxOk 14 ⟨63, 64, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_4 :
    m4hi_11ba_evBoxOk 14 ⟨64, 65, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_5 :
    m4hi_11ba_evBoxOk 14 ⟨65, 66, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_6 :
    m4hi_11ba_evBoxOk 14 ⟨66, 67, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_7 :
    m4hi_11ba_evBoxOk 14 ⟨67, 68, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_8 :
    m4hi_11ba_evBoxOk 14 ⟨68, 69, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_9 :
    m4hi_11ba_evBoxOk 14 ⟨69, 70, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_10 :
    m4hi_11ba_evBoxOk 14 ⟨70, 71, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_11 :
    m4hi_11ba_evBoxOk 14 ⟨71, 72, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_12 :
    m4hi_11ba_evBoxOk 14 ⟨72, 73, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_13 :
    m4hi_11ba_evBoxOk 14 ⟨73, 75, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_14 :
    m4hi_11ba_evBoxOk 14 ⟨75, 77, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_15 :
    m4hi_11ba_evBoxOk 14 ⟨77, 79, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_16 :
    m4hi_11ba_evBoxOk 14 ⟨79, 81, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_17 :
    m4hi_11ba_evBoxOk 14 ⟨81, 83, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_18 :
    m4hi_11ba_evBoxOk 14 ⟨83, 85, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_19 :
    m4hi_11ba_evBoxOk 14 ⟨85, 87, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_20 :
    m4hi_11ba_evBoxOk 14 ⟨87, 89, 4, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_21 :
    m4hi_11ba_evBoxOk 14 ⟨89, 93, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_22 :
    m4hi_11ba_evBoxOk 14 ⟨93, 97, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_23 :
    m4hi_11ba_evBoxOk 14 ⟨97, 101, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_24 :
    m4hi_11ba_evBoxOk 14 ⟨101, 105, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_25 :
    m4hi_11ba_evBoxOk 14 ⟨105, 109, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_26 :
    m4hi_11ba_evBoxOk 14 ⟨109, 113, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_27 :
    m4hi_11ba_evBoxOk 14 ⟨113, 117, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_28 :
    m4hi_11ba_evBoxOk 14 ⟨117, 121, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_29 :
    m4hi_11ba_evBoxOk 14 ⟨121, 125, 4, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_30 :
    m4hi_11ba_evBoxOk 14 ⟨125, 129, 4, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_31 :
    m4hi_11ba_evBoxOk 14 ⟨129, 133, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_32 :
    m4hi_11ba_evBoxOk 14 ⟨133, 137, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_33 :
    m4hi_11ba_evBoxOk 14 ⟨137, 141, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_34 :
    m4hi_11ba_evBoxOk 14 ⟨141, 145, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_35 :
    m4hi_11ba_evBoxOk 14 ⟨145, 149, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_36 :
    m4hi_11ba_evBoxOk 14 ⟨149, 157, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev14_37 :
    m4hi_11ba_evBoxOk 14 ⟨157, 160, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m4hi_11ba_ev14_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11ba_m11 m4hi_11ba_m12 m4hi_11ba_m22
      m4hi_11ba_m11Col m4hi_11ba_m12Col m4hi_11ba_m22Col
      m4hi_11ba_hsI m4hi_11ba_hσI m4hi_11ba_heI
      14 40 1 15 1 m4hi_11ba_ev14_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev14_37 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m4hi_11ba_ev16_0 :
    m4hi_11ba_evBoxOk 16 ⟨34, 35, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev16_1 :
    m4hi_11ba_evBoxOk 16 ⟨35, 36, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev16_2 :
    m4hi_11ba_evBoxOk 16 ⟨72, 73, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev16_3 :
    m4hi_11ba_evBoxOk 16 ⟨73, 74, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev16_4 :
    m4hi_11ba_evBoxOk 16 ⟨74, 75, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev16_5 :
    m4hi_11ba_evBoxOk 16 ⟨75, 76, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev16_6 :
    m4hi_11ba_evBoxOk 16 ⟨76, 77, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev16_7 :
    m4hi_11ba_evBoxOk 16 ⟨77, 78, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev16_8 :
    m4hi_11ba_evBoxOk 16 ⟨78, 79, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev16_9 :
    m4hi_11ba_evBoxOk 16 ⟨79, 80, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev16_10 :
    m4hi_11ba_evBoxOk 16 ⟨40, 41, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev16_11 :
    m4hi_11ba_evBoxOk 16 ⟨41, 42, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev16_12 :
    m4hi_11ba_evBoxOk 16 ⟨42, 43, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev16_13 :
    m4hi_11ba_evBoxOk 16 ⟨43, 44, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev16_14 :
    m4hi_11ba_evBoxOk 16 ⟨44, 45, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev16_15 :
    m4hi_11ba_evBoxOk 16 ⟨45, 46, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev16_16 :
    m4hi_11ba_evBoxOk 16 ⟨46, 47, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev16_17 :
    m4hi_11ba_evBoxOk 16 ⟨47, 49, 2, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev16_18 :
    m4hi_11ba_evBoxOk 16 ⟨49, 51, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev16_19 :
    m4hi_11ba_evBoxOk 16 ⟨51, 53, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev16_20 :
    m4hi_11ba_evBoxOk 16 ⟨53, 55, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev16_21 :
    m4hi_11ba_evBoxOk 16 ⟨55, 57, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev16_22 :
    m4hi_11ba_evBoxOk 16 ⟨57, 59, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev16_23 :
    m4hi_11ba_evBoxOk 16 ⟨59, 61, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev16_24 :
    m4hi_11ba_evBoxOk 16 ⟨61, 63, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev16_25 :
    m4hi_11ba_evBoxOk 16 ⟨63, 65, 2, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev16_26 :
    m4hi_11ba_evBoxOk 16 ⟨65, 67, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev16_27 :
    m4hi_11ba_evBoxOk 16 ⟨67, 69, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev16_28 :
    m4hi_11ba_evBoxOk 16 ⟨69, 71, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev16_29 :
    m4hi_11ba_evBoxOk 16 ⟨71, 73, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev16_30 :
    m4hi_11ba_evBoxOk 16 ⟨73, 77, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev16_31 :
    m4hi_11ba_evBoxOk 16 ⟨77, 80, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m4hi_11ba_ev16_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11ba_m11 m4hi_11ba_m12 m4hi_11ba_m22
      m4hi_11ba_m11Col m4hi_11ba_m12Col m4hi_11ba_m22Col
      m4hi_11ba_hsI m4hi_11ba_hσI m4hi_11ba_heI
      16 40 1 17 1 m4hi_11ba_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev16_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev16_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev16_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev16_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev16_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev16_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev16_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev16_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev16_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev16_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev16_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev16_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev16_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev16_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev16_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev16_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev16_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev16_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev16_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev16_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev16_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev16_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev16_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev16_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev16_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev16_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev16_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev16_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev16_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev16_31 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m4hi_11ba_ev18_0 :
    m4hi_11ba_evBoxOk 18 ⟨38, 39, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev18_1 :
    m4hi_11ba_evBoxOk 18 ⟨39, 40, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev18_2 :
    m4hi_11ba_evBoxOk 18 ⟨40, 41, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev18_3 :
    m4hi_11ba_evBoxOk 18 ⟨41, 42, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev18_4 :
    m4hi_11ba_evBoxOk 18 ⟨84, 85, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev18_5 :
    m4hi_11ba_evBoxOk 18 ⟨85, 86, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev18_6 :
    m4hi_11ba_evBoxOk 18 ⟨43, 44, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev18_7 :
    m4hi_11ba_evBoxOk 18 ⟨44, 45, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev18_8 :
    m4hi_11ba_evBoxOk 18 ⟨45, 46, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev18_9 :
    m4hi_11ba_evBoxOk 18 ⟨46, 47, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev18_10 :
    m4hi_11ba_evBoxOk 18 ⟨47, 48, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev18_11 :
    m4hi_11ba_evBoxOk 18 ⟨48, 49, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev18_12 :
    m4hi_11ba_evBoxOk 18 ⟨49, 50, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev18_13 :
    m4hi_11ba_evBoxOk 18 ⟨25, 26, 1, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev18_14 :
    m4hi_11ba_evBoxOk 18 ⟨26, 27, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev18_15 :
    m4hi_11ba_evBoxOk 18 ⟨27, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev18_16 :
    m4hi_11ba_evBoxOk 18 ⟨28, 29, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev18_17 :
    m4hi_11ba_evBoxOk 18 ⟨29, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev18_18 :
    m4hi_11ba_evBoxOk 18 ⟨30, 31, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev18_19 :
    m4hi_11ba_evBoxOk 18 ⟨31, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev18_20 :
    m4hi_11ba_evBoxOk 18 ⟨32, 33, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev18_21 :
    m4hi_11ba_evBoxOk 18 ⟨33, 34, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev18_22 :
    m4hi_11ba_evBoxOk 18 ⟨34, 35, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev18_23 :
    m4hi_11ba_evBoxOk 18 ⟨35, 36, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev18_24 :
    m4hi_11ba_evBoxOk 18 ⟨36, 37, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev18_25 :
    m4hi_11ba_evBoxOk 18 ⟨37, 39, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev18_26 :
    m4hi_11ba_evBoxOk 18 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m4hi_11ba_ev18_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11ba_m11 m4hi_11ba_m12 m4hi_11ba_m22
      m4hi_11ba_m11Col m4hi_11ba_m12Col m4hi_11ba_m22Col
      m4hi_11ba_hsI m4hi_11ba_hσI m4hi_11ba_heI
      18 40 1 19 1 m4hi_11ba_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev18_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev18_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev18_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev18_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev18_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev18_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev18_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev18_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev18_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev18_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev18_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev18_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev18_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev18_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev18_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev18_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev18_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev18_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev18_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev18_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev18_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev18_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev18_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev18_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev18_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev18_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev18_26 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m4hi_11ba_ev20_0 :
    m4hi_11ba_evBoxOk 20 ⟨42, 43, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev20_1 :
    m4hi_11ba_evBoxOk 20 ⟨43, 44, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev20_2 :
    m4hi_11ba_evBoxOk 20 ⟨44, 45, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev20_3 :
    m4hi_11ba_evBoxOk 20 ⟨45, 46, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev20_4 :
    m4hi_11ba_evBoxOk 20 ⟨46, 47, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev20_5 :
    m4hi_11ba_evBoxOk 20 ⟨47, 48, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev20_6 :
    m4hi_11ba_evBoxOk 20 ⟨48, 49, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev20_7 :
    m4hi_11ba_evBoxOk 20 ⟨49, 50, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev20_8 :
    m4hi_11ba_evBoxOk 20 ⟨50, 51, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev20_9 :
    m4hi_11ba_evBoxOk 20 ⟨51, 52, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev20_10 :
    m4hi_11ba_evBoxOk 20 ⟨52, 53, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev20_11 :
    m4hi_11ba_evBoxOk 20 ⟨53, 55, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev20_12 :
    m4hi_11ba_evBoxOk 20 ⟨55, 57, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev20_13 :
    m4hi_11ba_evBoxOk 20 ⟨57, 59, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev20_14 :
    m4hi_11ba_evBoxOk 20 ⟨59, 61, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev20_15 :
    m4hi_11ba_evBoxOk 20 ⟨61, 63, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev20_16 :
    m4hi_11ba_evBoxOk 20 ⟨63, 65, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev20_17 :
    m4hi_11ba_evBoxOk 20 ⟨65, 67, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev20_18 :
    m4hi_11ba_evBoxOk 20 ⟨67, 69, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev20_19 :
    m4hi_11ba_evBoxOk 20 ⟨69, 71, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev20_20 :
    m4hi_11ba_evBoxOk 20 ⟨71, 73, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev20_21 :
    m4hi_11ba_evBoxOk 20 ⟨73, 75, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev20_22 :
    m4hi_11ba_evBoxOk 20 ⟨75, 79, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev20_23 :
    m4hi_11ba_evBoxOk 20 ⟨79, 80, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m4hi_11ba_ev20_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11ba_m11 m4hi_11ba_m12 m4hi_11ba_m22
      m4hi_11ba_m11Col m4hi_11ba_m12Col m4hi_11ba_m22Col
      m4hi_11ba_hsI m4hi_11ba_hσI m4hi_11ba_heI
      20 40 1 21 1 m4hi_11ba_ev20_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev20_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev20_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev20_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev20_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev20_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev20_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev20_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev20_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev20_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev20_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev20_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev20_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev20_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev20_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev20_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev20_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev20_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev20_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev20_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev20_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev20_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev20_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev20_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev20_23 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
