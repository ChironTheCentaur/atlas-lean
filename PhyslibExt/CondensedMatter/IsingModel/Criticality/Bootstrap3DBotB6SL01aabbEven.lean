/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL01aabbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL01aabbEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL01aabbEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL01aabbEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL01aabbEven3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL01aabbEven4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL01aabbEven5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL01aabbEven6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL01aabbEven7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL01aabbEven8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL01aabbEven9

/-!
# Mixed Even (Final) for `[0.517744,0.517787]x[1.396875,1.397]` (`P46-C2b-7`)

Even spins `ℓ ∈ [26..46]` for `b6sl_01aabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sl_01aabb_ev26_0 :
    b6sl_01aabb_evBoxOk 26 ⟨54, 55, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_1 :
    b6sl_01aabb_evBoxOk 26 ⟨55, 56, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_2 :
    b6sl_01aabb_evBoxOk 26 ⟨56, 57, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_3 :
    b6sl_01aabb_evBoxOk 26 ⟨57, 58, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_4 :
    b6sl_01aabb_evBoxOk 26 ⟨58, 59, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_5 :
    b6sl_01aabb_evBoxOk 26 ⟨59, 60, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_6 :
    b6sl_01aabb_evBoxOk 26 ⟨60, 61, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_7 :
    b6sl_01aabb_evBoxOk 26 ⟨61, 62, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_8 :
    b6sl_01aabb_evBoxOk 26 ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_9 :
    b6sl_01aabb_evBoxOk 26 ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_10 :
    b6sl_01aabb_evBoxOk 26 ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_11 :
    b6sl_01aabb_evBoxOk 26 ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_12 :
    b6sl_01aabb_evBoxOk 26 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_13 :
    b6sl_01aabb_evBoxOk 26 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_14 :
    b6sl_01aabb_evBoxOk 26 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_15 :
    b6sl_01aabb_evBoxOk 26 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_16 :
    b6sl_01aabb_evBoxOk 26 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_17 :
    b6sl_01aabb_evBoxOk 26 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_18 :
    b6sl_01aabb_evBoxOk 26 ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_19 :
    b6sl_01aabb_evBoxOk 26 ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_20 :
    b6sl_01aabb_evBoxOk 26 ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_21 :
    b6sl_01aabb_evBoxOk 26 ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_22 :
    b6sl_01aabb_evBoxOk 26 ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_23 :
    b6sl_01aabb_evBoxOk 26 ⟨77, 78, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_24 :
    b6sl_01aabb_evBoxOk 26 ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_25 :
    b6sl_01aabb_evBoxOk 26 ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_26 :
    b6sl_01aabb_evBoxOk 26 ⟨80, 81, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_27 :
    b6sl_01aabb_evBoxOk 26 ⟨81, 82, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_28 :
    b6sl_01aabb_evBoxOk 26 ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_29 :
    b6sl_01aabb_evBoxOk 26 ⟨83, 84, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_30 :
    b6sl_01aabb_evBoxOk 26 ⟨84, 85, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_31 :
    b6sl_01aabb_evBoxOk 26 ⟨85, 86, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_32 :
    b6sl_01aabb_evBoxOk 26 ⟨86, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_33 :
    b6sl_01aabb_evBoxOk 26 ⟨87, 88, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_34 :
    b6sl_01aabb_evBoxOk 26 ⟨88, 89, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_35 :
    b6sl_01aabb_evBoxOk 26 ⟨89, 90, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_36 :
    b6sl_01aabb_evBoxOk 26 ⟨90, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_37 :
    b6sl_01aabb_evBoxOk 26 ⟨91, 92, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_38 :
    b6sl_01aabb_evBoxOk 26 ⟨92, 93, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_39 :
    b6sl_01aabb_evBoxOk 26 ⟨93, 94, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_40 :
    b6sl_01aabb_evBoxOk 26 ⟨94, 95, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_41 :
    b6sl_01aabb_evBoxOk 26 ⟨95, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev26_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01aabb_m11 b6sl_01aabb_m12 b6sl_01aabb_m22
      b6sl_01aabb_m11Col b6sl_01aabb_m12Col b6sl_01aabb_m22Col
      b6sl_01aabb_hsI b6sl_01aabb_hσI b6sl_01aabb_heI
      26 48 1 27 1 b6sl_01aabb_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev26_41 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6sl_01aabb_ev28_0 :
    b6sl_01aabb_evBoxOk 28 ⟨58, 59, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_1 :
    b6sl_01aabb_evBoxOk 28 ⟨59, 60, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_2 :
    b6sl_01aabb_evBoxOk 28 ⟨60, 61, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_3 :
    b6sl_01aabb_evBoxOk 28 ⟨61, 62, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_4 :
    b6sl_01aabb_evBoxOk 28 ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_5 :
    b6sl_01aabb_evBoxOk 28 ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_6 :
    b6sl_01aabb_evBoxOk 28 ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_7 :
    b6sl_01aabb_evBoxOk 28 ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_8 :
    b6sl_01aabb_evBoxOk 28 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_9 :
    b6sl_01aabb_evBoxOk 28 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_10 :
    b6sl_01aabb_evBoxOk 28 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_11 :
    b6sl_01aabb_evBoxOk 28 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_12 :
    b6sl_01aabb_evBoxOk 28 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_13 :
    b6sl_01aabb_evBoxOk 28 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_14 :
    b6sl_01aabb_evBoxOk 28 ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_15 :
    b6sl_01aabb_evBoxOk 28 ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_16 :
    b6sl_01aabb_evBoxOk 28 ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_17 :
    b6sl_01aabb_evBoxOk 28 ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_18 :
    b6sl_01aabb_evBoxOk 28 ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_19 :
    b6sl_01aabb_evBoxOk 28 ⟨77, 78, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_20 :
    b6sl_01aabb_evBoxOk 28 ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_21 :
    b6sl_01aabb_evBoxOk 28 ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_22 :
    b6sl_01aabb_evBoxOk 28 ⟨80, 81, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_23 :
    b6sl_01aabb_evBoxOk 28 ⟨81, 82, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_24 :
    b6sl_01aabb_evBoxOk 28 ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_25 :
    b6sl_01aabb_evBoxOk 28 ⟨83, 84, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_26 :
    b6sl_01aabb_evBoxOk 28 ⟨84, 85, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_27 :
    b6sl_01aabb_evBoxOk 28 ⟨85, 86, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_28 :
    b6sl_01aabb_evBoxOk 28 ⟨86, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_29 :
    b6sl_01aabb_evBoxOk 28 ⟨87, 88, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_30 :
    b6sl_01aabb_evBoxOk 28 ⟨88, 89, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_31 :
    b6sl_01aabb_evBoxOk 28 ⟨89, 90, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_32 :
    b6sl_01aabb_evBoxOk 28 ⟨90, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_33 :
    b6sl_01aabb_evBoxOk 28 ⟨91, 92, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_34 :
    b6sl_01aabb_evBoxOk 28 ⟨92, 93, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_35 :
    b6sl_01aabb_evBoxOk 28 ⟨93, 94, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_36 :
    b6sl_01aabb_evBoxOk 28 ⟨94, 95, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_37 :
    b6sl_01aabb_evBoxOk 28 ⟨95, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev28_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01aabb_m11 b6sl_01aabb_m12 b6sl_01aabb_m22
      b6sl_01aabb_m11Col b6sl_01aabb_m12Col b6sl_01aabb_m22Col
      b6sl_01aabb_hsI b6sl_01aabb_hσI b6sl_01aabb_heI
      28 48 1 29 1 b6sl_01aabb_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev28_37 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6sl_01aabb_ev30_0 :
    b6sl_01aabb_evBoxOk 30 ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev30_1 :
    b6sl_01aabb_evBoxOk 30 ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev30_2 :
    b6sl_01aabb_evBoxOk 30 ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev30_3 :
    b6sl_01aabb_evBoxOk 30 ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev30_4 :
    b6sl_01aabb_evBoxOk 30 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev30_5 :
    b6sl_01aabb_evBoxOk 30 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev30_6 :
    b6sl_01aabb_evBoxOk 30 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev30_7 :
    b6sl_01aabb_evBoxOk 30 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev30_8 :
    b6sl_01aabb_evBoxOk 30 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev30_9 :
    b6sl_01aabb_evBoxOk 30 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev30_10 :
    b6sl_01aabb_evBoxOk 30 ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev30_11 :
    b6sl_01aabb_evBoxOk 30 ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev30_12 :
    b6sl_01aabb_evBoxOk 30 ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev30_13 :
    b6sl_01aabb_evBoxOk 30 ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev30_14 :
    b6sl_01aabb_evBoxOk 30 ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev30_15 :
    b6sl_01aabb_evBoxOk 30 ⟨77, 78, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev30_16 :
    b6sl_01aabb_evBoxOk 30 ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev30_17 :
    b6sl_01aabb_evBoxOk 30 ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev30_18 :
    b6sl_01aabb_evBoxOk 30 ⟨80, 81, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev30_19 :
    b6sl_01aabb_evBoxOk 30 ⟨81, 82, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev30_20 :
    b6sl_01aabb_evBoxOk 30 ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev30_21 :
    b6sl_01aabb_evBoxOk 30 ⟨83, 84, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev30_22 :
    b6sl_01aabb_evBoxOk 30 ⟨84, 85, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev30_23 :
    b6sl_01aabb_evBoxOk 30 ⟨85, 86, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev30_24 :
    b6sl_01aabb_evBoxOk 30 ⟨86, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev30_25 :
    b6sl_01aabb_evBoxOk 30 ⟨87, 88, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev30_26 :
    b6sl_01aabb_evBoxOk 30 ⟨88, 89, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev30_27 :
    b6sl_01aabb_evBoxOk 30 ⟨89, 90, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev30_28 :
    b6sl_01aabb_evBoxOk 30 ⟨90, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev30_29 :
    b6sl_01aabb_evBoxOk 30 ⟨91, 92, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev30_30 :
    b6sl_01aabb_evBoxOk 30 ⟨92, 93, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev30_31 :
    b6sl_01aabb_evBoxOk 30 ⟨93, 94, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev30_32 :
    b6sl_01aabb_evBoxOk 30 ⟨94, 95, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev30_33 :
    b6sl_01aabb_evBoxOk 30 ⟨95, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev30_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01aabb_m11 b6sl_01aabb_m12 b6sl_01aabb_m22
      b6sl_01aabb_m11Col b6sl_01aabb_m12Col b6sl_01aabb_m22Col
      b6sl_01aabb_hsI b6sl_01aabb_hσI b6sl_01aabb_heI
      30 48 1 31 1 b6sl_01aabb_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev30_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev30_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev30_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev30_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev30_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev30_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev30_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev30_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev30_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev30_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev30_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev30_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev30_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev30_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev30_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev30_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev30_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev30_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev30_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev30_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev30_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev30_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev30_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev30_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev30_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev30_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev30_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev30_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev30_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev30_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev30_33 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6sl_01aabb_ev32_0 :
    b6sl_01aabb_evBoxOk 32 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev32_1 :
    b6sl_01aabb_evBoxOk 32 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev32_2 :
    b6sl_01aabb_evBoxOk 32 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev32_3 :
    b6sl_01aabb_evBoxOk 32 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev32_4 :
    b6sl_01aabb_evBoxOk 32 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev32_5 :
    b6sl_01aabb_evBoxOk 32 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev32_6 :
    b6sl_01aabb_evBoxOk 32 ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev32_7 :
    b6sl_01aabb_evBoxOk 32 ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev32_8 :
    b6sl_01aabb_evBoxOk 32 ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev32_9 :
    b6sl_01aabb_evBoxOk 32 ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev32_10 :
    b6sl_01aabb_evBoxOk 32 ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev32_11 :
    b6sl_01aabb_evBoxOk 32 ⟨77, 78, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev32_12 :
    b6sl_01aabb_evBoxOk 32 ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev32_13 :
    b6sl_01aabb_evBoxOk 32 ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev32_14 :
    b6sl_01aabb_evBoxOk 32 ⟨80, 81, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev32_15 :
    b6sl_01aabb_evBoxOk 32 ⟨81, 82, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev32_16 :
    b6sl_01aabb_evBoxOk 32 ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev32_17 :
    b6sl_01aabb_evBoxOk 32 ⟨83, 84, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev32_18 :
    b6sl_01aabb_evBoxOk 32 ⟨84, 85, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev32_19 :
    b6sl_01aabb_evBoxOk 32 ⟨85, 86, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev32_20 :
    b6sl_01aabb_evBoxOk 32 ⟨86, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev32_21 :
    b6sl_01aabb_evBoxOk 32 ⟨87, 88, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev32_22 :
    b6sl_01aabb_evBoxOk 32 ⟨88, 89, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev32_23 :
    b6sl_01aabb_evBoxOk 32 ⟨89, 90, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev32_24 :
    b6sl_01aabb_evBoxOk 32 ⟨90, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev32_25 :
    b6sl_01aabb_evBoxOk 32 ⟨91, 92, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev32_26 :
    b6sl_01aabb_evBoxOk 32 ⟨92, 93, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev32_27 :
    b6sl_01aabb_evBoxOk 32 ⟨93, 94, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev32_28 :
    b6sl_01aabb_evBoxOk 32 ⟨94, 95, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev32_29 :
    b6sl_01aabb_evBoxOk 32 ⟨95, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev32_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01aabb_m11 b6sl_01aabb_m12 b6sl_01aabb_m22
      b6sl_01aabb_m11Col b6sl_01aabb_m12Col b6sl_01aabb_m22Col
      b6sl_01aabb_hsI b6sl_01aabb_hσI b6sl_01aabb_heI
      32 48 1 33 1 b6sl_01aabb_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev32_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev32_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev32_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev32_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev32_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev32_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev32_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev32_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev32_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev32_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev32_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev32_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev32_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev32_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev32_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev32_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev32_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev32_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev32_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev32_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev32_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev32_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev32_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev32_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev32_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev32_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev32_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev32_29 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6sl_01aabb_ev34_0 :
    b6sl_01aabb_evBoxOk 34 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev34_1 :
    b6sl_01aabb_evBoxOk 34 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev34_2 :
    b6sl_01aabb_evBoxOk 34 ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev34_3 :
    b6sl_01aabb_evBoxOk 34 ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev34_4 :
    b6sl_01aabb_evBoxOk 34 ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev34_5 :
    b6sl_01aabb_evBoxOk 34 ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev34_6 :
    b6sl_01aabb_evBoxOk 34 ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev34_7 :
    b6sl_01aabb_evBoxOk 34 ⟨77, 78, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev34_8 :
    b6sl_01aabb_evBoxOk 34 ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev34_9 :
    b6sl_01aabb_evBoxOk 34 ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev34_10 :
    b6sl_01aabb_evBoxOk 34 ⟨80, 81, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev34_11 :
    b6sl_01aabb_evBoxOk 34 ⟨81, 82, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev34_12 :
    b6sl_01aabb_evBoxOk 34 ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev34_13 :
    b6sl_01aabb_evBoxOk 34 ⟨83, 84, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev34_14 :
    b6sl_01aabb_evBoxOk 34 ⟨84, 85, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev34_15 :
    b6sl_01aabb_evBoxOk 34 ⟨85, 86, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev34_16 :
    b6sl_01aabb_evBoxOk 34 ⟨86, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev34_17 :
    b6sl_01aabb_evBoxOk 34 ⟨87, 88, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev34_18 :
    b6sl_01aabb_evBoxOk 34 ⟨88, 89, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev34_19 :
    b6sl_01aabb_evBoxOk 34 ⟨89, 90, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev34_20 :
    b6sl_01aabb_evBoxOk 34 ⟨90, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev34_21 :
    b6sl_01aabb_evBoxOk 34 ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev34_22 :
    b6sl_01aabb_evBoxOk 34 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev34_23 :
    b6sl_01aabb_evBoxOk 34 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev34_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01aabb_m11 b6sl_01aabb_m12 b6sl_01aabb_m22
      b6sl_01aabb_m11Col b6sl_01aabb_m12Col b6sl_01aabb_m22Col
      b6sl_01aabb_hsI b6sl_01aabb_hσI b6sl_01aabb_heI
      34 48 1 35 1 b6sl_01aabb_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev34_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev34_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev34_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev34_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev34_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev34_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev34_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev34_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev34_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev34_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev34_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev34_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev34_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev34_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev34_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev34_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev34_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev34_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev34_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev34_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev34_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev34_23 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6sl_01aabb_ev36_0 :
    b6sl_01aabb_evBoxOk 36 ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev36_1 :
    b6sl_01aabb_evBoxOk 36 ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev36_2 :
    b6sl_01aabb_evBoxOk 36 ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev36_3 :
    b6sl_01aabb_evBoxOk 36 ⟨77, 78, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev36_4 :
    b6sl_01aabb_evBoxOk 36 ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev36_5 :
    b6sl_01aabb_evBoxOk 36 ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev36_6 :
    b6sl_01aabb_evBoxOk 36 ⟨80, 81, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev36_7 :
    b6sl_01aabb_evBoxOk 36 ⟨81, 82, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev36_8 :
    b6sl_01aabb_evBoxOk 36 ⟨41, 42, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev36_9 :
    b6sl_01aabb_evBoxOk 36 ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev36_10 :
    b6sl_01aabb_evBoxOk 36 ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev36_11 :
    b6sl_01aabb_evBoxOk 36 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev36_12 :
    b6sl_01aabb_evBoxOk 36 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev36_13 :
    b6sl_01aabb_evBoxOk 36 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev36_14 :
    b6sl_01aabb_evBoxOk 36 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev36_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01aabb_m11 b6sl_01aabb_m12 b6sl_01aabb_m22
      b6sl_01aabb_m11Col b6sl_01aabb_m12Col b6sl_01aabb_m22Col
      b6sl_01aabb_hsI b6sl_01aabb_hσI b6sl_01aabb_heI
      36 48 1 37 1 b6sl_01aabb_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev36_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev36_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev36_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev36_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev36_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev36_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev36_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev36_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev36_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev36_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev36_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev36_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev36_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev36_14 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6sl_01aabb_ev38_0 :
    b6sl_01aabb_evBoxOk 38 ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev38_1 :
    b6sl_01aabb_evBoxOk 38 ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev38_2 :
    b6sl_01aabb_evBoxOk 38 ⟨80, 81, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev38_3 :
    b6sl_01aabb_evBoxOk 38 ⟨81, 83, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev38_4 :
    b6sl_01aabb_evBoxOk 38 ⟨83, 85, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev38_5 :
    b6sl_01aabb_evBoxOk 38 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev38_6 :
    b6sl_01aabb_evBoxOk 38 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev38_7 :
    b6sl_01aabb_evBoxOk 38 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev38_8 :
    b6sl_01aabb_evBoxOk 38 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev38_9 :
    b6sl_01aabb_evBoxOk 38 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev38_10 :
    b6sl_01aabb_evBoxOk 38 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev38_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01aabb_m11 b6sl_01aabb_m12 b6sl_01aabb_m22
      b6sl_01aabb_m11Col b6sl_01aabb_m12Col b6sl_01aabb_m22Col
      b6sl_01aabb_hsI b6sl_01aabb_hσI b6sl_01aabb_heI
      38 48 1 39 1 b6sl_01aabb_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev38_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev38_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev38_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev38_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev38_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev38_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev38_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev38_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev38_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev38_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev38_10 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6sl_01aabb_ev40_0 :
    b6sl_01aabb_evBoxOk 40 ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev40_1 :
    b6sl_01aabb_evBoxOk 40 ⟨83, 84, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev40_2 :
    b6sl_01aabb_evBoxOk 40 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev40_3 :
    b6sl_01aabb_evBoxOk 40 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev40_4 :
    b6sl_01aabb_evBoxOk 40 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev40_5 :
    b6sl_01aabb_evBoxOk 40 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev40_6 :
    b6sl_01aabb_evBoxOk 40 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev40_7 :
    b6sl_01aabb_evBoxOk 40 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev40_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01aabb_m11 b6sl_01aabb_m12 b6sl_01aabb_m22
      b6sl_01aabb_m11Col b6sl_01aabb_m12Col b6sl_01aabb_m22Col
      b6sl_01aabb_hsI b6sl_01aabb_hσI b6sl_01aabb_heI
      40 48 1 41 1 b6sl_01aabb_ev40_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev40_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev40_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev40_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev40_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev40_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev40_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev40_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev40_7 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6sl_01aabb_ev42_0 :
    b6sl_01aabb_evBoxOk 42 ⟨86, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev42_1 :
    b6sl_01aabb_evBoxOk 42 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev42_2 :
    b6sl_01aabb_evBoxOk 42 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev42_3 :
    b6sl_01aabb_evBoxOk 42 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev42_4 :
    b6sl_01aabb_evBoxOk 42 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev42_5 :
    b6sl_01aabb_evBoxOk 42 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev42_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01aabb_m11 b6sl_01aabb_m12 b6sl_01aabb_m22
      b6sl_01aabb_m11Col b6sl_01aabb_m12Col b6sl_01aabb_m22Col
      b6sl_01aabb_hsI b6sl_01aabb_hσI b6sl_01aabb_heI
      42 48 1 43 1 b6sl_01aabb_ev42_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev42_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev42_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev42_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev42_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev42_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev42_5 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6sl_01aabb_ev44_0 :
    b6sl_01aabb_evBoxOk 44 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev44_1 :
    b6sl_01aabb_evBoxOk 44 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev44_2 :
    b6sl_01aabb_evBoxOk 44 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev44_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01aabb_m11 b6sl_01aabb_m12 b6sl_01aabb_m22
      b6sl_01aabb_m11Col b6sl_01aabb_m12Col b6sl_01aabb_m22Col
      b6sl_01aabb_hsI b6sl_01aabb_hσI b6sl_01aabb_heI
      44 48 1 45 1 b6sl_01aabb_ev44_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev44_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev44_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev44_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6sl_01aabb_ev46_0 :
    b6sl_01aabb_evBoxOk 46 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01aabb_m11 b6sl_01aabb_m12 b6sl_01aabb_m22
      b6sl_01aabb_m11Col b6sl_01aabb_m12Col b6sl_01aabb_m22Col
      b6sl_01aabb_hsI b6sl_01aabb_hσI b6sl_01aabb_heI
      46 48 1 47 1 b6sl_01aabb_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_ev46_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem b6sl_01aabb_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      b6sl_01aabb_m11 b6sl_01aabb_m12 b6sl_01aabb_m22
      b6sl_01aabb_m11Col b6sl_01aabb_m12Col b6sl_01aabb_m22Col
      82839 82846 223500 223520 160000
      48 1 b6sl_01aabb_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact b6sl_01aabb_ev0_ok
  | 1 => exact b6sl_01aabb_ev2_ok
  | 2 => exact b6sl_01aabb_ev4_ok
  | 3 => exact b6sl_01aabb_ev6_ok
  | 4 => exact b6sl_01aabb_ev8_ok
  | 5 => exact b6sl_01aabb_ev10_ok
  | 6 => exact b6sl_01aabb_ev12_ok
  | 7 => exact b6sl_01aabb_ev14_ok
  | 8 => exact b6sl_01aabb_ev16_ok
  | 9 => exact b6sl_01aabb_ev18_ok
  | 10 => exact b6sl_01aabb_ev20_ok
  | 11 => exact b6sl_01aabb_ev22_ok
  | 12 => exact b6sl_01aabb_ev24_ok
  | 13 => exact b6sl_01aabb_ev26_ok
  | 14 => exact b6sl_01aabb_ev28_ok
  | 15 => exact b6sl_01aabb_ev30_ok
  | 16 => exact b6sl_01aabb_ev32_ok
  | 17 => exact b6sl_01aabb_ev34_ok
  | 18 => exact b6sl_01aabb_ev36_ok
  | 19 => exact b6sl_01aabb_ev38_ok
  | 20 => exact b6sl_01aabb_ev40_ok
  | 21 => exact b6sl_01aabb_ev42_ok
  | 22 => exact b6sl_01aabb_ev44_ok
  | 23 => exact b6sl_01aabb_ev46_ok
  | _ + 24 => simp [b6sl_01aabb_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
