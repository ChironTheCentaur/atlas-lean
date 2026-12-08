/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS30Core

/-!
# Single Spin Chunk 8 for `[0.5060, 0.5075] x [1.27, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [34..38]` for `ltS30` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS30_sp34_0 :
    ltS30_boxOk 34 ⟨280, 281, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_1 :
    ltS30_boxOk 34 ⟨281, 282, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_2 :
    ltS30_boxOk 34 ⟨141, 142, 4, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_3 :
    ltS30_boxOk 34 ⟨142, 143, 4, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_4 :
    ltS30_boxOk 34 ⟨143, 144, 4, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_5 :
    ltS30_boxOk 34 ⟨144, 145, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_6 :
    ltS30_boxOk 34 ⟨145, 146, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_7 :
    ltS30_boxOk 34 ⟨146, 147, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_8 :
    ltS30_boxOk 34 ⟨147, 148, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_9 :
    ltS30_boxOk 34 ⟨148, 149, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_10 :
    ltS30_boxOk 34 ⟨149, 151, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_11 :
    ltS30_boxOk 34 ⟨151, 153, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_12 :
    ltS30_boxOk 34 ⟨153, 155, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_13 :
    ltS30_boxOk 34 ⟨155, 157, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_14 :
    ltS30_boxOk 34 ⟨157, 159, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_15 :
    ltS30_boxOk 34 ⟨159, 161, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_16 :
    ltS30_boxOk 34 ⟨161, 163, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_17 :
    ltS30_boxOk 34 ⟨163, 165, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_18 :
    ltS30_boxOk 34 ⟨165, 167, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_19 :
    ltS30_boxOk 34 ⟨167, 169, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_20 :
    ltS30_boxOk 34 ⟨169, 171, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_21 :
    ltS30_boxOk 34 ⟨171, 173, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_22 :
    ltS30_boxOk 34 ⟨173, 175, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_23 :
    ltS30_boxOk 34 ⟨175, 177, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_24 :
    ltS30_boxOk 34 ⟨177, 179, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_25 :
    ltS30_boxOk 34 ⟨179, 181, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_26 :
    ltS30_boxOk 34 ⟨181, 183, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_27 :
    ltS30_boxOk 34 ⟨183, 185, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_28 :
    ltS30_boxOk 34 ⟨185, 187, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_29 :
    ltS30_boxOk 34 ⟨187, 189, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_30 :
    ltS30_boxOk 34 ⟨189, 191, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_31 :
    ltS30_boxOk 34 ⟨191, 195, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_32 :
    ltS30_boxOk 34 ⟨195, 199, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_33 :
    ltS30_boxOk 34 ⟨199, 203, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_34 :
    ltS30_boxOk 34 ⟨203, 207, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_35 :
    ltS30_boxOk 34 ⟨207, 211, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_36 :
    ltS30_boxOk 34 ⟨211, 215, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_37 :
    ltS30_boxOk 34 ⟨215, 219, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_38 :
    ltS30_boxOk 34 ⟨219, 223, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_39 :
    ltS30_boxOk 34 ⟨223, 227, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_40 :
    ltS30_boxOk 34 ⟨227, 231, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_41 :
    ltS30_boxOk 34 ⟨231, 239, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_42 :
    ltS30_boxOk 34 ⟨239, 247, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_43 :
    ltS30_boxOk 34 ⟨247, 255, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_44 :
    ltS30_boxOk 34 ⟨255, 263, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_45 :
    ltS30_boxOk 34 ⟨263, 271, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_46 :
    ltS30_boxOk 34 ⟨271, 279, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp34_47 :
    ltS30_boxOk 34 ⟨279, 288, 4, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS30_sp34_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS30_m11 ltS30_m11Col ltS30_hsI
      34 72 1 35 1 ltS30_sp34_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp34_47 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS30_sp36_0 :
    ltS30_boxOk 36 ⟨296, 297, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_1 :
    ltS30_boxOk 36 ⟨297, 298, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_2 :
    ltS30_boxOk 36 ⟨149, 150, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_3 :
    ltS30_boxOk 36 ⟨150, 151, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_4 :
    ltS30_boxOk 36 ⟨151, 152, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_5 :
    ltS30_boxOk 36 ⟨152, 153, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_6 :
    ltS30_boxOk 36 ⟨153, 154, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_7 :
    ltS30_boxOk 36 ⟨154, 155, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_8 :
    ltS30_boxOk 36 ⟨155, 156, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_9 :
    ltS30_boxOk 36 ⟨156, 157, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_10 :
    ltS30_boxOk 36 ⟨157, 159, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_11 :
    ltS30_boxOk 36 ⟨159, 161, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_12 :
    ltS30_boxOk 36 ⟨161, 163, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_13 :
    ltS30_boxOk 36 ⟨163, 165, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_14 :
    ltS30_boxOk 36 ⟨165, 167, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_15 :
    ltS30_boxOk 36 ⟨167, 169, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_16 :
    ltS30_boxOk 36 ⟨169, 171, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_17 :
    ltS30_boxOk 36 ⟨171, 173, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_18 :
    ltS30_boxOk 36 ⟨173, 175, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_19 :
    ltS30_boxOk 36 ⟨175, 177, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_20 :
    ltS30_boxOk 36 ⟨177, 179, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_21 :
    ltS30_boxOk 36 ⟨179, 181, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_22 :
    ltS30_boxOk 36 ⟨181, 183, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_23 :
    ltS30_boxOk 36 ⟨183, 185, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_24 :
    ltS30_boxOk 36 ⟨185, 187, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_25 :
    ltS30_boxOk 36 ⟨187, 189, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_26 :
    ltS30_boxOk 36 ⟨189, 191, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_27 :
    ltS30_boxOk 36 ⟨191, 193, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_28 :
    ltS30_boxOk 36 ⟨193, 195, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_29 :
    ltS30_boxOk 36 ⟨195, 197, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_30 :
    ltS30_boxOk 36 ⟨197, 199, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_31 :
    ltS30_boxOk 36 ⟨199, 203, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_32 :
    ltS30_boxOk 36 ⟨203, 207, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_33 :
    ltS30_boxOk 36 ⟨207, 211, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_34 :
    ltS30_boxOk 36 ⟨211, 215, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_35 :
    ltS30_boxOk 36 ⟨215, 219, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_36 :
    ltS30_boxOk 36 ⟨219, 223, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_37 :
    ltS30_boxOk 36 ⟨223, 227, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_38 :
    ltS30_boxOk 36 ⟨227, 231, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_39 :
    ltS30_boxOk 36 ⟨231, 235, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_40 :
    ltS30_boxOk 36 ⟨235, 239, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_41 :
    ltS30_boxOk 36 ⟨239, 247, 4, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_42 :
    ltS30_boxOk 36 ⟨247, 255, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_43 :
    ltS30_boxOk 36 ⟨255, 263, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_44 :
    ltS30_boxOk 36 ⟨263, 271, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_45 :
    ltS30_boxOk 36 ⟨271, 279, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp36_46 :
    ltS30_boxOk 36 ⟨279, 288, 4, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS30_sp36_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS30_m11 ltS30_m11Col ltS30_hsI
      36 72 1 37 1 ltS30_sp36_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp36_46 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS30_sp38_0 :
    ltS30_boxOk 38 ⟨312, 313, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_1 :
    ltS30_boxOk 38 ⟨313, 314, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_2 :
    ltS30_boxOk 38 ⟨157, 158, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_3 :
    ltS30_boxOk 38 ⟨158, 159, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_4 :
    ltS30_boxOk 38 ⟨159, 160, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_5 :
    ltS30_boxOk 38 ⟨160, 161, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_6 :
    ltS30_boxOk 38 ⟨161, 162, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_7 :
    ltS30_boxOk 38 ⟨162, 163, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_8 :
    ltS30_boxOk 38 ⟨163, 164, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_9 :
    ltS30_boxOk 38 ⟨82, 83, 2, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_10 :
    ltS30_boxOk 38 ⟨83, 84, 2, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_11 :
    ltS30_boxOk 38 ⟨84, 85, 2, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_12 :
    ltS30_boxOk 38 ⟨85, 86, 2, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_13 :
    ltS30_boxOk 38 ⟨86, 87, 2, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_14 :
    ltS30_boxOk 38 ⟨87, 88, 2, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_15 :
    ltS30_boxOk 38 ⟨88, 89, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_16 :
    ltS30_boxOk 38 ⟨89, 90, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_17 :
    ltS30_boxOk 38 ⟨90, 91, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_18 :
    ltS30_boxOk 38 ⟨91, 92, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_19 :
    ltS30_boxOk 38 ⟨92, 93, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_20 :
    ltS30_boxOk 38 ⟨93, 94, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_21 :
    ltS30_boxOk 38 ⟨94, 95, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_22 :
    ltS30_boxOk 38 ⟨95, 96, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_23 :
    ltS30_boxOk 38 ⟨96, 97, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_24 :
    ltS30_boxOk 38 ⟨97, 98, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_25 :
    ltS30_boxOk 38 ⟨98, 99, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_26 :
    ltS30_boxOk 38 ⟨99, 100, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_27 :
    ltS30_boxOk 38 ⟨100, 101, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_28 :
    ltS30_boxOk 38 ⟨101, 102, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_29 :
    ltS30_boxOk 38 ⟨102, 103, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_30 :
    ltS30_boxOk 38 ⟨103, 104, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_31 :
    ltS30_boxOk 38 ⟨52, 53, 1, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_32 :
    ltS30_boxOk 38 ⟨53, 54, 1, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_33 :
    ltS30_boxOk 38 ⟨54, 55, 1, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_34 :
    ltS30_boxOk 38 ⟨55, 56, 1, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_35 :
    ltS30_boxOk 38 ⟨56, 57, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_36 :
    ltS30_boxOk 38 ⟨57, 58, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_37 :
    ltS30_boxOk 38 ⟨58, 59, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_38 :
    ltS30_boxOk 38 ⟨59, 60, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_39 :
    ltS30_boxOk 38 ⟨60, 61, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_40 :
    ltS30_boxOk 38 ⟨61, 62, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_41 :
    ltS30_boxOk 38 ⟨62, 64, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_42 :
    ltS30_boxOk 38 ⟨64, 66, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_43 :
    ltS30_boxOk 38 ⟨66, 68, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_44 :
    ltS30_boxOk 38 ⟨68, 70, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp38_45 :
    ltS30_boxOk 38 ⟨70, 72, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS30_sp38_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS30_m11 ltS30_m11Col ltS30_hsI
      38 72 1 39 1 ltS30_sp38_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp38_45 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
