/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4B04aabCore

/-!
# Mixed Even Chunk 8 for `[0.5177,0.517787]x[1.3995,1.3996]` (`P46-C2b-7`)

Even spins `ℓ ∈ [16..20]` for `b6r4b_04aab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4b_04aab_ev16_0 :
    b6r4b_04aab_evBoxOk 16 ⟨136, 137, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_1 :
    b6r4b_04aab_evBoxOk 16 ⟨137, 139, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_2 :
    b6r4b_04aab_evBoxOk 16 ⟨139, 141, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_3 :
    b6r4b_04aab_evBoxOk 16 ⟨141, 143, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_4 :
    b6r4b_04aab_evBoxOk 16 ⟨143, 145, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_5 :
    b6r4b_04aab_evBoxOk 16 ⟨145, 147, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_6 :
    b6r4b_04aab_evBoxOk 16 ⟨147, 149, 8, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_7 :
    b6r4b_04aab_evBoxOk 16 ⟨149, 151, 8, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_8 :
    b6r4b_04aab_evBoxOk 16 ⟨151, 153, 8, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_9 :
    b6r4b_04aab_evBoxOk 16 ⟨153, 155, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_10 :
    b6r4b_04aab_evBoxOk 16 ⟨155, 157, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_11 :
    b6r4b_04aab_evBoxOk 16 ⟨157, 159, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_12 :
    b6r4b_04aab_evBoxOk 16 ⟨159, 161, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_13 :
    b6r4b_04aab_evBoxOk 16 ⟨161, 163, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_14 :
    b6r4b_04aab_evBoxOk 16 ⟨163, 165, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_15 :
    b6r4b_04aab_evBoxOk 16 ⟨165, 167, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_16 :
    b6r4b_04aab_evBoxOk 16 ⟨167, 169, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_17 :
    b6r4b_04aab_evBoxOk 16 ⟨169, 171, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_18 :
    b6r4b_04aab_evBoxOk 16 ⟨171, 173, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_19 :
    b6r4b_04aab_evBoxOk 16 ⟨173, 175, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_20 :
    b6r4b_04aab_evBoxOk 16 ⟨175, 179, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_21 :
    b6r4b_04aab_evBoxOk 16 ⟨179, 183, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_22 :
    b6r4b_04aab_evBoxOk 16 ⟨183, 187, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_23 :
    b6r4b_04aab_evBoxOk 16 ⟨187, 191, 8, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_24 :
    b6r4b_04aab_evBoxOk 16 ⟨191, 195, 8, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_25 :
    b6r4b_04aab_evBoxOk 16 ⟨195, 199, 8, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_26 :
    b6r4b_04aab_evBoxOk 16 ⟨199, 203, 8, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_27 :
    b6r4b_04aab_evBoxOk 16 ⟨203, 207, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_28 :
    b6r4b_04aab_evBoxOk 16 ⟨207, 211, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_29 :
    b6r4b_04aab_evBoxOk 16 ⟨211, 215, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_30 :
    b6r4b_04aab_evBoxOk 16 ⟨215, 219, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_31 :
    b6r4b_04aab_evBoxOk 16 ⟨219, 223, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_32 :
    b6r4b_04aab_evBoxOk 16 ⟨223, 227, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_33 :
    b6r4b_04aab_evBoxOk 16 ⟨227, 231, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_34 :
    b6r4b_04aab_evBoxOk 16 ⟨231, 235, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_35 :
    b6r4b_04aab_evBoxOk 16 ⟨235, 239, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_36 :
    b6r4b_04aab_evBoxOk 16 ⟨239, 243, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_37 :
    b6r4b_04aab_evBoxOk 16 ⟨243, 247, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_38 :
    b6r4b_04aab_evBoxOk 16 ⟨247, 251, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_39 :
    b6r4b_04aab_evBoxOk 16 ⟨251, 255, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_40 :
    b6r4b_04aab_evBoxOk 16 ⟨255, 259, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_41 :
    b6r4b_04aab_evBoxOk 16 ⟨259, 263, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_42 :
    b6r4b_04aab_evBoxOk 16 ⟨263, 267, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_43 :
    b6r4b_04aab_evBoxOk 16 ⟨267, 271, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_44 :
    b6r4b_04aab_evBoxOk 16 ⟨271, 275, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_45 :
    b6r4b_04aab_evBoxOk 16 ⟨275, 279, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_46 :
    b6r4b_04aab_evBoxOk 16 ⟨279, 283, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_47 :
    b6r4b_04aab_evBoxOk 16 ⟨283, 287, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_48 :
    b6r4b_04aab_evBoxOk 16 ⟨287, 291, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_49 :
    b6r4b_04aab_evBoxOk 16 ⟨291, 295, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_50 :
    b6r4b_04aab_evBoxOk 16 ⟨295, 299, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_51 :
    b6r4b_04aab_evBoxOk 16 ⟨299, 307, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_52 :
    b6r4b_04aab_evBoxOk 16 ⟨307, 315, 8, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_53 :
    b6r4b_04aab_evBoxOk 16 ⟨315, 323, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_54 :
    b6r4b_04aab_evBoxOk 16 ⟨323, 331, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_55 :
    b6r4b_04aab_evBoxOk 16 ⟨331, 339, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_56 :
    b6r4b_04aab_evBoxOk 16 ⟨339, 347, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_57 :
    b6r4b_04aab_evBoxOk 16 ⟨347, 355, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_58 :
    b6r4b_04aab_evBoxOk 16 ⟨355, 363, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_59 :
    b6r4b_04aab_evBoxOk 16 ⟨363, 371, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_60 :
    b6r4b_04aab_evBoxOk 16 ⟨742, 755, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev16_61 :
    b6r4b_04aab_evBoxOk 16 ⟨755, 768, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem b6r4b_04aab_ev16_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_04aab_m11 b6r4b_04aab_m12 b6r4b_04aab_m22
      b6r4b_04aab_m11Col b6r4b_04aab_m12Col b6r4b_04aab_m22Col
      b6r4b_04aab_hsI b6r4b_04aab_hσI b6r4b_04aab_heI
      16 48 1 17 1 b6r4b_04aab_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_59 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev16_61 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6r4b_04aab_ev18_0 :
    b6r4b_04aab_evBoxOk 18 ⟨76, 77, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_1 :
    b6r4b_04aab_evBoxOk 18 ⟨77, 78, 4, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_2 :
    b6r4b_04aab_evBoxOk 18 ⟨78, 79, 4, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_3 :
    b6r4b_04aab_evBoxOk 18 ⟨79, 80, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_4 :
    b6r4b_04aab_evBoxOk 18 ⟨80, 81, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_5 :
    b6r4b_04aab_evBoxOk 18 ⟨81, 82, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_6 :
    b6r4b_04aab_evBoxOk 18 ⟨82, 83, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_7 :
    b6r4b_04aab_evBoxOk 18 ⟨83, 84, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_8 :
    b6r4b_04aab_evBoxOk 18 ⟨84, 85, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_9 :
    b6r4b_04aab_evBoxOk 18 ⟨85, 86, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_10 :
    b6r4b_04aab_evBoxOk 18 ⟨86, 87, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_11 :
    b6r4b_04aab_evBoxOk 18 ⟨87, 88, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_12 :
    b6r4b_04aab_evBoxOk 18 ⟨44, 45, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_13 :
    b6r4b_04aab_evBoxOk 18 ⟨45, 46, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_14 :
    b6r4b_04aab_evBoxOk 18 ⟨46, 47, 2, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_15 :
    b6r4b_04aab_evBoxOk 18 ⟨47, 48, 2, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_16 :
    b6r4b_04aab_evBoxOk 18 ⟨48, 49, 2, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_17 :
    b6r4b_04aab_evBoxOk 18 ⟨49, 50, 2, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_18 :
    b6r4b_04aab_evBoxOk 18 ⟨50, 51, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_19 :
    b6r4b_04aab_evBoxOk 18 ⟨51, 52, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_20 :
    b6r4b_04aab_evBoxOk 18 ⟨52, 53, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_21 :
    b6r4b_04aab_evBoxOk 18 ⟨53, 54, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_22 :
    b6r4b_04aab_evBoxOk 18 ⟨54, 55, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_23 :
    b6r4b_04aab_evBoxOk 18 ⟨55, 56, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_24 :
    b6r4b_04aab_evBoxOk 18 ⟨56, 57, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_25 :
    b6r4b_04aab_evBoxOk 18 ⟨57, 58, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_26 :
    b6r4b_04aab_evBoxOk 18 ⟨58, 59, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_27 :
    b6r4b_04aab_evBoxOk 18 ⟨59, 60, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_28 :
    b6r4b_04aab_evBoxOk 18 ⟨60, 61, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_29 :
    b6r4b_04aab_evBoxOk 18 ⟨61, 62, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_30 :
    b6r4b_04aab_evBoxOk 18 ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_31 :
    b6r4b_04aab_evBoxOk 18 ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_32 :
    b6r4b_04aab_evBoxOk 18 ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_33 :
    b6r4b_04aab_evBoxOk 18 ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_34 :
    b6r4b_04aab_evBoxOk 18 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_35 :
    b6r4b_04aab_evBoxOk 18 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_36 :
    b6r4b_04aab_evBoxOk 18 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_37 :
    b6r4b_04aab_evBoxOk 18 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_38 :
    b6r4b_04aab_evBoxOk 18 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_39 :
    b6r4b_04aab_evBoxOk 18 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_40 :
    b6r4b_04aab_evBoxOk 18 ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_41 :
    b6r4b_04aab_evBoxOk 18 ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_42 :
    b6r4b_04aab_evBoxOk 18 ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_43 :
    b6r4b_04aab_evBoxOk 18 ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_44 :
    b6r4b_04aab_evBoxOk 18 ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_45 :
    b6r4b_04aab_evBoxOk 18 ⟨77, 78, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_46 :
    b6r4b_04aab_evBoxOk 18 ⟨39, 40, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_47 :
    b6r4b_04aab_evBoxOk 18 ⟨40, 41, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_48 :
    b6r4b_04aab_evBoxOk 18 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_49 :
    b6r4b_04aab_evBoxOk 18 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_50 :
    b6r4b_04aab_evBoxOk 18 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_51 :
    b6r4b_04aab_evBoxOk 18 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_52 :
    b6r4b_04aab_evBoxOk 18 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_53 :
    b6r4b_04aab_evBoxOk 18 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev18_54 :
    b6r4b_04aab_evBoxOk 18 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem b6r4b_04aab_ev18_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_04aab_m11 b6r4b_04aab_m12 b6r4b_04aab_m22
      b6r4b_04aab_m11Col b6r4b_04aab_m12Col b6r4b_04aab_m22Col
      b6r4b_04aab_hsI b6r4b_04aab_hσI b6r4b_04aab_heI
      18 48 1 19 1 b6r4b_04aab_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev18_54 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6r4b_04aab_ev20_0 :
    b6r4b_04aab_evBoxOk 20 ⟨84, 85, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_1 :
    b6r4b_04aab_evBoxOk 20 ⟨85, 86, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_2 :
    b6r4b_04aab_evBoxOk 20 ⟨86, 87, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_3 :
    b6r4b_04aab_evBoxOk 20 ⟨87, 88, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_4 :
    b6r4b_04aab_evBoxOk 20 ⟨88, 89, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_5 :
    b6r4b_04aab_evBoxOk 20 ⟨89, 90, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_6 :
    b6r4b_04aab_evBoxOk 20 ⟨45, 46, 2, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_7 :
    b6r4b_04aab_evBoxOk 20 ⟨46, 47, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_8 :
    b6r4b_04aab_evBoxOk 20 ⟨47, 48, 2, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_9 :
    b6r4b_04aab_evBoxOk 20 ⟨48, 49, 2, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_10 :
    b6r4b_04aab_evBoxOk 20 ⟨49, 50, 2, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_11 :
    b6r4b_04aab_evBoxOk 20 ⟨50, 51, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_12 :
    b6r4b_04aab_evBoxOk 20 ⟨51, 52, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_13 :
    b6r4b_04aab_evBoxOk 20 ⟨52, 53, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_14 :
    b6r4b_04aab_evBoxOk 20 ⟨53, 54, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_15 :
    b6r4b_04aab_evBoxOk 20 ⟨54, 55, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_16 :
    b6r4b_04aab_evBoxOk 20 ⟨55, 56, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_17 :
    b6r4b_04aab_evBoxOk 20 ⟨56, 57, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_18 :
    b6r4b_04aab_evBoxOk 20 ⟨57, 58, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_19 :
    b6r4b_04aab_evBoxOk 20 ⟨58, 59, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_20 :
    b6r4b_04aab_evBoxOk 20 ⟨59, 60, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_21 :
    b6r4b_04aab_evBoxOk 20 ⟨60, 61, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_22 :
    b6r4b_04aab_evBoxOk 20 ⟨61, 62, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_23 :
    b6r4b_04aab_evBoxOk 20 ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_24 :
    b6r4b_04aab_evBoxOk 20 ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_25 :
    b6r4b_04aab_evBoxOk 20 ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_26 :
    b6r4b_04aab_evBoxOk 20 ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_27 :
    b6r4b_04aab_evBoxOk 20 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_28 :
    b6r4b_04aab_evBoxOk 20 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_29 :
    b6r4b_04aab_evBoxOk 20 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_30 :
    b6r4b_04aab_evBoxOk 20 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_31 :
    b6r4b_04aab_evBoxOk 20 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_32 :
    b6r4b_04aab_evBoxOk 20 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_33 :
    b6r4b_04aab_evBoxOk 20 ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_34 :
    b6r4b_04aab_evBoxOk 20 ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_35 :
    b6r4b_04aab_evBoxOk 20 ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_36 :
    b6r4b_04aab_evBoxOk 20 ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_37 :
    b6r4b_04aab_evBoxOk 20 ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_38 :
    b6r4b_04aab_evBoxOk 20 ⟨77, 78, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_39 :
    b6r4b_04aab_evBoxOk 20 ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_40 :
    b6r4b_04aab_evBoxOk 20 ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_41 :
    b6r4b_04aab_evBoxOk 20 ⟨40, 41, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_42 :
    b6r4b_04aab_evBoxOk 20 ⟨41, 42, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_43 :
    b6r4b_04aab_evBoxOk 20 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_44 :
    b6r4b_04aab_evBoxOk 20 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_45 :
    b6r4b_04aab_evBoxOk 20 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_46 :
    b6r4b_04aab_evBoxOk 20 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_47 :
    b6r4b_04aab_evBoxOk 20 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_ev20_48 :
    b6r4b_04aab_evBoxOk 20 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem b6r4b_04aab_ev20_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_04aab_m11 b6r4b_04aab_m12 b6r4b_04aab_m22
      b6r4b_04aab_m11Col b6r4b_04aab_m12Col b6r4b_04aab_m22Col
      b6r4b_04aab_hsI b6r4b_04aab_hσI b6r4b_04aab_heI
      20 48 1 21 1 b6r4b_04aab_ev20_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_ev20_48 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
