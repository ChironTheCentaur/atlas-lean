/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbabaCore

/-!
# Mixed Odd Chunk 8 for `[0.517,0.51735]x[1.31925,1.32]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `b3b_09bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_09bbaba_od8_0 :
    b3b_09bbaba_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_1 :
    b3b_09bbaba_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_2 :
    b3b_09bbaba_odBoxOk 8
      ⟨74, 75, 8, 39, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_3 :
    b3b_09bbaba_odBoxOk 8
      ⟨150, 151, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_4 :
    b3b_09bbaba_odBoxOk 8
      ⟨151, 152, 16, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_5 :
    b3b_09bbaba_odBoxOk 8
      ⟨152, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_6 :
    b3b_09bbaba_odBoxOk 8
      ⟨153, 154, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_7 :
    b3b_09bbaba_odBoxOk 8
      ⟨154, 155, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_8 :
    b3b_09bbaba_odBoxOk 8
      ⟨310, 311, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_9 :
    b3b_09bbaba_odBoxOk 8
      ⟨311, 312, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_10 :
    b3b_09bbaba_odBoxOk 8
      ⟨312, 313, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_11 :
    b3b_09bbaba_odBoxOk 8
      ⟨313, 314, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_12 :
    b3b_09bbaba_odBoxOk 8
      ⟨314, 315, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_13 :
    b3b_09bbaba_odBoxOk 8
      ⟨315, 316, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_14 :
    b3b_09bbaba_odBoxOk 8
      ⟨316, 317, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_15 :
    b3b_09bbaba_odBoxOk 8
      ⟨317, 318, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_16 :
    b3b_09bbaba_odBoxOk 8
      ⟨318, 319, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_17 :
    b3b_09bbaba_odBoxOk 8
      ⟨319, 320, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_18 :
    b3b_09bbaba_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_19 :
    b3b_09bbaba_odBoxOk 8
      ⟨321, 322, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_20 :
    b3b_09bbaba_odBoxOk 8
      ⟨322, 323, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_21 :
    b3b_09bbaba_odBoxOk 8
      ⟨323, 324, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_22 :
    b3b_09bbaba_odBoxOk 8
      ⟨162, 163, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_23 :
    b3b_09bbaba_odBoxOk 8
      ⟨163, 164, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_24 :
    b3b_09bbaba_odBoxOk 8
      ⟨164, 165, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_25 :
    b3b_09bbaba_odBoxOk 8
      ⟨165, 166, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_26 :
    b3b_09bbaba_odBoxOk 8
      ⟨166, 167, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_27 :
    b3b_09bbaba_odBoxOk 8
      ⟨167, 168, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_28 :
    b3b_09bbaba_odBoxOk 8
      ⟨168, 169, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_29 :
    b3b_09bbaba_odBoxOk 8
      ⟨169, 170, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_30 :
    b3b_09bbaba_odBoxOk 8
      ⟨170, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_31 :
    b3b_09bbaba_odBoxOk 8
      ⟨171, 173, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_32 :
    b3b_09bbaba_odBoxOk 8
      ⟨173, 175, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_33 :
    b3b_09bbaba_odBoxOk 8
      ⟨175, 177, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_34 :
    b3b_09bbaba_odBoxOk 8
      ⟨177, 179, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_35 :
    b3b_09bbaba_odBoxOk 8
      ⟨179, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_36 :
    b3b_09bbaba_odBoxOk 8
      ⟨181, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_37 :
    b3b_09bbaba_odBoxOk 8
      ⟨183, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_38 :
    b3b_09bbaba_odBoxOk 8
      ⟨185, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_39 :
    b3b_09bbaba_odBoxOk 8
      ⟨187, 189, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_40 :
    b3b_09bbaba_odBoxOk 8
      ⟨189, 191, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_41 :
    b3b_09bbaba_odBoxOk 8
      ⟨191, 193, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_42 :
    b3b_09bbaba_odBoxOk 8
      ⟨193, 195, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_43 :
    b3b_09bbaba_odBoxOk 8
      ⟨195, 199, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_44 :
    b3b_09bbaba_odBoxOk 8
      ⟨199, 203, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_45 :
    b3b_09bbaba_odBoxOk 8
      ⟨203, 207, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_46 :
    b3b_09bbaba_odBoxOk 8
      ⟨207, 211, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_47 :
    b3b_09bbaba_odBoxOk 8
      ⟨211, 215, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_48 :
    b3b_09bbaba_odBoxOk 8
      ⟨215, 219, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_49 :
    b3b_09bbaba_odBoxOk 8
      ⟨219, 223, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_50 :
    b3b_09bbaba_odBoxOk 8
      ⟨223, 227, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_51 :
    b3b_09bbaba_odBoxOk 8
      ⟨227, 231, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_52 :
    b3b_09bbaba_odBoxOk 8
      ⟨231, 235, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_53 :
    b3b_09bbaba_odBoxOk 8
      ⟨235, 243, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_54 :
    b3b_09bbaba_odBoxOk 8
      ⟨243, 251, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_55 :
    b3b_09bbaba_odBoxOk 8
      ⟨251, 259, 16, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_56 :
    b3b_09bbaba_odBoxOk 8
      ⟨259, 267, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_57 :
    b3b_09bbaba_odBoxOk 8
      ⟨267, 275, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_58 :
    b3b_09bbaba_odBoxOk 8
      ⟨275, 283, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_59 :
    b3b_09bbaba_odBoxOk 8
      ⟨283, 291, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_60 :
    b3b_09bbaba_odBoxOk 8
      ⟨291, 299, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_61 :
    b3b_09bbaba_odBoxOk 8
      ⟨299, 315, 16, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_62 :
    b3b_09bbaba_odBoxOk 8
      ⟨315, 331, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_63 :
    b3b_09bbaba_odBoxOk 8
      ⟨331, 347, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_64 :
    b3b_09bbaba_odBoxOk 8
      ⟨347, 363, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_65 :
    b3b_09bbaba_odBoxOk 8
      ⟨363, 379, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_66 :
    b3b_09bbaba_odBoxOk 8
      ⟨379, 395, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_67 :
    b3b_09bbaba_odBoxOk 8
      ⟨395, 411, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_68 :
    b3b_09bbaba_odBoxOk 8
      ⟨411, 427, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_69 :
    b3b_09bbaba_odBoxOk 8
      ⟨427, 459, 16, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_70 :
    b3b_09bbaba_odBoxOk 8
      ⟨459, 491, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_71 :
    b3b_09bbaba_odBoxOk 8
      ⟨491, 523, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_72 :
    b3b_09bbaba_odBoxOk 8
      ⟨523, 555, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_73 :
    b3b_09bbaba_odBoxOk 8
      ⟨555, 587, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_74 :
    b3b_09bbaba_odBoxOk 8
      ⟨587, 619, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_75 :
    b3b_09bbaba_odBoxOk 8
      ⟨619, 651, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_76 :
    b3b_09bbaba_odBoxOk 8
      ⟨651, 683, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_77 :
    b3b_09bbaba_odBoxOk 8
      ⟨683, 747, 16, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od8_78 :
    b3b_09bbaba_odBoxOk 8
      ⟨747, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b3b_09bbaba_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbaba_pPos b3b_09bbaba_pNeg b3b_09bbaba_pPosCol b3b_09bbaba_pNegCol
      10340 10347 26385 26400 20000 8
      48 1 9 1 b3b_09bbaba_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od8_78 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
