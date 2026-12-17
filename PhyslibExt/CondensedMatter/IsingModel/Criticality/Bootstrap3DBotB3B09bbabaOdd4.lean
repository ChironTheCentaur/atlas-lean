/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbabaCore

/-!
# Mixed Odd Chunk 4 for `[0.517,0.51735]x[1.31925,1.32]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b3b_09bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_09bbaba_od4_0 :
    b3b_09bbaba_odBoxOk 4
      ⟨80, 81, 16, 43, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_1 :
    b3b_09bbaba_odBoxOk 4
      ⟨81, 82, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_2 :
    b3b_09bbaba_odBoxOk 4
      ⟨41, 42, 8, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_3 :
    b3b_09bbaba_odBoxOk 4
      ⟨42, 43, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_4 :
    b3b_09bbaba_odBoxOk 4
      ⟨43, 44, 8, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_5 :
    b3b_09bbaba_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_6 :
    b3b_09bbaba_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_7 :
    b3b_09bbaba_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_8 :
    b3b_09bbaba_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_9 :
    b3b_09bbaba_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_10 :
    b3b_09bbaba_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_11 :
    b3b_09bbaba_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_12 :
    b3b_09bbaba_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_13 :
    b3b_09bbaba_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_14 :
    b3b_09bbaba_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_15 :
    b3b_09bbaba_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_16 :
    b3b_09bbaba_odBoxOk 4
      ⟨192, 193, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_17 :
    b3b_09bbaba_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_18 :
    b3b_09bbaba_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_19 :
    b3b_09bbaba_odBoxOk 4
      ⟨388, 389, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_20 :
    b3b_09bbaba_odBoxOk 4
      ⟨389, 390, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_21 :
    b3b_09bbaba_odBoxOk 4
      ⟨195, 196, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_22 :
    b3b_09bbaba_odBoxOk 4
      ⟨196, 197, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_23 :
    b3b_09bbaba_odBoxOk 4
      ⟨197, 198, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_24 :
    b3b_09bbaba_odBoxOk 4
      ⟨198, 199, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_25 :
    b3b_09bbaba_odBoxOk 4
      ⟨199, 200, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_26 :
    b3b_09bbaba_odBoxOk 4
      ⟨100, 101, 16, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_27 :
    b3b_09bbaba_odBoxOk 4
      ⟨101, 102, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_28 :
    b3b_09bbaba_odBoxOk 4
      ⟨102, 103, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_29 :
    b3b_09bbaba_odBoxOk 4
      ⟨103, 104, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_30 :
    b3b_09bbaba_odBoxOk 4
      ⟨104, 105, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_31 :
    b3b_09bbaba_odBoxOk 4
      ⟨105, 106, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_32 :
    b3b_09bbaba_odBoxOk 4
      ⟨106, 107, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_33 :
    b3b_09bbaba_odBoxOk 4
      ⟨107, 109, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_34 :
    b3b_09bbaba_odBoxOk 4
      ⟨109, 111, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_35 :
    b3b_09bbaba_odBoxOk 4
      ⟨111, 113, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_36 :
    b3b_09bbaba_odBoxOk 4
      ⟨113, 115, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_37 :
    b3b_09bbaba_odBoxOk 4
      ⟨115, 117, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_38 :
    b3b_09bbaba_odBoxOk 4
      ⟨117, 119, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_39 :
    b3b_09bbaba_odBoxOk 4
      ⟨119, 121, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_40 :
    b3b_09bbaba_odBoxOk 4
      ⟨121, 123, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_41 :
    b3b_09bbaba_odBoxOk 4
      ⟨123, 125, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_42 :
    b3b_09bbaba_odBoxOk 4
      ⟨125, 127, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_43 :
    b3b_09bbaba_odBoxOk 4
      ⟨127, 129, 16, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_44 :
    b3b_09bbaba_odBoxOk 4
      ⟨129, 133, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_45 :
    b3b_09bbaba_odBoxOk 4
      ⟨133, 137, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_46 :
    b3b_09bbaba_odBoxOk 4
      ⟨137, 141, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_47 :
    b3b_09bbaba_odBoxOk 4
      ⟨141, 145, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_48 :
    b3b_09bbaba_odBoxOk 4
      ⟨145, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_49 :
    b3b_09bbaba_odBoxOk 4
      ⟨149, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_50 :
    b3b_09bbaba_odBoxOk 4
      ⟨153, 157, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_51 :
    b3b_09bbaba_odBoxOk 4
      ⟨157, 161, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_52 :
    b3b_09bbaba_odBoxOk 4
      ⟨161, 165, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_53 :
    b3b_09bbaba_odBoxOk 4
      ⟨165, 169, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_54 :
    b3b_09bbaba_odBoxOk 4
      ⟨169, 173, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_55 :
    b3b_09bbaba_odBoxOk 4
      ⟨173, 177, 16, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_56 :
    b3b_09bbaba_odBoxOk 4
      ⟨177, 181, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_57 :
    b3b_09bbaba_odBoxOk 4
      ⟨181, 185, 16, 37, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_58 :
    b3b_09bbaba_odBoxOk 4
      ⟨185, 189, 16, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_59 :
    b3b_09bbaba_odBoxOk 4
      ⟨189, 193, 16, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_60 :
    b3b_09bbaba_odBoxOk 4
      ⟨193, 201, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_61 :
    b3b_09bbaba_odBoxOk 4
      ⟨201, 209, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_62 :
    b3b_09bbaba_odBoxOk 4
      ⟨209, 217, 16, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_63 :
    b3b_09bbaba_odBoxOk 4
      ⟨217, 225, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_64 :
    b3b_09bbaba_odBoxOk 4
      ⟨225, 233, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_65 :
    b3b_09bbaba_odBoxOk 4
      ⟨233, 241, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_66 :
    b3b_09bbaba_odBoxOk 4
      ⟨241, 249, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_67 :
    b3b_09bbaba_odBoxOk 4
      ⟨249, 257, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_68 :
    b3b_09bbaba_odBoxOk 4
      ⟨257, 265, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_69 :
    b3b_09bbaba_odBoxOk 4
      ⟨265, 273, 16, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_70 :
    b3b_09bbaba_odBoxOk 4
      ⟨273, 289, 16, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_71 :
    b3b_09bbaba_odBoxOk 4
      ⟨289, 305, 16, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_72 :
    b3b_09bbaba_odBoxOk 4
      ⟨305, 321, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_73 :
    b3b_09bbaba_odBoxOk 4
      ⟨321, 337, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_74 :
    b3b_09bbaba_odBoxOk 4
      ⟨337, 353, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_75 :
    b3b_09bbaba_odBoxOk 4
      ⟨353, 369, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_76 :
    b3b_09bbaba_odBoxOk 4
      ⟨369, 385, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_77 :
    b3b_09bbaba_odBoxOk 4
      ⟨385, 401, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_78 :
    b3b_09bbaba_odBoxOk 4
      ⟨401, 433, 16, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_79 :
    b3b_09bbaba_odBoxOk 4
      ⟨433, 465, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_80 :
    b3b_09bbaba_odBoxOk 4
      ⟨465, 497, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_81 :
    b3b_09bbaba_odBoxOk 4
      ⟨497, 529, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_82 :
    b3b_09bbaba_odBoxOk 4
      ⟨529, 561, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_83 :
    b3b_09bbaba_odBoxOk 4
      ⟨561, 593, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_84 :
    b3b_09bbaba_odBoxOk 4
      ⟨593, 625, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_85 :
    b3b_09bbaba_odBoxOk 4
      ⟨625, 657, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_86 :
    b3b_09bbaba_odBoxOk 4
      ⟨657, 689, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_87 :
    b3b_09bbaba_odBoxOk 4
      ⟨689, 753, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_88 :
    b3b_09bbaba_odBoxOk 4
      ⟨753, 768, 16, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbaba_pPos b3b_09bbaba_pNeg b3b_09bbaba_pPosCol b3b_09bbaba_pNegCol
      10340 10347 26385 26400 20000 4
      48 1
      193 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbaba_pPos b3b_09bbaba_pNeg b3b_09bbaba_pPosCol b3b_09bbaba_pNegCol
      10340 10347 26385 26400 20000 4
      48 1
      5 1 (b3b_09bbaba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_59 <|
  hr
private theorem b3b_09bbaba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbaba_pPos b3b_09bbaba_pNeg b3b_09bbaba_pPosCol b3b_09bbaba_pNegCol
      10340 10347 26385 26400 20000 4
      48 1
      193 16 b3b_09bbaba_od4_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od4_88 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3b_09bbaba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbaba_pPos b3b_09bbaba_pNeg b3b_09bbaba_pPosCol b3b_09bbaba_pNegCol
      10340 10347 26385 26400 20000 4
      48 1
      5 1 b3b_09bbaba_od4_boxes = true :=
  b3b_09bbaba_od4_ok_s0 <|
  b3b_09bbaba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
