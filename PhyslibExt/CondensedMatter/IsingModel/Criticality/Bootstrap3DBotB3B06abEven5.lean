/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B06abCore

/-!
# Mixed Even Chunk 5 for `[0.517,0.5184]x[1.2975,1.299]` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `b3b_06ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_06ab_ev10_0 :
    b3b_06ab_evBoxOk 10 ⟨176, 177, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_1 :
    b3b_06ab_evBoxOk 10 ⟨177, 178, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_2 :
    b3b_06ab_evBoxOk 10 ⟨178, 179, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_3 :
    b3b_06ab_evBoxOk 10 ⟨179, 181, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_4 :
    b3b_06ab_evBoxOk 10 ⟨181, 183, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_5 :
    b3b_06ab_evBoxOk 10 ⟨183, 185, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_6 :
    b3b_06ab_evBoxOk 10 ⟨185, 187, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_7 :
    b3b_06ab_evBoxOk 10 ⟨187, 189, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_8 :
    b3b_06ab_evBoxOk 10 ⟨189, 191, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_9 :
    b3b_06ab_evBoxOk 10 ⟨191, 193, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_10 :
    b3b_06ab_evBoxOk 10 ⟨193, 195, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_11 :
    b3b_06ab_evBoxOk 10 ⟨195, 197, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_12 :
    b3b_06ab_evBoxOk 10 ⟨197, 199, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_13 :
    b3b_06ab_evBoxOk 10 ⟨199, 201, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_14 :
    b3b_06ab_evBoxOk 10 ⟨201, 203, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_15 :
    b3b_06ab_evBoxOk 10 ⟨203, 205, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_16 :
    b3b_06ab_evBoxOk 10 ⟨205, 207, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_17 :
    b3b_06ab_evBoxOk 10 ⟨207, 209, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_18 :
    b3b_06ab_evBoxOk 10 ⟨209, 211, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_19 :
    b3b_06ab_evBoxOk 10 ⟨211, 213, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_20 :
    b3b_06ab_evBoxOk 10 ⟨213, 215, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_21 :
    b3b_06ab_evBoxOk 10 ⟨215, 217, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_22 :
    b3b_06ab_evBoxOk 10 ⟨217, 219, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_23 :
    b3b_06ab_evBoxOk 10 ⟨219, 221, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_24 :
    b3b_06ab_evBoxOk 10 ⟨221, 225, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_25 :
    b3b_06ab_evBoxOk 10 ⟨225, 229, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_26 :
    b3b_06ab_evBoxOk 10 ⟨229, 233, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_27 :
    b3b_06ab_evBoxOk 10 ⟨233, 237, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_28 :
    b3b_06ab_evBoxOk 10 ⟨237, 241, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_29 :
    b3b_06ab_evBoxOk 10 ⟨241, 245, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_30 :
    b3b_06ab_evBoxOk 10 ⟨245, 249, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_31 :
    b3b_06ab_evBoxOk 10 ⟨249, 253, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_32 :
    b3b_06ab_evBoxOk 10 ⟨253, 257, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_33 :
    b3b_06ab_evBoxOk 10 ⟨257, 261, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_34 :
    b3b_06ab_evBoxOk 10 ⟨261, 265, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_35 :
    b3b_06ab_evBoxOk 10 ⟨265, 269, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_36 :
    b3b_06ab_evBoxOk 10 ⟨269, 273, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_37 :
    b3b_06ab_evBoxOk 10 ⟨273, 277, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_38 :
    b3b_06ab_evBoxOk 10 ⟨277, 281, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_39 :
    b3b_06ab_evBoxOk 10 ⟨281, 285, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_40 :
    b3b_06ab_evBoxOk 10 ⟨285, 289, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_41 :
    b3b_06ab_evBoxOk 10 ⟨289, 293, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_42 :
    b3b_06ab_evBoxOk 10 ⟨293, 297, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_43 :
    b3b_06ab_evBoxOk 10 ⟨297, 301, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_44 :
    b3b_06ab_evBoxOk 10 ⟨301, 305, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_45 :
    b3b_06ab_evBoxOk 10 ⟨305, 309, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_46 :
    b3b_06ab_evBoxOk 10 ⟨309, 313, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_47 :
    b3b_06ab_evBoxOk 10 ⟨313, 317, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_48 :
    b3b_06ab_evBoxOk 10 ⟨317, 321, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_49 :
    b3b_06ab_evBoxOk 10 ⟨321, 325, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_50 :
    b3b_06ab_evBoxOk 10 ⟨325, 329, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_51 :
    b3b_06ab_evBoxOk 10 ⟨329, 333, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_52 :
    b3b_06ab_evBoxOk 10 ⟨333, 337, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_53 :
    b3b_06ab_evBoxOk 10 ⟨337, 345, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_54 :
    b3b_06ab_evBoxOk 10 ⟨345, 353, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_55 :
    b3b_06ab_evBoxOk 10 ⟨353, 361, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_56 :
    b3b_06ab_evBoxOk 10 ⟨361, 369, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_57 :
    b3b_06ab_evBoxOk 10 ⟨369, 377, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_58 :
    b3b_06ab_evBoxOk 10 ⟨377, 385, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_59 :
    b3b_06ab_evBoxOk 10 ⟨385, 393, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_60 :
    b3b_06ab_evBoxOk 10 ⟨393, 401, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_61 :
    b3b_06ab_evBoxOk 10 ⟨401, 409, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_62 :
    b3b_06ab_evBoxOk 10 ⟨409, 417, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_63 :
    b3b_06ab_evBoxOk 10 ⟨417, 425, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_64 :
    b3b_06ab_evBoxOk 10 ⟨425, 433, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_65 :
    b3b_06ab_evBoxOk 10 ⟨433, 441, 16, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_66 :
    b3b_06ab_evBoxOk 10 ⟨441, 449, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_67 :
    b3b_06ab_evBoxOk 10 ⟨449, 457, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_68 :
    b3b_06ab_evBoxOk 10 ⟨457, 465, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_69 :
    b3b_06ab_evBoxOk 10 ⟨465, 473, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_70 :
    b3b_06ab_evBoxOk 10 ⟨473, 481, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_71 :
    b3b_06ab_evBoxOk 10 ⟨481, 497, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_72 :
    b3b_06ab_evBoxOk 10 ⟨497, 513, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_73 :
    b3b_06ab_evBoxOk 10 ⟨513, 529, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_74 :
    b3b_06ab_evBoxOk 10 ⟨529, 545, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_75 :
    b3b_06ab_evBoxOk 10 ⟨545, 561, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_76 :
    b3b_06ab_evBoxOk 10 ⟨561, 577, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_77 :
    b3b_06ab_evBoxOk 10 ⟨577, 593, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_78 :
    b3b_06ab_evBoxOk 10 ⟨593, 609, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_79 :
    b3b_06ab_evBoxOk 10 ⟨609, 625, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_80 :
    b3b_06ab_evBoxOk 10 ⟨625, 641, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_81 :
    b3b_06ab_evBoxOk 10 ⟨641, 657, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_82 :
    b3b_06ab_evBoxOk 10 ⟨657, 673, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_83 :
    b3b_06ab_evBoxOk 10 ⟨673, 689, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_84 :
    b3b_06ab_evBoxOk 10 ⟨689, 705, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_85 :
    b3b_06ab_evBoxOk 10 ⟨705, 721, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_86 :
    b3b_06ab_evBoxOk 10 ⟨721, 737, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_87 :
    b3b_06ab_evBoxOk 10 ⟨1474, 1505, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_88 :
    b3b_06ab_evBoxOk 10 ⟨1505, 1536, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b3b_06ab_ev10_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_06ab_m11 b3b_06ab_m12 b3b_06ab_m22
      b3b_06ab_m11Col b3b_06ab_m12Col b3b_06ab_m22Col
      b3b_06ab_hsI b3b_06ab_hσI b3b_06ab_heI
      10 48 1
      393 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_06ab_m11 b3b_06ab_m12 b3b_06ab_m22
      b3b_06ab_m11Col b3b_06ab_m12Col b3b_06ab_m22Col
      b3b_06ab_hsI b3b_06ab_hσI b3b_06ab_heI
      10 48 1
      11 1 (b3b_06ab_ev10_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_59 <|
  hr
private theorem b3b_06ab_ev10_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_06ab_m11 b3b_06ab_m12 b3b_06ab_m22
      b3b_06ab_m11Col b3b_06ab_m12Col b3b_06ab_m22Col
      b3b_06ab_hsI b3b_06ab_hσI b3b_06ab_heI
      10 48 1
      393 16 b3b_06ab_ev10_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_06ab_ev10_88 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b3b_06ab_ev10_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_06ab_m11 b3b_06ab_m12 b3b_06ab_m22
      b3b_06ab_m11Col b3b_06ab_m12Col b3b_06ab_m22Col
      b3b_06ab_hsI b3b_06ab_hσI b3b_06ab_heI
      10 48 1
      11 1 b3b_06ab_ev10_boxes = true :=
  b3b_06ab_ev10_ok_s0 <|
  b3b_06ab_ev10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
