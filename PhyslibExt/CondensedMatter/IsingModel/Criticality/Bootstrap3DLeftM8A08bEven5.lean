/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A08bCore

/-!
# Mixed Even Chunk 5 for `[0.515,0.516]x[1.2425,1.245]` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `m8a_08b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_08b_ev10_0 :
    m8a_08b_evBoxOk 10 ⟨176, 177, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_1 :
    m8a_08b_evBoxOk 10 ⟨177, 179, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_2 :
    m8a_08b_evBoxOk 10 ⟨179, 181, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_3 :
    m8a_08b_evBoxOk 10 ⟨181, 183, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_4 :
    m8a_08b_evBoxOk 10 ⟨183, 185, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_5 :
    m8a_08b_evBoxOk 10 ⟨185, 187, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_6 :
    m8a_08b_evBoxOk 10 ⟨187, 189, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_7 :
    m8a_08b_evBoxOk 10 ⟨189, 191, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_8 :
    m8a_08b_evBoxOk 10 ⟨191, 193, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_9 :
    m8a_08b_evBoxOk 10 ⟨193, 195, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_10 :
    m8a_08b_evBoxOk 10 ⟨195, 197, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_11 :
    m8a_08b_evBoxOk 10 ⟨197, 199, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_12 :
    m8a_08b_evBoxOk 10 ⟨199, 201, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_13 :
    m8a_08b_evBoxOk 10 ⟨201, 203, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_14 :
    m8a_08b_evBoxOk 10 ⟨203, 205, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_15 :
    m8a_08b_evBoxOk 10 ⟨205, 207, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_16 :
    m8a_08b_evBoxOk 10 ⟨207, 209, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_17 :
    m8a_08b_evBoxOk 10 ⟨209, 211, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_18 :
    m8a_08b_evBoxOk 10 ⟨211, 213, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_19 :
    m8a_08b_evBoxOk 10 ⟨213, 215, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_20 :
    m8a_08b_evBoxOk 10 ⟨215, 219, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_21 :
    m8a_08b_evBoxOk 10 ⟨219, 223, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_22 :
    m8a_08b_evBoxOk 10 ⟨223, 227, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_23 :
    m8a_08b_evBoxOk 10 ⟨227, 231, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_24 :
    m8a_08b_evBoxOk 10 ⟨231, 235, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_25 :
    m8a_08b_evBoxOk 10 ⟨235, 239, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_26 :
    m8a_08b_evBoxOk 10 ⟨239, 243, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_27 :
    m8a_08b_evBoxOk 10 ⟨243, 247, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_28 :
    m8a_08b_evBoxOk 10 ⟨247, 251, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_29 :
    m8a_08b_evBoxOk 10 ⟨251, 255, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_30 :
    m8a_08b_evBoxOk 10 ⟨255, 259, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_31 :
    m8a_08b_evBoxOk 10 ⟨259, 263, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_32 :
    m8a_08b_evBoxOk 10 ⟨263, 267, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_33 :
    m8a_08b_evBoxOk 10 ⟨267, 271, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_34 :
    m8a_08b_evBoxOk 10 ⟨271, 275, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_35 :
    m8a_08b_evBoxOk 10 ⟨275, 279, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_36 :
    m8a_08b_evBoxOk 10 ⟨279, 283, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_37 :
    m8a_08b_evBoxOk 10 ⟨283, 287, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_38 :
    m8a_08b_evBoxOk 10 ⟨287, 291, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_39 :
    m8a_08b_evBoxOk 10 ⟨291, 295, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_40 :
    m8a_08b_evBoxOk 10 ⟨295, 299, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_41 :
    m8a_08b_evBoxOk 10 ⟨299, 303, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_42 :
    m8a_08b_evBoxOk 10 ⟨303, 307, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_43 :
    m8a_08b_evBoxOk 10 ⟨307, 311, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_44 :
    m8a_08b_evBoxOk 10 ⟨311, 315, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_45 :
    m8a_08b_evBoxOk 10 ⟨315, 319, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_46 :
    m8a_08b_evBoxOk 10 ⟨319, 327, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_47 :
    m8a_08b_evBoxOk 10 ⟨327, 335, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_48 :
    m8a_08b_evBoxOk 10 ⟨335, 343, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_49 :
    m8a_08b_evBoxOk 10 ⟨343, 351, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_50 :
    m8a_08b_evBoxOk 10 ⟨351, 359, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_51 :
    m8a_08b_evBoxOk 10 ⟨359, 367, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_52 :
    m8a_08b_evBoxOk 10 ⟨367, 375, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_53 :
    m8a_08b_evBoxOk 10 ⟨375, 383, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_54 :
    m8a_08b_evBoxOk 10 ⟨383, 391, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_55 :
    m8a_08b_evBoxOk 10 ⟨391, 399, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_56 :
    m8a_08b_evBoxOk 10 ⟨399, 407, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_57 :
    m8a_08b_evBoxOk 10 ⟨407, 415, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_58 :
    m8a_08b_evBoxOk 10 ⟨415, 423, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_59 :
    m8a_08b_evBoxOk 10 ⟨423, 431, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_60 :
    m8a_08b_evBoxOk 10 ⟨431, 439, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_61 :
    m8a_08b_evBoxOk 10 ⟨439, 447, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_62 :
    m8a_08b_evBoxOk 10 ⟨447, 455, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_63 :
    m8a_08b_evBoxOk 10 ⟨455, 463, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_64 :
    m8a_08b_evBoxOk 10 ⟨463, 471, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_65 :
    m8a_08b_evBoxOk 10 ⟨471, 487, 16, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_66 :
    m8a_08b_evBoxOk 10 ⟨487, 503, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_67 :
    m8a_08b_evBoxOk 10 ⟨503, 519, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_68 :
    m8a_08b_evBoxOk 10 ⟨519, 535, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_69 :
    m8a_08b_evBoxOk 10 ⟨535, 551, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_70 :
    m8a_08b_evBoxOk 10 ⟨551, 567, 16, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_71 :
    m8a_08b_evBoxOk 10 ⟨567, 583, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_72 :
    m8a_08b_evBoxOk 10 ⟨583, 599, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_73 :
    m8a_08b_evBoxOk 10 ⟨599, 615, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_74 :
    m8a_08b_evBoxOk 10 ⟨615, 631, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_75 :
    m8a_08b_evBoxOk 10 ⟨631, 647, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_76 :
    m8a_08b_evBoxOk 10 ⟨647, 663, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_77 :
    m8a_08b_evBoxOk 10 ⟨663, 679, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_78 :
    m8a_08b_evBoxOk 10 ⟨679, 695, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_79 :
    m8a_08b_evBoxOk 10 ⟨695, 711, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_80 :
    m8a_08b_evBoxOk 10 ⟨711, 727, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_81 :
    m8a_08b_evBoxOk 10 ⟨727, 743, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_82 :
    m8a_08b_evBoxOk 10 ⟨743, 768, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m8a_08b_ev10_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_08b_m11 m8a_08b_m12 m8a_08b_m22
      m8a_08b_m11Col m8a_08b_m12Col m8a_08b_m22Col
      m8a_08b_hsI m8a_08b_hσI m8a_08b_heI
      10 48 1
      431 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_08b_m11 m8a_08b_m12 m8a_08b_m22
      m8a_08b_m11Col m8a_08b_m12Col m8a_08b_m22Col
      m8a_08b_hsI m8a_08b_hσI m8a_08b_heI
      10 48 1
      11 1 (m8a_08b_ev10_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_59 <|
  hr
private theorem m8a_08b_ev10_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_08b_m11 m8a_08b_m12 m8a_08b_m22
      m8a_08b_m11Col m8a_08b_m12Col m8a_08b_m22Col
      m8a_08b_hsI m8a_08b_hσI m8a_08b_heI
      10 48 1
      431 16 m8a_08b_ev10_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_08b_ev10_82 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m8a_08b_ev10_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_08b_m11 m8a_08b_m12 m8a_08b_m22
      m8a_08b_m11Col m8a_08b_m12Col m8a_08b_m22Col
      m8a_08b_hsI m8a_08b_hσI m8a_08b_heI
      10 48 1
      11 1 m8a_08b_ev10_boxes = true :=
  m8a_08b_ev10_ok_s0 <|
  m8a_08b_ev10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
