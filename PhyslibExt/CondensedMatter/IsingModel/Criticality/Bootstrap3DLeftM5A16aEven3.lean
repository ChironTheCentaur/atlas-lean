/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A16aCore

/-!
# Mixed Even Chunk 3 for `[0.5105,0.512]x[1.22,1.225]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m5a_16a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_16a_ev6_0 :
    m5a_16a_evBoxOk 6 ⟨224, 225, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_1 :
    m5a_16a_evBoxOk 6 ⟨225, 227, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_2 :
    m5a_16a_evBoxOk 6 ⟨227, 229, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_3 :
    m5a_16a_evBoxOk 6 ⟨229, 231, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_4 :
    m5a_16a_evBoxOk 6 ⟨231, 233, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_5 :
    m5a_16a_evBoxOk 6 ⟨233, 235, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_6 :
    m5a_16a_evBoxOk 6 ⟨235, 237, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_7 :
    m5a_16a_evBoxOk 6 ⟨237, 239, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_8 :
    m5a_16a_evBoxOk 6 ⟨239, 241, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_9 :
    m5a_16a_evBoxOk 6 ⟨241, 243, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_10 :
    m5a_16a_evBoxOk 6 ⟨243, 245, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_11 :
    m5a_16a_evBoxOk 6 ⟨245, 247, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_12 :
    m5a_16a_evBoxOk 6 ⟨247, 249, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_13 :
    m5a_16a_evBoxOk 6 ⟨249, 251, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_14 :
    m5a_16a_evBoxOk 6 ⟨251, 253, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_15 :
    m5a_16a_evBoxOk 6 ⟨253, 255, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_16 :
    m5a_16a_evBoxOk 6 ⟨255, 257, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_17 :
    m5a_16a_evBoxOk 6 ⟨257, 259, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_18 :
    m5a_16a_evBoxOk 6 ⟨259, 261, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_19 :
    m5a_16a_evBoxOk 6 ⟨261, 263, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_20 :
    m5a_16a_evBoxOk 6 ⟨263, 265, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_21 :
    m5a_16a_evBoxOk 6 ⟨265, 267, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_22 :
    m5a_16a_evBoxOk 6 ⟨267, 269, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_23 :
    m5a_16a_evBoxOk 6 ⟨269, 271, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_24 :
    m5a_16a_evBoxOk 6 ⟨271, 273, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_25 :
    m5a_16a_evBoxOk 6 ⟨273, 275, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_26 :
    m5a_16a_evBoxOk 6 ⟨275, 277, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_27 :
    m5a_16a_evBoxOk 6 ⟨277, 279, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_28 :
    m5a_16a_evBoxOk 6 ⟨279, 281, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_29 :
    m5a_16a_evBoxOk 6 ⟨281, 283, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_30 :
    m5a_16a_evBoxOk 6 ⟨283, 287, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_31 :
    m5a_16a_evBoxOk 6 ⟨287, 291, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_32 :
    m5a_16a_evBoxOk 6 ⟨291, 295, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_33 :
    m5a_16a_evBoxOk 6 ⟨295, 299, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_34 :
    m5a_16a_evBoxOk 6 ⟨299, 303, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_35 :
    m5a_16a_evBoxOk 6 ⟨303, 307, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_36 :
    m5a_16a_evBoxOk 6 ⟨307, 311, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_37 :
    m5a_16a_evBoxOk 6 ⟨311, 315, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_38 :
    m5a_16a_evBoxOk 6 ⟨315, 319, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_39 :
    m5a_16a_evBoxOk 6 ⟨319, 323, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_40 :
    m5a_16a_evBoxOk 6 ⟨323, 327, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_41 :
    m5a_16a_evBoxOk 6 ⟨327, 331, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_42 :
    m5a_16a_evBoxOk 6 ⟨331, 335, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_43 :
    m5a_16a_evBoxOk 6 ⟨335, 343, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_44 :
    m5a_16a_evBoxOk 6 ⟨343, 351, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_45 :
    m5a_16a_evBoxOk 6 ⟨351, 359, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_46 :
    m5a_16a_evBoxOk 6 ⟨359, 367, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_47 :
    m5a_16a_evBoxOk 6 ⟨367, 375, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_48 :
    m5a_16a_evBoxOk 6 ⟨375, 383, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_49 :
    m5a_16a_evBoxOk 6 ⟨383, 391, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_50 :
    m5a_16a_evBoxOk 6 ⟨391, 399, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_51 :
    m5a_16a_evBoxOk 6 ⟨399, 407, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_52 :
    m5a_16a_evBoxOk 6 ⟨407, 415, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_53 :
    m5a_16a_evBoxOk 6 ⟨415, 423, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_54 :
    m5a_16a_evBoxOk 6 ⟨423, 431, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_55 :
    m5a_16a_evBoxOk 6 ⟨431, 439, 32, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_56 :
    m5a_16a_evBoxOk 6 ⟨439, 455, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_57 :
    m5a_16a_evBoxOk 6 ⟨455, 471, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_58 :
    m5a_16a_evBoxOk 6 ⟨471, 487, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_59 :
    m5a_16a_evBoxOk 6 ⟨487, 503, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_60 :
    m5a_16a_evBoxOk 6 ⟨503, 519, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_61 :
    m5a_16a_evBoxOk 6 ⟨519, 535, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_62 :
    m5a_16a_evBoxOk 6 ⟨535, 551, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_63 :
    m5a_16a_evBoxOk 6 ⟨551, 567, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_64 :
    m5a_16a_evBoxOk 6 ⟨567, 583, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_65 :
    m5a_16a_evBoxOk 6 ⟨583, 599, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_66 :
    m5a_16a_evBoxOk 6 ⟨599, 615, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_67 :
    m5a_16a_evBoxOk 6 ⟨615, 631, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_68 :
    m5a_16a_evBoxOk 6 ⟨631, 647, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_69 :
    m5a_16a_evBoxOk 6 ⟨647, 663, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_70 :
    m5a_16a_evBoxOk 6 ⟨663, 679, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_71 :
    m5a_16a_evBoxOk 6 ⟨679, 711, 32, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_72 :
    m5a_16a_evBoxOk 6 ⟨711, 743, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_73 :
    m5a_16a_evBoxOk 6 ⟨743, 775, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_74 :
    m5a_16a_evBoxOk 6 ⟨775, 807, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_75 :
    m5a_16a_evBoxOk 6 ⟨807, 839, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_76 :
    m5a_16a_evBoxOk 6 ⟨839, 871, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_77 :
    m5a_16a_evBoxOk 6 ⟨871, 903, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_78 :
    m5a_16a_evBoxOk 6 ⟨903, 935, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_79 :
    m5a_16a_evBoxOk 6 ⟨935, 967, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_80 :
    m5a_16a_evBoxOk 6 ⟨967, 999, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_81 :
    m5a_16a_evBoxOk 6 ⟨999, 1031, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_82 :
    m5a_16a_evBoxOk 6 ⟨1031, 1063, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_83 :
    m5a_16a_evBoxOk 6 ⟨1063, 1095, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_84 :
    m5a_16a_evBoxOk 6 ⟨1095, 1127, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_85 :
    m5a_16a_evBoxOk 6 ⟨1127, 1159, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_86 :
    m5a_16a_evBoxOk 6 ⟨1159, 1191, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_87 :
    m5a_16a_evBoxOk 6 ⟨1191, 1255, 32, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_88 :
    m5a_16a_evBoxOk 6 ⟨1255, 1280, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_16a_m11 m5a_16a_m12 m5a_16a_m22
      m5a_16a_m11Col m5a_16a_m12Col m5a_16a_m22Col
      m5a_16a_hsI m5a_16a_hσI m5a_16a_heI
      6 40 1
      503 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_16a_m11 m5a_16a_m12 m5a_16a_m22
      m5a_16a_m11Col m5a_16a_m12Col m5a_16a_m22Col
      m5a_16a_hsI m5a_16a_hσI m5a_16a_heI
      6 40 1
      7 1 (m5a_16a_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_59 <|
  hr
private theorem m5a_16a_ev6_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_16a_m11 m5a_16a_m12 m5a_16a_m22
      m5a_16a_m11Col m5a_16a_m12Col m5a_16a_m22Col
      m5a_16a_hsI m5a_16a_hσI m5a_16a_heI
      6 40 1
      503 32 m5a_16a_ev6_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev6_88 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m5a_16a_ev6_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_16a_m11 m5a_16a_m12 m5a_16a_m22
      m5a_16a_m11Col m5a_16a_m12Col m5a_16a_m22Col
      m5a_16a_hsI m5a_16a_hσI m5a_16a_heI
      6 40 1
      7 1 m5a_16a_ev6_boxes = true :=
  m5a_16a_ev6_ok_s0 <|
  m5a_16a_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
