/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6P1D00bbaaCore

/-!
# Mixed Even Chunk 6 for `[0.518225,0.518312]x[1.3935,1.39375]` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `b6p1d_00bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6p1d_00bbaa_ev12_0 :
    b6p1d_00bbaa_evBoxOk 12 ⟨208, 209, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_1 :
    b6p1d_00bbaa_evBoxOk 12 ⟨209, 210, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_2 :
    b6p1d_00bbaa_evBoxOk 12 ⟨210, 211, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_3 :
    b6p1d_00bbaa_evBoxOk 12 ⟨211, 212, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_4 :
    b6p1d_00bbaa_evBoxOk 12 ⟨212, 213, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_5 :
    b6p1d_00bbaa_evBoxOk 12 ⟨213, 215, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_6 :
    b6p1d_00bbaa_evBoxOk 12 ⟨215, 217, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_7 :
    b6p1d_00bbaa_evBoxOk 12 ⟨217, 219, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_8 :
    b6p1d_00bbaa_evBoxOk 12 ⟨219, 221, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_9 :
    b6p1d_00bbaa_evBoxOk 12 ⟨221, 223, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_10 :
    b6p1d_00bbaa_evBoxOk 12 ⟨223, 225, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_11 :
    b6p1d_00bbaa_evBoxOk 12 ⟨225, 227, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_12 :
    b6p1d_00bbaa_evBoxOk 12 ⟨227, 229, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_13 :
    b6p1d_00bbaa_evBoxOk 12 ⟨229, 231, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_14 :
    b6p1d_00bbaa_evBoxOk 12 ⟨231, 233, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_15 :
    b6p1d_00bbaa_evBoxOk 12 ⟨233, 235, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_16 :
    b6p1d_00bbaa_evBoxOk 12 ⟨235, 237, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_17 :
    b6p1d_00bbaa_evBoxOk 12 ⟨237, 239, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_18 :
    b6p1d_00bbaa_evBoxOk 12 ⟨239, 241, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_19 :
    b6p1d_00bbaa_evBoxOk 12 ⟨241, 243, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_20 :
    b6p1d_00bbaa_evBoxOk 12 ⟨243, 245, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_21 :
    b6p1d_00bbaa_evBoxOk 12 ⟨245, 247, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_22 :
    b6p1d_00bbaa_evBoxOk 12 ⟨247, 251, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_23 :
    b6p1d_00bbaa_evBoxOk 12 ⟨251, 255, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_24 :
    b6p1d_00bbaa_evBoxOk 12 ⟨255, 259, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_25 :
    b6p1d_00bbaa_evBoxOk 12 ⟨259, 263, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_26 :
    b6p1d_00bbaa_evBoxOk 12 ⟨263, 267, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_27 :
    b6p1d_00bbaa_evBoxOk 12 ⟨267, 271, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_28 :
    b6p1d_00bbaa_evBoxOk 12 ⟨271, 275, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_29 :
    b6p1d_00bbaa_evBoxOk 12 ⟨275, 279, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_30 :
    b6p1d_00bbaa_evBoxOk 12 ⟨279, 283, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_31 :
    b6p1d_00bbaa_evBoxOk 12 ⟨283, 287, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_32 :
    b6p1d_00bbaa_evBoxOk 12 ⟨287, 291, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_33 :
    b6p1d_00bbaa_evBoxOk 12 ⟨291, 295, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_34 :
    b6p1d_00bbaa_evBoxOk 12 ⟨295, 299, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_35 :
    b6p1d_00bbaa_evBoxOk 12 ⟨299, 303, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_36 :
    b6p1d_00bbaa_evBoxOk 12 ⟨303, 307, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_37 :
    b6p1d_00bbaa_evBoxOk 12 ⟨307, 311, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_38 :
    b6p1d_00bbaa_evBoxOk 12 ⟨311, 315, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_39 :
    b6p1d_00bbaa_evBoxOk 12 ⟨315, 319, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_40 :
    b6p1d_00bbaa_evBoxOk 12 ⟨319, 323, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_41 :
    b6p1d_00bbaa_evBoxOk 12 ⟨323, 327, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_42 :
    b6p1d_00bbaa_evBoxOk 12 ⟨327, 331, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_43 :
    b6p1d_00bbaa_evBoxOk 12 ⟨331, 335, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_44 :
    b6p1d_00bbaa_evBoxOk 12 ⟨335, 339, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_45 :
    b6p1d_00bbaa_evBoxOk 12 ⟨339, 343, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_46 :
    b6p1d_00bbaa_evBoxOk 12 ⟨343, 347, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_47 :
    b6p1d_00bbaa_evBoxOk 12 ⟨347, 351, 16, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_48 :
    b6p1d_00bbaa_evBoxOk 12 ⟨351, 355, 16, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_49 :
    b6p1d_00bbaa_evBoxOk 12 ⟨355, 359, 16, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_50 :
    b6p1d_00bbaa_evBoxOk 12 ⟨359, 363, 16, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_51 :
    b6p1d_00bbaa_evBoxOk 12 ⟨363, 367, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_52 :
    b6p1d_00bbaa_evBoxOk 12 ⟨367, 371, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_53 :
    b6p1d_00bbaa_evBoxOk 12 ⟨371, 375, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_54 :
    b6p1d_00bbaa_evBoxOk 12 ⟨375, 379, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_55 :
    b6p1d_00bbaa_evBoxOk 12 ⟨379, 387, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_56 :
    b6p1d_00bbaa_evBoxOk 12 ⟨387, 395, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_57 :
    b6p1d_00bbaa_evBoxOk 12 ⟨395, 403, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_58 :
    b6p1d_00bbaa_evBoxOk 12 ⟨403, 411, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_59 :
    b6p1d_00bbaa_evBoxOk 12 ⟨411, 419, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_60 :
    b6p1d_00bbaa_evBoxOk 12 ⟨419, 427, 16, 11, 5, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_61 :
    b6p1d_00bbaa_evBoxOk 12 ⟨427, 435, 16, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_62 :
    b6p1d_00bbaa_evBoxOk 12 ⟨435, 443, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_63 :
    b6p1d_00bbaa_evBoxOk 12 ⟨443, 451, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_64 :
    b6p1d_00bbaa_evBoxOk 12 ⟨451, 459, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_65 :
    b6p1d_00bbaa_evBoxOk 12 ⟨459, 467, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_66 :
    b6p1d_00bbaa_evBoxOk 12 ⟨467, 475, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_67 :
    b6p1d_00bbaa_evBoxOk 12 ⟨475, 483, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_68 :
    b6p1d_00bbaa_evBoxOk 12 ⟨483, 491, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_69 :
    b6p1d_00bbaa_evBoxOk 12 ⟨491, 499, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_70 :
    b6p1d_00bbaa_evBoxOk 12 ⟨499, 507, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_71 :
    b6p1d_00bbaa_evBoxOk 12 ⟨507, 515, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_72 :
    b6p1d_00bbaa_evBoxOk 12 ⟨515, 523, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_73 :
    b6p1d_00bbaa_evBoxOk 12 ⟨523, 531, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_74 :
    b6p1d_00bbaa_evBoxOk 12 ⟨531, 539, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_75 :
    b6p1d_00bbaa_evBoxOk 12 ⟨539, 547, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_76 :
    b6p1d_00bbaa_evBoxOk 12 ⟨547, 555, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_77 :
    b6p1d_00bbaa_evBoxOk 12 ⟨555, 571, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_78 :
    b6p1d_00bbaa_evBoxOk 12 ⟨571, 587, 16, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_79 :
    b6p1d_00bbaa_evBoxOk 12 ⟨587, 603, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_80 :
    b6p1d_00bbaa_evBoxOk 12 ⟨603, 619, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_81 :
    b6p1d_00bbaa_evBoxOk 12 ⟨619, 635, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_82 :
    b6p1d_00bbaa_evBoxOk 12 ⟨635, 651, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_83 :
    b6p1d_00bbaa_evBoxOk 12 ⟨651, 667, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_84 :
    b6p1d_00bbaa_evBoxOk 12 ⟨667, 683, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_85 :
    b6p1d_00bbaa_evBoxOk 12 ⟨683, 699, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_86 :
    b6p1d_00bbaa_evBoxOk 12 ⟨699, 715, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_87 :
    b6p1d_00bbaa_evBoxOk 12 ⟨715, 731, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_88 :
    b6p1d_00bbaa_evBoxOk 12 ⟨731, 747, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_89 :
    b6p1d_00bbaa_evBoxOk 12 ⟨747, 768, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_ev12_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbaa_m11 b6p1d_00bbaa_m12 b6p1d_00bbaa_m22
      b6p1d_00bbaa_m11Col b6p1d_00bbaa_m12Col b6p1d_00bbaa_m22Col
      b6p1d_00bbaa_hsI b6p1d_00bbaa_hσI b6p1d_00bbaa_heI
      12 48 1
      419 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbaa_m11 b6p1d_00bbaa_m12 b6p1d_00bbaa_m22
      b6p1d_00bbaa_m11Col b6p1d_00bbaa_m12Col b6p1d_00bbaa_m22Col
      b6p1d_00bbaa_hsI b6p1d_00bbaa_hσI b6p1d_00bbaa_heI
      12 48 1
      13 1 (b6p1d_00bbaa_ev12_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_59 <|
  hr
private theorem b6p1d_00bbaa_ev12_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbaa_m11 b6p1d_00bbaa_m12 b6p1d_00bbaa_m22
      b6p1d_00bbaa_m11Col b6p1d_00bbaa_m12Col b6p1d_00bbaa_m22Col
      b6p1d_00bbaa_hsI b6p1d_00bbaa_hσI b6p1d_00bbaa_heI
      12 48 1
      419 16 b6p1d_00bbaa_ev12_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_ev12_89 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6p1d_00bbaa_ev12_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbaa_m11 b6p1d_00bbaa_m12 b6p1d_00bbaa_m22
      b6p1d_00bbaa_m11Col b6p1d_00bbaa_m12Col b6p1d_00bbaa_m22Col
      b6p1d_00bbaa_hsI b6p1d_00bbaa_hσI b6p1d_00bbaa_heI
      12 48 1
      13 1 b6p1d_00bbaa_ev12_boxes = true :=
  b6p1d_00bbaa_ev12_ok_s0 <|
  b6p1d_00bbaa_ev12_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
