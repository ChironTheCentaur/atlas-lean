/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbStripL00bCore

/-!
# Mixed Even Chunk 5 for `[0.512,0.5135]x[1.355625,1.3575]` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `m7bbsl_00b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbsl_00b_ev10_0 :
    m7bbsl_00b_evBoxOk 10 ⟨176, 177, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_1 :
    m7bbsl_00b_evBoxOk 10 ⟨177, 178, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_2 :
    m7bbsl_00b_evBoxOk 10 ⟨178, 179, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_3 :
    m7bbsl_00b_evBoxOk 10 ⟨179, 180, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_4 :
    m7bbsl_00b_evBoxOk 10 ⟨180, 181, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_5 :
    m7bbsl_00b_evBoxOk 10 ⟨181, 182, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_6 :
    m7bbsl_00b_evBoxOk 10 ⟨182, 183, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_7 :
    m7bbsl_00b_evBoxOk 10 ⟨183, 184, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_8 :
    m7bbsl_00b_evBoxOk 10 ⟨184, 185, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_9 :
    m7bbsl_00b_evBoxOk 10 ⟨185, 186, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_10 :
    m7bbsl_00b_evBoxOk 10 ⟨186, 187, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_11 :
    m7bbsl_00b_evBoxOk 10 ⟨187, 188, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_12 :
    m7bbsl_00b_evBoxOk 10 ⟨188, 189, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_13 :
    m7bbsl_00b_evBoxOk 10 ⟨189, 190, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_14 :
    m7bbsl_00b_evBoxOk 10 ⟨190, 191, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_15 :
    m7bbsl_00b_evBoxOk 10 ⟨191, 193, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_16 :
    m7bbsl_00b_evBoxOk 10 ⟨193, 195, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_17 :
    m7bbsl_00b_evBoxOk 10 ⟨195, 197, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_18 :
    m7bbsl_00b_evBoxOk 10 ⟨197, 199, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_19 :
    m7bbsl_00b_evBoxOk 10 ⟨199, 201, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_20 :
    m7bbsl_00b_evBoxOk 10 ⟨201, 203, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_21 :
    m7bbsl_00b_evBoxOk 10 ⟨203, 205, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_22 :
    m7bbsl_00b_evBoxOk 10 ⟨205, 207, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_23 :
    m7bbsl_00b_evBoxOk 10 ⟨207, 209, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_24 :
    m7bbsl_00b_evBoxOk 10 ⟨209, 211, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_25 :
    m7bbsl_00b_evBoxOk 10 ⟨211, 213, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_26 :
    m7bbsl_00b_evBoxOk 10 ⟨213, 215, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_27 :
    m7bbsl_00b_evBoxOk 10 ⟨215, 217, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_28 :
    m7bbsl_00b_evBoxOk 10 ⟨217, 219, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_29 :
    m7bbsl_00b_evBoxOk 10 ⟨219, 221, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_30 :
    m7bbsl_00b_evBoxOk 10 ⟨221, 223, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_31 :
    m7bbsl_00b_evBoxOk 10 ⟨223, 225, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_32 :
    m7bbsl_00b_evBoxOk 10 ⟨225, 227, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_33 :
    m7bbsl_00b_evBoxOk 10 ⟨227, 229, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_34 :
    m7bbsl_00b_evBoxOk 10 ⟨229, 231, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_35 :
    m7bbsl_00b_evBoxOk 10 ⟨231, 233, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_36 :
    m7bbsl_00b_evBoxOk 10 ⟨233, 235, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_37 :
    m7bbsl_00b_evBoxOk 10 ⟨235, 237, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_38 :
    m7bbsl_00b_evBoxOk 10 ⟨237, 239, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_39 :
    m7bbsl_00b_evBoxOk 10 ⟨239, 241, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_40 :
    m7bbsl_00b_evBoxOk 10 ⟨241, 243, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_41 :
    m7bbsl_00b_evBoxOk 10 ⟨243, 247, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_42 :
    m7bbsl_00b_evBoxOk 10 ⟨247, 251, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_43 :
    m7bbsl_00b_evBoxOk 10 ⟨251, 255, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_44 :
    m7bbsl_00b_evBoxOk 10 ⟨255, 259, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_45 :
    m7bbsl_00b_evBoxOk 10 ⟨259, 263, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_46 :
    m7bbsl_00b_evBoxOk 10 ⟨263, 267, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_47 :
    m7bbsl_00b_evBoxOk 10 ⟨267, 271, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_48 :
    m7bbsl_00b_evBoxOk 10 ⟨271, 275, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_49 :
    m7bbsl_00b_evBoxOk 10 ⟨275, 279, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_50 :
    m7bbsl_00b_evBoxOk 10 ⟨279, 283, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_51 :
    m7bbsl_00b_evBoxOk 10 ⟨283, 287, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_52 :
    m7bbsl_00b_evBoxOk 10 ⟨287, 291, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_53 :
    m7bbsl_00b_evBoxOk 10 ⟨291, 295, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_54 :
    m7bbsl_00b_evBoxOk 10 ⟨295, 299, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_55 :
    m7bbsl_00b_evBoxOk 10 ⟨299, 303, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_56 :
    m7bbsl_00b_evBoxOk 10 ⟨303, 307, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_57 :
    m7bbsl_00b_evBoxOk 10 ⟨307, 311, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_58 :
    m7bbsl_00b_evBoxOk 10 ⟨311, 315, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_59 :
    m7bbsl_00b_evBoxOk 10 ⟨315, 319, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_60 :
    m7bbsl_00b_evBoxOk 10 ⟨319, 323, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_61 :
    m7bbsl_00b_evBoxOk 10 ⟨323, 327, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_62 :
    m7bbsl_00b_evBoxOk 10 ⟨327, 331, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_63 :
    m7bbsl_00b_evBoxOk 10 ⟨331, 335, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_64 :
    m7bbsl_00b_evBoxOk 10 ⟨335, 339, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_65 :
    m7bbsl_00b_evBoxOk 10 ⟨339, 343, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_66 :
    m7bbsl_00b_evBoxOk 10 ⟨343, 347, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_67 :
    m7bbsl_00b_evBoxOk 10 ⟨347, 351, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_68 :
    m7bbsl_00b_evBoxOk 10 ⟨351, 355, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_69 :
    m7bbsl_00b_evBoxOk 10 ⟨355, 359, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_70 :
    m7bbsl_00b_evBoxOk 10 ⟨359, 363, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_71 :
    m7bbsl_00b_evBoxOk 10 ⟨363, 367, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_72 :
    m7bbsl_00b_evBoxOk 10 ⟨367, 371, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_73 :
    m7bbsl_00b_evBoxOk 10 ⟨371, 375, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_74 :
    m7bbsl_00b_evBoxOk 10 ⟨375, 379, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_75 :
    m7bbsl_00b_evBoxOk 10 ⟨379, 387, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_76 :
    m7bbsl_00b_evBoxOk 10 ⟨387, 395, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_77 :
    m7bbsl_00b_evBoxOk 10 ⟨395, 403, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_78 :
    m7bbsl_00b_evBoxOk 10 ⟨403, 411, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_79 :
    m7bbsl_00b_evBoxOk 10 ⟨411, 419, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_80 :
    m7bbsl_00b_evBoxOk 10 ⟨419, 427, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_81 :
    m7bbsl_00b_evBoxOk 10 ⟨427, 435, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_82 :
    m7bbsl_00b_evBoxOk 10 ⟨435, 443, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_83 :
    m7bbsl_00b_evBoxOk 10 ⟨443, 451, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_84 :
    m7bbsl_00b_evBoxOk 10 ⟨451, 459, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_85 :
    m7bbsl_00b_evBoxOk 10 ⟨459, 467, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_86 :
    m7bbsl_00b_evBoxOk 10 ⟨467, 475, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_87 :
    m7bbsl_00b_evBoxOk 10 ⟨475, 483, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_88 :
    m7bbsl_00b_evBoxOk 10 ⟨483, 491, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_89 :
    m7bbsl_00b_evBoxOk 10 ⟨491, 499, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_90 :
    m7bbsl_00b_evBoxOk 10 ⟨499, 507, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_91 :
    m7bbsl_00b_evBoxOk 10 ⟨507, 515, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_92 :
    m7bbsl_00b_evBoxOk 10 ⟨515, 523, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_93 :
    m7bbsl_00b_evBoxOk 10 ⟨523, 531, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_94 :
    m7bbsl_00b_evBoxOk 10 ⟨531, 547, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_95 :
    m7bbsl_00b_evBoxOk 10 ⟨547, 563, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_96 :
    m7bbsl_00b_evBoxOk 10 ⟨563, 579, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_97 :
    m7bbsl_00b_evBoxOk 10 ⟨579, 595, 16, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_98 :
    m7bbsl_00b_evBoxOk 10 ⟨595, 611, 16, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_99 :
    m7bbsl_00b_evBoxOk 10 ⟨611, 627, 16, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_100 :
    m7bbsl_00b_evBoxOk 10 ⟨627, 643, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_101 :
    m7bbsl_00b_evBoxOk 10 ⟨643, 659, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_102 :
    m7bbsl_00b_evBoxOk 10 ⟨659, 675, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_103 :
    m7bbsl_00b_evBoxOk 10 ⟨675, 691, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_104 :
    m7bbsl_00b_evBoxOk 10 ⟨691, 707, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_105 :
    m7bbsl_00b_evBoxOk 10 ⟨707, 723, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_106 :
    m7bbsl_00b_evBoxOk 10 ⟨723, 739, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_107 :
    m7bbsl_00b_evBoxOk 10 ⟨1478, 1507, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_108 :
    m7bbsl_00b_evBoxOk 10 ⟨1507, 1536, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev10_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00b_m11 m7bbsl_00b_m12 m7bbsl_00b_m22
      m7bbsl_00b_m11Col m7bbsl_00b_m12Col m7bbsl_00b_m22Col
      m7bbsl_00b_hsI m7bbsl_00b_hσI m7bbsl_00b_heI
      10 48 1
      319 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00b_m11 m7bbsl_00b_m12 m7bbsl_00b_m22
      m7bbsl_00b_m11Col m7bbsl_00b_m12Col m7bbsl_00b_m22Col
      m7bbsl_00b_hsI m7bbsl_00b_hσI m7bbsl_00b_heI
      10 48 1
      11 1 (m7bbsl_00b_ev10_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_59 <|
  hr
private theorem m7bbsl_00b_ev10_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00b_m11 m7bbsl_00b_m12 m7bbsl_00b_m22
      m7bbsl_00b_m11Col m7bbsl_00b_m12Col m7bbsl_00b_m22Col
      m7bbsl_00b_hsI m7bbsl_00b_hσI m7bbsl_00b_heI
      10 48 1
      319 16 m7bbsl_00b_ev10_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev10_108 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m7bbsl_00b_ev10_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00b_m11 m7bbsl_00b_m12 m7bbsl_00b_m22
      m7bbsl_00b_m11Col m7bbsl_00b_m12Col m7bbsl_00b_m22Col
      m7bbsl_00b_hsI m7bbsl_00b_hσI m7bbsl_00b_heI
      10 48 1
      11 1 m7bbsl_00b_ev10_boxes = true :=
  m7bbsl_00b_ev10_ok_s0 <|
  m7bbsl_00b_ev10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
