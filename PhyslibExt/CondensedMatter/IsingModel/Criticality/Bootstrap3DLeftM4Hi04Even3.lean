/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi04Core

/-!
# Mixed Even Chunk 3 for `[0.507,0.5075]x[1.255,1.2625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m4hi_04` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4hi_04_ev6_0 :
    m4hi_04_evBoxOk 6 ⟨224, 225, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_1 :
    m4hi_04_evBoxOk 6 ⟨225, 226, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_2 :
    m4hi_04_evBoxOk 6 ⟨226, 227, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_3 :
    m4hi_04_evBoxOk 6 ⟨227, 228, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_4 :
    m4hi_04_evBoxOk 6 ⟨228, 229, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_5 :
    m4hi_04_evBoxOk 6 ⟨229, 230, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_6 :
    m4hi_04_evBoxOk 6 ⟨230, 231, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_7 :
    m4hi_04_evBoxOk 6 ⟨231, 232, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_8 :
    m4hi_04_evBoxOk 6 ⟨232, 233, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_9 :
    m4hi_04_evBoxOk 6 ⟨233, 234, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_10 :
    m4hi_04_evBoxOk 6 ⟨234, 235, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_11 :
    m4hi_04_evBoxOk 6 ⟨235, 236, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_12 :
    m4hi_04_evBoxOk 6 ⟨236, 237, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_13 :
    m4hi_04_evBoxOk 6 ⟨237, 238, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_14 :
    m4hi_04_evBoxOk 6 ⟨238, 239, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_15 :
    m4hi_04_evBoxOk 6 ⟨239, 240, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_16 :
    m4hi_04_evBoxOk 6 ⟨240, 241, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_17 :
    m4hi_04_evBoxOk 6 ⟨241, 242, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_18 :
    m4hi_04_evBoxOk 6 ⟨242, 243, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_19 :
    m4hi_04_evBoxOk 6 ⟨243, 245, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_20 :
    m4hi_04_evBoxOk 6 ⟨245, 247, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_21 :
    m4hi_04_evBoxOk 6 ⟨247, 249, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_22 :
    m4hi_04_evBoxOk 6 ⟨249, 251, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_23 :
    m4hi_04_evBoxOk 6 ⟨251, 253, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_24 :
    m4hi_04_evBoxOk 6 ⟨253, 255, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_25 :
    m4hi_04_evBoxOk 6 ⟨255, 257, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_26 :
    m4hi_04_evBoxOk 6 ⟨257, 259, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_27 :
    m4hi_04_evBoxOk 6 ⟨259, 261, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_28 :
    m4hi_04_evBoxOk 6 ⟨261, 263, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_29 :
    m4hi_04_evBoxOk 6 ⟨263, 265, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_30 :
    m4hi_04_evBoxOk 6 ⟨265, 267, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_31 :
    m4hi_04_evBoxOk 6 ⟨267, 269, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_32 :
    m4hi_04_evBoxOk 6 ⟨269, 271, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_33 :
    m4hi_04_evBoxOk 6 ⟨271, 273, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_34 :
    m4hi_04_evBoxOk 6 ⟨273, 275, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_35 :
    m4hi_04_evBoxOk 6 ⟨275, 277, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_36 :
    m4hi_04_evBoxOk 6 ⟨277, 279, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_37 :
    m4hi_04_evBoxOk 6 ⟨279, 283, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_38 :
    m4hi_04_evBoxOk 6 ⟨283, 287, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_39 :
    m4hi_04_evBoxOk 6 ⟨287, 291, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_40 :
    m4hi_04_evBoxOk 6 ⟨291, 295, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_41 :
    m4hi_04_evBoxOk 6 ⟨295, 299, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_42 :
    m4hi_04_evBoxOk 6 ⟨299, 303, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_43 :
    m4hi_04_evBoxOk 6 ⟨303, 307, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_44 :
    m4hi_04_evBoxOk 6 ⟨307, 311, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_45 :
    m4hi_04_evBoxOk 6 ⟨311, 315, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_46 :
    m4hi_04_evBoxOk 6 ⟨315, 319, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_47 :
    m4hi_04_evBoxOk 6 ⟨319, 323, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_48 :
    m4hi_04_evBoxOk 6 ⟨323, 327, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_49 :
    m4hi_04_evBoxOk 6 ⟨327, 331, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_50 :
    m4hi_04_evBoxOk 6 ⟨331, 339, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_51 :
    m4hi_04_evBoxOk 6 ⟨339, 347, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_52 :
    m4hi_04_evBoxOk 6 ⟨347, 355, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_53 :
    m4hi_04_evBoxOk 6 ⟨355, 363, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_54 :
    m4hi_04_evBoxOk 6 ⟨363, 371, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_55 :
    m4hi_04_evBoxOk 6 ⟨371, 379, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_56 :
    m4hi_04_evBoxOk 6 ⟨379, 387, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_57 :
    m4hi_04_evBoxOk 6 ⟨387, 395, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_58 :
    m4hi_04_evBoxOk 6 ⟨395, 403, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_59 :
    m4hi_04_evBoxOk 6 ⟨403, 411, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_60 :
    m4hi_04_evBoxOk 6 ⟨411, 419, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_61 :
    m4hi_04_evBoxOk 6 ⟨419, 427, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_62 :
    m4hi_04_evBoxOk 6 ⟨427, 435, 32, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_63 :
    m4hi_04_evBoxOk 6 ⟨435, 451, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_64 :
    m4hi_04_evBoxOk 6 ⟨451, 467, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_65 :
    m4hi_04_evBoxOk 6 ⟨467, 483, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_66 :
    m4hi_04_evBoxOk 6 ⟨483, 499, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_67 :
    m4hi_04_evBoxOk 6 ⟨499, 515, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_68 :
    m4hi_04_evBoxOk 6 ⟨515, 531, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_69 :
    m4hi_04_evBoxOk 6 ⟨531, 547, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_70 :
    m4hi_04_evBoxOk 6 ⟨547, 563, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_71 :
    m4hi_04_evBoxOk 6 ⟨563, 579, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_72 :
    m4hi_04_evBoxOk 6 ⟨579, 595, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_73 :
    m4hi_04_evBoxOk 6 ⟨595, 611, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_74 :
    m4hi_04_evBoxOk 6 ⟨611, 627, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_75 :
    m4hi_04_evBoxOk 6 ⟨627, 643, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_76 :
    m4hi_04_evBoxOk 6 ⟨643, 659, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_77 :
    m4hi_04_evBoxOk 6 ⟨659, 675, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_78 :
    m4hi_04_evBoxOk 6 ⟨675, 707, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_79 :
    m4hi_04_evBoxOk 6 ⟨707, 739, 32, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_80 :
    m4hi_04_evBoxOk 6 ⟨739, 771, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_81 :
    m4hi_04_evBoxOk 6 ⟨771, 803, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_82 :
    m4hi_04_evBoxOk 6 ⟨803, 835, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_83 :
    m4hi_04_evBoxOk 6 ⟨835, 867, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_84 :
    m4hi_04_evBoxOk 6 ⟨867, 899, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_85 :
    m4hi_04_evBoxOk 6 ⟨899, 931, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_86 :
    m4hi_04_evBoxOk 6 ⟨931, 963, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_87 :
    m4hi_04_evBoxOk 6 ⟨963, 995, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_88 :
    m4hi_04_evBoxOk 6 ⟨995, 1027, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_89 :
    m4hi_04_evBoxOk 6 ⟨1027, 1059, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_90 :
    m4hi_04_evBoxOk 6 ⟨1059, 1091, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_91 :
    m4hi_04_evBoxOk 6 ⟨1091, 1123, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_92 :
    m4hi_04_evBoxOk 6 ⟨1123, 1155, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_93 :
    m4hi_04_evBoxOk 6 ⟨1155, 1187, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_94 :
    m4hi_04_evBoxOk 6 ⟨1187, 1251, 32, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_95 :
    m4hi_04_evBoxOk 6 ⟨1251, 1280, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m4hi_04_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_04_m11 m4hi_04_m12 m4hi_04_m22
      m4hi_04_m11Col m4hi_04_m12Col m4hi_04_m22Col
      m4hi_04_hsI m4hi_04_hσI m4hi_04_heI
      6 40 1
      411 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_04_m11 m4hi_04_m12 m4hi_04_m22
      m4hi_04_m11Col m4hi_04_m12Col m4hi_04_m22Col
      m4hi_04_hsI m4hi_04_hσI m4hi_04_heI
      6 40 1
      7 1 (m4hi_04_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_59 <|
  hr
private theorem m4hi_04_ev6_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_04_m11 m4hi_04_m12 m4hi_04_m22
      m4hi_04_m11Col m4hi_04_m12Col m4hi_04_m22Col
      m4hi_04_hsI m4hi_04_hσI m4hi_04_heI
      6 40 1
      411 32 m4hi_04_ev6_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_04_ev6_95 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m4hi_04_ev6_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_04_m11 m4hi_04_m12 m4hi_04_m22
      m4hi_04_m11Col m4hi_04_m12Col m4hi_04_m22Col
      m4hi_04_hsI m4hi_04_hσI m4hi_04_heI
      6 40 1
      7 1 m4hi_04_ev6_boxes = true :=
  m4hi_04_ev6_ok_s0 <|
  m4hi_04_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
