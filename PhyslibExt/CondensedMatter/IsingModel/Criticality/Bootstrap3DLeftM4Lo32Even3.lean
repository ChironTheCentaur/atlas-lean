/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo32Core

/-!
# Mixed Even Chunk 3 for `[0.508,0.509]x[1.18,1.1875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m4lo_32` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4lo_32_ev6_0 :
    m4lo_32_evBoxOk 6 ⟨224, 225, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_1 :
    m4lo_32_evBoxOk 6 ⟨225, 227, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_2 :
    m4lo_32_evBoxOk 6 ⟨227, 229, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_3 :
    m4lo_32_evBoxOk 6 ⟨229, 231, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_4 :
    m4lo_32_evBoxOk 6 ⟨231, 233, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_5 :
    m4lo_32_evBoxOk 6 ⟨233, 235, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_6 :
    m4lo_32_evBoxOk 6 ⟨235, 237, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_7 :
    m4lo_32_evBoxOk 6 ⟨237, 239, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_8 :
    m4lo_32_evBoxOk 6 ⟨239, 241, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_9 :
    m4lo_32_evBoxOk 6 ⟨241, 243, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_10 :
    m4lo_32_evBoxOk 6 ⟨243, 245, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_11 :
    m4lo_32_evBoxOk 6 ⟨245, 247, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_12 :
    m4lo_32_evBoxOk 6 ⟨247, 249, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_13 :
    m4lo_32_evBoxOk 6 ⟨249, 251, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_14 :
    m4lo_32_evBoxOk 6 ⟨251, 253, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_15 :
    m4lo_32_evBoxOk 6 ⟨253, 255, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_16 :
    m4lo_32_evBoxOk 6 ⟨255, 257, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_17 :
    m4lo_32_evBoxOk 6 ⟨257, 259, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_18 :
    m4lo_32_evBoxOk 6 ⟨259, 261, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_19 :
    m4lo_32_evBoxOk 6 ⟨261, 263, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_20 :
    m4lo_32_evBoxOk 6 ⟨263, 265, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_21 :
    m4lo_32_evBoxOk 6 ⟨265, 267, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_22 :
    m4lo_32_evBoxOk 6 ⟨267, 271, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_23 :
    m4lo_32_evBoxOk 6 ⟨271, 275, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_24 :
    m4lo_32_evBoxOk 6 ⟨275, 279, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_25 :
    m4lo_32_evBoxOk 6 ⟨279, 283, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_26 :
    m4lo_32_evBoxOk 6 ⟨283, 287, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_27 :
    m4lo_32_evBoxOk 6 ⟨287, 291, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_28 :
    m4lo_32_evBoxOk 6 ⟨291, 295, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_29 :
    m4lo_32_evBoxOk 6 ⟨295, 299, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_30 :
    m4lo_32_evBoxOk 6 ⟨299, 303, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_31 :
    m4lo_32_evBoxOk 6 ⟨303, 307, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_32 :
    m4lo_32_evBoxOk 6 ⟨307, 311, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_33 :
    m4lo_32_evBoxOk 6 ⟨311, 315, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_34 :
    m4lo_32_evBoxOk 6 ⟨315, 319, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_35 :
    m4lo_32_evBoxOk 6 ⟨319, 327, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_36 :
    m4lo_32_evBoxOk 6 ⟨327, 335, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_37 :
    m4lo_32_evBoxOk 6 ⟨335, 343, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_38 :
    m4lo_32_evBoxOk 6 ⟨343, 351, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_39 :
    m4lo_32_evBoxOk 6 ⟨351, 359, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_40 :
    m4lo_32_evBoxOk 6 ⟨359, 367, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_41 :
    m4lo_32_evBoxOk 6 ⟨367, 375, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_42 :
    m4lo_32_evBoxOk 6 ⟨375, 383, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_43 :
    m4lo_32_evBoxOk 6 ⟨383, 391, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_44 :
    m4lo_32_evBoxOk 6 ⟨391, 399, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_45 :
    m4lo_32_evBoxOk 6 ⟨399, 407, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_46 :
    m4lo_32_evBoxOk 6 ⟨407, 415, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_47 :
    m4lo_32_evBoxOk 6 ⟨415, 423, 32, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_48 :
    m4lo_32_evBoxOk 6 ⟨423, 439, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_49 :
    m4lo_32_evBoxOk 6 ⟨439, 455, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_50 :
    m4lo_32_evBoxOk 6 ⟨455, 471, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_51 :
    m4lo_32_evBoxOk 6 ⟨471, 487, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_52 :
    m4lo_32_evBoxOk 6 ⟨487, 503, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_53 :
    m4lo_32_evBoxOk 6 ⟨503, 519, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_54 :
    m4lo_32_evBoxOk 6 ⟨519, 535, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_55 :
    m4lo_32_evBoxOk 6 ⟨535, 551, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_56 :
    m4lo_32_evBoxOk 6 ⟨551, 567, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_57 :
    m4lo_32_evBoxOk 6 ⟨567, 583, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_58 :
    m4lo_32_evBoxOk 6 ⟨583, 599, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_59 :
    m4lo_32_evBoxOk 6 ⟨599, 615, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_60 :
    m4lo_32_evBoxOk 6 ⟨615, 631, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_61 :
    m4lo_32_evBoxOk 6 ⟨631, 647, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_62 :
    m4lo_32_evBoxOk 6 ⟨647, 663, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_63 :
    m4lo_32_evBoxOk 6 ⟨663, 695, 32, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_64 :
    m4lo_32_evBoxOk 6 ⟨695, 727, 32, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_65 :
    m4lo_32_evBoxOk 6 ⟨727, 759, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_66 :
    m4lo_32_evBoxOk 6 ⟨759, 791, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_67 :
    m4lo_32_evBoxOk 6 ⟨791, 823, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_68 :
    m4lo_32_evBoxOk 6 ⟨823, 855, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_69 :
    m4lo_32_evBoxOk 6 ⟨855, 887, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_70 :
    m4lo_32_evBoxOk 6 ⟨887, 919, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_71 :
    m4lo_32_evBoxOk 6 ⟨919, 951, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_72 :
    m4lo_32_evBoxOk 6 ⟨951, 983, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_73 :
    m4lo_32_evBoxOk 6 ⟨983, 1015, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_74 :
    m4lo_32_evBoxOk 6 ⟨1015, 1047, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_75 :
    m4lo_32_evBoxOk 6 ⟨1047, 1079, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_76 :
    m4lo_32_evBoxOk 6 ⟨1079, 1111, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_77 :
    m4lo_32_evBoxOk 6 ⟨1111, 1143, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_78 :
    m4lo_32_evBoxOk 6 ⟨1143, 1175, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_79 :
    m4lo_32_evBoxOk 6 ⟨1175, 1207, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_80 :
    m4lo_32_evBoxOk 6 ⟨1207, 1271, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_81 :
    m4lo_32_evBoxOk 6 ⟨1271, 1280, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_32_m11 m4lo_32_m12 m4lo_32_m22
      m4lo_32_m11Col m4lo_32_m12Col m4lo_32_m22Col
      m4lo_32_hsI m4lo_32_hσI m4lo_32_heI
      6 40 1
      615 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_32_m11 m4lo_32_m12 m4lo_32_m22
      m4lo_32_m11Col m4lo_32_m12Col m4lo_32_m22Col
      m4lo_32_hsI m4lo_32_hσI m4lo_32_heI
      6 40 1
      7 1 (m4lo_32_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_59 <|
  hr
private theorem m4lo_32_ev6_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_32_m11 m4lo_32_m12 m4lo_32_m22
      m4lo_32_m11Col m4lo_32_m12Col m4lo_32_m22Col
      m4lo_32_hsI m4lo_32_hσI m4lo_32_heI
      6 40 1
      615 32 m4lo_32_ev6_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev6_81 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m4lo_32_ev6_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_32_m11 m4lo_32_m12 m4lo_32_m22
      m4lo_32_m11Col m4lo_32_m12Col m4lo_32_m22Col
      m4lo_32_hsI m4lo_32_hσI m4lo_32_heI
      6 40 1
      7 1 m4lo_32_ev6_boxes = true :=
  m4lo_32_ev6_ok_s0 <|
  m4lo_32_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
