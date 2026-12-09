/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM214Core

/-!
# Mixed Even Continuum Chunk 3 for `[0.5045, 0.5060] x [1.1400, 1.1525]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `lm214` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm214_ev6_0 :
    lm214_evBoxOk 6 ⟨224, 225, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_1 :
    lm214_evBoxOk 6 ⟨225, 227, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_2 :
    lm214_evBoxOk 6 ⟨227, 229, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_3 :
    lm214_evBoxOk 6 ⟨229, 231, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_4 :
    lm214_evBoxOk 6 ⟨231, 233, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_5 :
    lm214_evBoxOk 6 ⟨233, 235, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_6 :
    lm214_evBoxOk 6 ⟨235, 237, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_7 :
    lm214_evBoxOk 6 ⟨237, 239, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_8 :
    lm214_evBoxOk 6 ⟨239, 241, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_9 :
    lm214_evBoxOk 6 ⟨241, 243, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_10 :
    lm214_evBoxOk 6 ⟨243, 245, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_11 :
    lm214_evBoxOk 6 ⟨245, 247, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_12 :
    lm214_evBoxOk 6 ⟨247, 249, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_13 :
    lm214_evBoxOk 6 ⟨249, 251, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_14 :
    lm214_evBoxOk 6 ⟨251, 253, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_15 :
    lm214_evBoxOk 6 ⟨253, 255, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_16 :
    lm214_evBoxOk 6 ⟨255, 257, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_17 :
    lm214_evBoxOk 6 ⟨257, 259, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_18 :
    lm214_evBoxOk 6 ⟨259, 261, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_19 :
    lm214_evBoxOk 6 ⟨261, 263, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_20 :
    lm214_evBoxOk 6 ⟨263, 265, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_21 :
    lm214_evBoxOk 6 ⟨265, 267, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_22 :
    lm214_evBoxOk 6 ⟨267, 269, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_23 :
    lm214_evBoxOk 6 ⟨269, 273, 32, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_24 :
    lm214_evBoxOk 6 ⟨273, 277, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_25 :
    lm214_evBoxOk 6 ⟨277, 281, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_26 :
    lm214_evBoxOk 6 ⟨281, 285, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_27 :
    lm214_evBoxOk 6 ⟨285, 289, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_28 :
    lm214_evBoxOk 6 ⟨289, 293, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_29 :
    lm214_evBoxOk 6 ⟨293, 297, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_30 :
    lm214_evBoxOk 6 ⟨297, 301, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_31 :
    lm214_evBoxOk 6 ⟨301, 305, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_32 :
    lm214_evBoxOk 6 ⟨305, 309, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_33 :
    lm214_evBoxOk 6 ⟨309, 313, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_34 :
    lm214_evBoxOk 6 ⟨313, 317, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_35 :
    lm214_evBoxOk 6 ⟨317, 321, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_36 :
    lm214_evBoxOk 6 ⟨321, 325, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_37 :
    lm214_evBoxOk 6 ⟨325, 329, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_38 :
    lm214_evBoxOk 6 ⟨329, 333, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_39 :
    lm214_evBoxOk 6 ⟨333, 337, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_40 :
    lm214_evBoxOk 6 ⟨337, 341, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_41 :
    lm214_evBoxOk 6 ⟨341, 349, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_42 :
    lm214_evBoxOk 6 ⟨349, 357, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_43 :
    lm214_evBoxOk 6 ⟨357, 365, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_44 :
    lm214_evBoxOk 6 ⟨365, 373, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_45 :
    lm214_evBoxOk 6 ⟨373, 381, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_46 :
    lm214_evBoxOk 6 ⟨381, 389, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_47 :
    lm214_evBoxOk 6 ⟨389, 397, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_48 :
    lm214_evBoxOk 6 ⟨397, 405, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_49 :
    lm214_evBoxOk 6 ⟨405, 413, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_50 :
    lm214_evBoxOk 6 ⟨413, 421, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_51 :
    lm214_evBoxOk 6 ⟨421, 429, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_52 :
    lm214_evBoxOk 6 ⟨429, 437, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_53 :
    lm214_evBoxOk 6 ⟨437, 445, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_54 :
    lm214_evBoxOk 6 ⟨445, 453, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_55 :
    lm214_evBoxOk 6 ⟨453, 461, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_56 :
    lm214_evBoxOk 6 ⟨461, 469, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_57 :
    lm214_evBoxOk 6 ⟨469, 477, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_58 :
    lm214_evBoxOk 6 ⟨477, 493, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_59 :
    lm214_evBoxOk 6 ⟨493, 509, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_60 :
    lm214_evBoxOk 6 ⟨509, 525, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_61 :
    lm214_evBoxOk 6 ⟨525, 541, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_62 :
    lm214_evBoxOk 6 ⟨541, 557, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_63 :
    lm214_evBoxOk 6 ⟨557, 573, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_64 :
    lm214_evBoxOk 6 ⟨573, 589, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_65 :
    lm214_evBoxOk 6 ⟨589, 605, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_66 :
    lm214_evBoxOk 6 ⟨605, 621, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_67 :
    lm214_evBoxOk 6 ⟨621, 637, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_68 :
    lm214_evBoxOk 6 ⟨637, 653, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_69 :
    lm214_evBoxOk 6 ⟨653, 669, 32, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_70 :
    lm214_evBoxOk 6 ⟨669, 685, 32, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_71 :
    lm214_evBoxOk 6 ⟨685, 701, 32, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_72 :
    lm214_evBoxOk 6 ⟨701, 717, 32, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_73 :
    lm214_evBoxOk 6 ⟨717, 733, 32, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_74 :
    lm214_evBoxOk 6 ⟨733, 765, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_75 :
    lm214_evBoxOk 6 ⟨765, 797, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_76 :
    lm214_evBoxOk 6 ⟨797, 829, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_77 :
    lm214_evBoxOk 6 ⟨829, 861, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_78 :
    lm214_evBoxOk 6 ⟨861, 893, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_79 :
    lm214_evBoxOk 6 ⟨893, 925, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm214_ev6_80 :
    lm214_evBoxOk 6 ⟨925, 957, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm214_ev6_81 :
    lm214_evBoxOk 6 ⟨957, 989, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm214_ev6_82 :
    lm214_evBoxOk 6 ⟨989, 1021, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm214_ev6_83 :
    lm214_evBoxOk 6 ⟨1021, 1053, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm214_ev6_84 :
    lm214_evBoxOk 6 ⟨1053, 1085, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm214_ev6_85 :
    lm214_evBoxOk 6 ⟨1085, 1117, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm214_ev6_86 :
    lm214_evBoxOk 6 ⟨1117, 1149, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm214_ev6_87 :
    lm214_evBoxOk 6 ⟨1149, 1181, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm214_ev6_88 :
    lm214_evBoxOk 6 ⟨1181, 1213, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm214_ev6_89 :
    lm214_evBoxOk 6 ⟨1213, 1245, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm214_ev6_90 :
    lm214_evBoxOk 6 ⟨1245, 1280, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm214_ev6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm214_m11 lm214_m12 lm214_m22
      lm214_m11Col lm214_m12Col lm214_m22Col
      lm214_hsI lm214_hσI lm214_heI
      6 40 1
      509 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm214_m11 lm214_m12 lm214_m22
      lm214_m11Col lm214_m12Col lm214_m22Col
      lm214_hsI lm214_hσI lm214_heI
      6 40 1
      7 1 (lm214_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_59 <|
  hr
private theorem lm214_ev6_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm214_m11 lm214_m12 lm214_m22
      lm214_m11Col lm214_m12Col lm214_m22Col
      lm214_hsI lm214_hσI lm214_heI
      6 40 1
      509 32 lm214_ev6_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm214_ev6_90 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem lm214_ev6_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm214_m11 lm214_m12 lm214_m22
      lm214_m11Col lm214_m12Col lm214_m22Col
      lm214_hsI lm214_hσI lm214_heI
      6 40 1
      7 1 lm214_ev6_boxes = true :=
  lm214_ev6_ok_s0 <|
  lm214_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
