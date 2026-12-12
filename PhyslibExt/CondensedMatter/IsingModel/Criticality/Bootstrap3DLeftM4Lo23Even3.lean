/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo23Core

/-!
# Mixed Even Chunk 3 for `[0.507,0.508]x[1.2175,1.225]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m4lo_23` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4lo_23_ev6_0 :
    m4lo_23_evBoxOk 6 ⟨224, 225, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_1 :
    m4lo_23_evBoxOk 6 ⟨225, 227, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_2 :
    m4lo_23_evBoxOk 6 ⟨227, 229, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_3 :
    m4lo_23_evBoxOk 6 ⟨229, 231, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_4 :
    m4lo_23_evBoxOk 6 ⟨231, 233, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_5 :
    m4lo_23_evBoxOk 6 ⟨233, 235, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_6 :
    m4lo_23_evBoxOk 6 ⟨235, 237, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_7 :
    m4lo_23_evBoxOk 6 ⟨237, 239, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_8 :
    m4lo_23_evBoxOk 6 ⟨239, 241, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_9 :
    m4lo_23_evBoxOk 6 ⟨241, 243, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_10 :
    m4lo_23_evBoxOk 6 ⟨243, 245, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_11 :
    m4lo_23_evBoxOk 6 ⟨245, 247, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_12 :
    m4lo_23_evBoxOk 6 ⟨247, 249, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_13 :
    m4lo_23_evBoxOk 6 ⟨249, 251, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_14 :
    m4lo_23_evBoxOk 6 ⟨251, 253, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_15 :
    m4lo_23_evBoxOk 6 ⟨253, 255, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_16 :
    m4lo_23_evBoxOk 6 ⟨255, 257, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_17 :
    m4lo_23_evBoxOk 6 ⟨257, 259, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_18 :
    m4lo_23_evBoxOk 6 ⟨259, 261, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_19 :
    m4lo_23_evBoxOk 6 ⟨261, 263, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_20 :
    m4lo_23_evBoxOk 6 ⟨263, 265, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_21 :
    m4lo_23_evBoxOk 6 ⟨265, 267, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_22 :
    m4lo_23_evBoxOk 6 ⟨267, 269, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_23 :
    m4lo_23_evBoxOk 6 ⟨269, 271, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_24 :
    m4lo_23_evBoxOk 6 ⟨271, 273, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_25 :
    m4lo_23_evBoxOk 6 ⟨273, 277, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_26 :
    m4lo_23_evBoxOk 6 ⟨277, 281, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_27 :
    m4lo_23_evBoxOk 6 ⟨281, 285, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_28 :
    m4lo_23_evBoxOk 6 ⟨285, 289, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_29 :
    m4lo_23_evBoxOk 6 ⟨289, 293, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_30 :
    m4lo_23_evBoxOk 6 ⟨293, 297, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_31 :
    m4lo_23_evBoxOk 6 ⟨297, 301, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_32 :
    m4lo_23_evBoxOk 6 ⟨301, 305, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_33 :
    m4lo_23_evBoxOk 6 ⟨305, 309, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_34 :
    m4lo_23_evBoxOk 6 ⟨309, 313, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_35 :
    m4lo_23_evBoxOk 6 ⟨313, 317, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_36 :
    m4lo_23_evBoxOk 6 ⟨317, 321, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_37 :
    m4lo_23_evBoxOk 6 ⟨321, 325, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_38 :
    m4lo_23_evBoxOk 6 ⟨325, 333, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_39 :
    m4lo_23_evBoxOk 6 ⟨333, 341, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_40 :
    m4lo_23_evBoxOk 6 ⟨341, 349, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_41 :
    m4lo_23_evBoxOk 6 ⟨349, 357, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_42 :
    m4lo_23_evBoxOk 6 ⟨357, 365, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_43 :
    m4lo_23_evBoxOk 6 ⟨365, 373, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_44 :
    m4lo_23_evBoxOk 6 ⟨373, 381, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_45 :
    m4lo_23_evBoxOk 6 ⟨381, 389, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_46 :
    m4lo_23_evBoxOk 6 ⟨389, 397, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_47 :
    m4lo_23_evBoxOk 6 ⟨397, 405, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_48 :
    m4lo_23_evBoxOk 6 ⟨405, 413, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_49 :
    m4lo_23_evBoxOk 6 ⟨413, 421, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_50 :
    m4lo_23_evBoxOk 6 ⟨421, 429, 32, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_51 :
    m4lo_23_evBoxOk 6 ⟨429, 445, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_52 :
    m4lo_23_evBoxOk 6 ⟨445, 461, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_53 :
    m4lo_23_evBoxOk 6 ⟨461, 477, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_54 :
    m4lo_23_evBoxOk 6 ⟨477, 493, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_55 :
    m4lo_23_evBoxOk 6 ⟨493, 509, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_56 :
    m4lo_23_evBoxOk 6 ⟨509, 525, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_57 :
    m4lo_23_evBoxOk 6 ⟨525, 541, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_58 :
    m4lo_23_evBoxOk 6 ⟨541, 557, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_59 :
    m4lo_23_evBoxOk 6 ⟨557, 573, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_60 :
    m4lo_23_evBoxOk 6 ⟨573, 589, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_61 :
    m4lo_23_evBoxOk 6 ⟨589, 605, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_62 :
    m4lo_23_evBoxOk 6 ⟨605, 621, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_63 :
    m4lo_23_evBoxOk 6 ⟨621, 637, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_64 :
    m4lo_23_evBoxOk 6 ⟨637, 653, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_65 :
    m4lo_23_evBoxOk 6 ⟨653, 669, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_66 :
    m4lo_23_evBoxOk 6 ⟨669, 701, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_67 :
    m4lo_23_evBoxOk 6 ⟨701, 733, 32, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_68 :
    m4lo_23_evBoxOk 6 ⟨733, 765, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_69 :
    m4lo_23_evBoxOk 6 ⟨765, 797, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_70 :
    m4lo_23_evBoxOk 6 ⟨797, 829, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_71 :
    m4lo_23_evBoxOk 6 ⟨829, 861, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_72 :
    m4lo_23_evBoxOk 6 ⟨861, 893, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_73 :
    m4lo_23_evBoxOk 6 ⟨893, 925, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_74 :
    m4lo_23_evBoxOk 6 ⟨925, 957, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_75 :
    m4lo_23_evBoxOk 6 ⟨957, 989, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_76 :
    m4lo_23_evBoxOk 6 ⟨989, 1021, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_77 :
    m4lo_23_evBoxOk 6 ⟨1021, 1053, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_78 :
    m4lo_23_evBoxOk 6 ⟨1053, 1085, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_79 :
    m4lo_23_evBoxOk 6 ⟨1085, 1117, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_80 :
    m4lo_23_evBoxOk 6 ⟨1117, 1149, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_81 :
    m4lo_23_evBoxOk 6 ⟨1149, 1181, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_82 :
    m4lo_23_evBoxOk 6 ⟨1181, 1213, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_83 :
    m4lo_23_evBoxOk 6 ⟨1213, 1277, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_84 :
    m4lo_23_evBoxOk 6 ⟨1277, 1280, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m4lo_23_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_23_m11 m4lo_23_m12 m4lo_23_m22
      m4lo_23_m11Col m4lo_23_m12Col m4lo_23_m22Col
      m4lo_23_hsI m4lo_23_hσI m4lo_23_heI
      6 40 1
      573 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_23_m11 m4lo_23_m12 m4lo_23_m22
      m4lo_23_m11Col m4lo_23_m12Col m4lo_23_m22Col
      m4lo_23_hsI m4lo_23_hσI m4lo_23_heI
      6 40 1
      7 1 (m4lo_23_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_59 <|
  hr
private theorem m4lo_23_ev6_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_23_m11 m4lo_23_m12 m4lo_23_m22
      m4lo_23_m11Col m4lo_23_m12Col m4lo_23_m22Col
      m4lo_23_hsI m4lo_23_hσI m4lo_23_heI
      6 40 1
      573 32 m4lo_23_ev6_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_23_ev6_84 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m4lo_23_ev6_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_23_m11 m4lo_23_m12 m4lo_23_m22
      m4lo_23_m11Col m4lo_23_m12Col m4lo_23_m22Col
      m4lo_23_hsI m4lo_23_hσI m4lo_23_heI
      6 40 1
      7 1 m4lo_23_ev6_boxes = true :=
  m4lo_23_ev6_ok_s0 <|
  m4lo_23_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
