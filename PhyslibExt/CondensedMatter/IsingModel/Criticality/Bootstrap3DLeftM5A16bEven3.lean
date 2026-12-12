/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A16bCore

/-!
# Mixed Even Chunk 3 for `[0.5105,0.512]x[1.225,1.23]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m5a_16b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_16b_ev6_0 :
    m5a_16b_evBoxOk 6 ⟨224, 225, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_1 :
    m5a_16b_evBoxOk 6 ⟨225, 227, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_2 :
    m5a_16b_evBoxOk 6 ⟨227, 229, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_3 :
    m5a_16b_evBoxOk 6 ⟨229, 231, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_4 :
    m5a_16b_evBoxOk 6 ⟨231, 233, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_5 :
    m5a_16b_evBoxOk 6 ⟨233, 235, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_6 :
    m5a_16b_evBoxOk 6 ⟨235, 237, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_7 :
    m5a_16b_evBoxOk 6 ⟨237, 239, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_8 :
    m5a_16b_evBoxOk 6 ⟨239, 241, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_9 :
    m5a_16b_evBoxOk 6 ⟨241, 243, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_10 :
    m5a_16b_evBoxOk 6 ⟨243, 245, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_11 :
    m5a_16b_evBoxOk 6 ⟨245, 247, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_12 :
    m5a_16b_evBoxOk 6 ⟨247, 249, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_13 :
    m5a_16b_evBoxOk 6 ⟨249, 251, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_14 :
    m5a_16b_evBoxOk 6 ⟨251, 252, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_15 :
    m5a_16b_evBoxOk 6 ⟨252, 253, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_16 :
    m5a_16b_evBoxOk 6 ⟨253, 254, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_17 :
    m5a_16b_evBoxOk 6 ⟨254, 255, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_18 :
    m5a_16b_evBoxOk 6 ⟨255, 257, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_19 :
    m5a_16b_evBoxOk 6 ⟨257, 259, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_20 :
    m5a_16b_evBoxOk 6 ⟨259, 261, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_21 :
    m5a_16b_evBoxOk 6 ⟨261, 263, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_22 :
    m5a_16b_evBoxOk 6 ⟨263, 265, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_23 :
    m5a_16b_evBoxOk 6 ⟨265, 267, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_24 :
    m5a_16b_evBoxOk 6 ⟨267, 269, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_25 :
    m5a_16b_evBoxOk 6 ⟨269, 271, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_26 :
    m5a_16b_evBoxOk 6 ⟨271, 273, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_27 :
    m5a_16b_evBoxOk 6 ⟨273, 275, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_28 :
    m5a_16b_evBoxOk 6 ⟨275, 277, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_29 :
    m5a_16b_evBoxOk 6 ⟨277, 279, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_30 :
    m5a_16b_evBoxOk 6 ⟨279, 281, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_31 :
    m5a_16b_evBoxOk 6 ⟨281, 283, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_32 :
    m5a_16b_evBoxOk 6 ⟨283, 285, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_33 :
    m5a_16b_evBoxOk 6 ⟨285, 289, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_34 :
    m5a_16b_evBoxOk 6 ⟨289, 293, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_35 :
    m5a_16b_evBoxOk 6 ⟨293, 297, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_36 :
    m5a_16b_evBoxOk 6 ⟨297, 301, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_37 :
    m5a_16b_evBoxOk 6 ⟨301, 305, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_38 :
    m5a_16b_evBoxOk 6 ⟨305, 309, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_39 :
    m5a_16b_evBoxOk 6 ⟨309, 313, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_40 :
    m5a_16b_evBoxOk 6 ⟨313, 317, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_41 :
    m5a_16b_evBoxOk 6 ⟨317, 321, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_42 :
    m5a_16b_evBoxOk 6 ⟨321, 325, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_43 :
    m5a_16b_evBoxOk 6 ⟨325, 329, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_44 :
    m5a_16b_evBoxOk 6 ⟨329, 333, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_45 :
    m5a_16b_evBoxOk 6 ⟨333, 341, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_46 :
    m5a_16b_evBoxOk 6 ⟨341, 349, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_47 :
    m5a_16b_evBoxOk 6 ⟨349, 357, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_48 :
    m5a_16b_evBoxOk 6 ⟨357, 365, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_49 :
    m5a_16b_evBoxOk 6 ⟨365, 373, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_50 :
    m5a_16b_evBoxOk 6 ⟨373, 381, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_51 :
    m5a_16b_evBoxOk 6 ⟨381, 389, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_52 :
    m5a_16b_evBoxOk 6 ⟨389, 397, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_53 :
    m5a_16b_evBoxOk 6 ⟨397, 405, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_54 :
    m5a_16b_evBoxOk 6 ⟨405, 413, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_55 :
    m5a_16b_evBoxOk 6 ⟨413, 421, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_56 :
    m5a_16b_evBoxOk 6 ⟨421, 429, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_57 :
    m5a_16b_evBoxOk 6 ⟨429, 437, 32, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_58 :
    m5a_16b_evBoxOk 6 ⟨437, 445, 32, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_59 :
    m5a_16b_evBoxOk 6 ⟨445, 461, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_60 :
    m5a_16b_evBoxOk 6 ⟨461, 477, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_61 :
    m5a_16b_evBoxOk 6 ⟨477, 493, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_62 :
    m5a_16b_evBoxOk 6 ⟨493, 509, 32, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_63 :
    m5a_16b_evBoxOk 6 ⟨509, 525, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_64 :
    m5a_16b_evBoxOk 6 ⟨525, 541, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_65 :
    m5a_16b_evBoxOk 6 ⟨541, 557, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_66 :
    m5a_16b_evBoxOk 6 ⟨557, 573, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_67 :
    m5a_16b_evBoxOk 6 ⟨573, 589, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_68 :
    m5a_16b_evBoxOk 6 ⟨589, 605, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_69 :
    m5a_16b_evBoxOk 6 ⟨605, 621, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_70 :
    m5a_16b_evBoxOk 6 ⟨621, 637, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_71 :
    m5a_16b_evBoxOk 6 ⟨637, 653, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_72 :
    m5a_16b_evBoxOk 6 ⟨653, 669, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_73 :
    m5a_16b_evBoxOk 6 ⟨669, 685, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_74 :
    m5a_16b_evBoxOk 6 ⟨685, 717, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_75 :
    m5a_16b_evBoxOk 6 ⟨717, 749, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_76 :
    m5a_16b_evBoxOk 6 ⟨749, 781, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_77 :
    m5a_16b_evBoxOk 6 ⟨781, 813, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_78 :
    m5a_16b_evBoxOk 6 ⟨813, 845, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_79 :
    m5a_16b_evBoxOk 6 ⟨845, 877, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_80 :
    m5a_16b_evBoxOk 6 ⟨877, 909, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_81 :
    m5a_16b_evBoxOk 6 ⟨909, 941, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_82 :
    m5a_16b_evBoxOk 6 ⟨941, 973, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_83 :
    m5a_16b_evBoxOk 6 ⟨973, 1005, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_84 :
    m5a_16b_evBoxOk 6 ⟨1005, 1037, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_85 :
    m5a_16b_evBoxOk 6 ⟨1037, 1069, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_86 :
    m5a_16b_evBoxOk 6 ⟨1069, 1101, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_87 :
    m5a_16b_evBoxOk 6 ⟨1101, 1133, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_88 :
    m5a_16b_evBoxOk 6 ⟨1133, 1165, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_89 :
    m5a_16b_evBoxOk 6 ⟨1165, 1197, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_90 :
    m5a_16b_evBoxOk 6 ⟨1197, 1261, 32, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_91 :
    m5a_16b_evBoxOk 6 ⟨1261, 1280, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_16b_m11 m5a_16b_m12 m5a_16b_m22
      m5a_16b_m11Col m5a_16b_m12Col m5a_16b_m22Col
      m5a_16b_hsI m5a_16b_hσI m5a_16b_heI
      6 40 1
      461 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_16b_m11 m5a_16b_m12 m5a_16b_m22
      m5a_16b_m11Col m5a_16b_m12Col m5a_16b_m22Col
      m5a_16b_hsI m5a_16b_hσI m5a_16b_heI
      6 40 1
      7 1 (m5a_16b_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_59 <|
  hr
private theorem m5a_16b_ev6_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_16b_m11 m5a_16b_m12 m5a_16b_m22
      m5a_16b_m11Col m5a_16b_m12Col m5a_16b_m22Col
      m5a_16b_hsI m5a_16b_hσI m5a_16b_heI
      6 40 1
      461 32 m5a_16b_ev6_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev6_91 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m5a_16b_ev6_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_16b_m11 m5a_16b_m12 m5a_16b_m22
      m5a_16b_m11Col m5a_16b_m12Col m5a_16b_m22Col
      m5a_16b_hsI m5a_16b_hσI m5a_16b_heI
      6 40 1
      7 1 m5a_16b_ev6_boxes = true :=
  m5a_16b_ev6_ok_s0 <|
  m5a_16b_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
