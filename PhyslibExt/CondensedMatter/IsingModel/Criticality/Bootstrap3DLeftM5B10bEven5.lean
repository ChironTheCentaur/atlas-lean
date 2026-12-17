/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B10bCore

/-!
# Mixed Even Chunk 5 for `[0.509,0.5105]x[1.2925,1.295]` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `m5b_10b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_10b_ev10_0 :
    m5b_10b_evBoxOk 10 ⟨176, 177, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_1 :
    m5b_10b_evBoxOk 10 ⟨177, 178, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_2 :
    m5b_10b_evBoxOk 10 ⟨178, 179, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_3 :
    m5b_10b_evBoxOk 10 ⟨179, 180, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_4 :
    m5b_10b_evBoxOk 10 ⟨180, 181, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_5 :
    m5b_10b_evBoxOk 10 ⟨181, 183, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_6 :
    m5b_10b_evBoxOk 10 ⟨183, 185, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_7 :
    m5b_10b_evBoxOk 10 ⟨185, 187, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_8 :
    m5b_10b_evBoxOk 10 ⟨187, 189, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_9 :
    m5b_10b_evBoxOk 10 ⟨189, 191, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_10 :
    m5b_10b_evBoxOk 10 ⟨191, 193, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_11 :
    m5b_10b_evBoxOk 10 ⟨193, 195, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_12 :
    m5b_10b_evBoxOk 10 ⟨195, 197, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_13 :
    m5b_10b_evBoxOk 10 ⟨197, 199, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_14 :
    m5b_10b_evBoxOk 10 ⟨199, 201, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_15 :
    m5b_10b_evBoxOk 10 ⟨201, 203, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_16 :
    m5b_10b_evBoxOk 10 ⟨203, 205, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_17 :
    m5b_10b_evBoxOk 10 ⟨205, 207, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_18 :
    m5b_10b_evBoxOk 10 ⟨207, 209, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_19 :
    m5b_10b_evBoxOk 10 ⟨209, 211, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_20 :
    m5b_10b_evBoxOk 10 ⟨211, 213, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_21 :
    m5b_10b_evBoxOk 10 ⟨213, 215, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_22 :
    m5b_10b_evBoxOk 10 ⟨215, 217, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_23 :
    m5b_10b_evBoxOk 10 ⟨217, 219, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_24 :
    m5b_10b_evBoxOk 10 ⟨219, 221, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_25 :
    m5b_10b_evBoxOk 10 ⟨221, 223, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_26 :
    m5b_10b_evBoxOk 10 ⟨223, 225, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_27 :
    m5b_10b_evBoxOk 10 ⟨225, 227, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_28 :
    m5b_10b_evBoxOk 10 ⟨227, 229, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_29 :
    m5b_10b_evBoxOk 10 ⟨229, 231, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_30 :
    m5b_10b_evBoxOk 10 ⟨231, 233, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_31 :
    m5b_10b_evBoxOk 10 ⟨233, 235, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_32 :
    m5b_10b_evBoxOk 10 ⟨235, 237, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_33 :
    m5b_10b_evBoxOk 10 ⟨237, 239, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_34 :
    m5b_10b_evBoxOk 10 ⟨239, 241, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_35 :
    m5b_10b_evBoxOk 10 ⟨241, 243, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_36 :
    m5b_10b_evBoxOk 10 ⟨243, 245, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_37 :
    m5b_10b_evBoxOk 10 ⟨245, 249, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_38 :
    m5b_10b_evBoxOk 10 ⟨249, 253, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_39 :
    m5b_10b_evBoxOk 10 ⟨253, 257, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_40 :
    m5b_10b_evBoxOk 10 ⟨257, 261, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_41 :
    m5b_10b_evBoxOk 10 ⟨261, 265, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_42 :
    m5b_10b_evBoxOk 10 ⟨265, 269, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_43 :
    m5b_10b_evBoxOk 10 ⟨269, 273, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_44 :
    m5b_10b_evBoxOk 10 ⟨273, 277, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_45 :
    m5b_10b_evBoxOk 10 ⟨277, 281, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_46 :
    m5b_10b_evBoxOk 10 ⟨281, 285, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_47 :
    m5b_10b_evBoxOk 10 ⟨285, 289, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_48 :
    m5b_10b_evBoxOk 10 ⟨289, 293, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_49 :
    m5b_10b_evBoxOk 10 ⟨293, 297, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_50 :
    m5b_10b_evBoxOk 10 ⟨297, 301, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_51 :
    m5b_10b_evBoxOk 10 ⟨301, 305, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_52 :
    m5b_10b_evBoxOk 10 ⟨305, 309, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_53 :
    m5b_10b_evBoxOk 10 ⟨309, 313, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_54 :
    m5b_10b_evBoxOk 10 ⟨313, 317, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_55 :
    m5b_10b_evBoxOk 10 ⟨317, 321, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_56 :
    m5b_10b_evBoxOk 10 ⟨321, 325, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_57 :
    m5b_10b_evBoxOk 10 ⟨325, 329, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_58 :
    m5b_10b_evBoxOk 10 ⟨329, 333, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_59 :
    m5b_10b_evBoxOk 10 ⟨333, 337, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_60 :
    m5b_10b_evBoxOk 10 ⟨337, 341, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_61 :
    m5b_10b_evBoxOk 10 ⟨341, 345, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_62 :
    m5b_10b_evBoxOk 10 ⟨345, 349, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_63 :
    m5b_10b_evBoxOk 10 ⟨349, 353, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_64 :
    m5b_10b_evBoxOk 10 ⟨353, 357, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_65 :
    m5b_10b_evBoxOk 10 ⟨357, 361, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_66 :
    m5b_10b_evBoxOk 10 ⟨361, 369, 16, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_67 :
    m5b_10b_evBoxOk 10 ⟨369, 377, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_68 :
    m5b_10b_evBoxOk 10 ⟨377, 385, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_69 :
    m5b_10b_evBoxOk 10 ⟨385, 393, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_70 :
    m5b_10b_evBoxOk 10 ⟨393, 401, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_71 :
    m5b_10b_evBoxOk 10 ⟨401, 409, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_72 :
    m5b_10b_evBoxOk 10 ⟨409, 417, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_73 :
    m5b_10b_evBoxOk 10 ⟨417, 425, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_74 :
    m5b_10b_evBoxOk 10 ⟨425, 433, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_75 :
    m5b_10b_evBoxOk 10 ⟨433, 441, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_76 :
    m5b_10b_evBoxOk 10 ⟨441, 449, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_77 :
    m5b_10b_evBoxOk 10 ⟨449, 457, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_78 :
    m5b_10b_evBoxOk 10 ⟨457, 465, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_79 :
    m5b_10b_evBoxOk 10 ⟨465, 473, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_80 :
    m5b_10b_evBoxOk 10 ⟨473, 481, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_81 :
    m5b_10b_evBoxOk 10 ⟨481, 489, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_82 :
    m5b_10b_evBoxOk 10 ⟨489, 497, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_83 :
    m5b_10b_evBoxOk 10 ⟨497, 513, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_84 :
    m5b_10b_evBoxOk 10 ⟨513, 529, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_85 :
    m5b_10b_evBoxOk 10 ⟨529, 545, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_86 :
    m5b_10b_evBoxOk 10 ⟨545, 561, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_87 :
    m5b_10b_evBoxOk 10 ⟨561, 577, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_88 :
    m5b_10b_evBoxOk 10 ⟨577, 593, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_89 :
    m5b_10b_evBoxOk 10 ⟨593, 609, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_90 :
    m5b_10b_evBoxOk 10 ⟨609, 625, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_91 :
    m5b_10b_evBoxOk 10 ⟨625, 641, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_92 :
    m5b_10b_evBoxOk 10 ⟨641, 657, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_93 :
    m5b_10b_evBoxOk 10 ⟨657, 673, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_94 :
    m5b_10b_evBoxOk 10 ⟨673, 689, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_95 :
    m5b_10b_evBoxOk 10 ⟨689, 705, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_96 :
    m5b_10b_evBoxOk 10 ⟨705, 721, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_97 :
    m5b_10b_evBoxOk 10 ⟨721, 737, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_98 :
    m5b_10b_evBoxOk 10 ⟨1474, 1505, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_99 :
    m5b_10b_evBoxOk 10 ⟨1505, 1536, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5b_10b_ev10_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_10b_m11 m5b_10b_m12 m5b_10b_m22
      m5b_10b_m11Col m5b_10b_m12Col m5b_10b_m22Col
      m5b_10b_hsI m5b_10b_hσI m5b_10b_heI
      10 48 1
      337 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_10b_m11 m5b_10b_m12 m5b_10b_m22
      m5b_10b_m11Col m5b_10b_m12Col m5b_10b_m22Col
      m5b_10b_hsI m5b_10b_hσI m5b_10b_heI
      10 48 1
      11 1 (m5b_10b_ev10_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_59 <|
  hr
private theorem m5b_10b_ev10_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_10b_m11 m5b_10b_m12 m5b_10b_m22
      m5b_10b_m11Col m5b_10b_m12Col m5b_10b_m22Col
      m5b_10b_hsI m5b_10b_hσI m5b_10b_heI
      10 48 1
      337 16 m5b_10b_ev10_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_10b_ev10_99 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m5b_10b_ev10_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_10b_m11 m5b_10b_m12 m5b_10b_m22
      m5b_10b_m11Col m5b_10b_m12Col m5b_10b_m22Col
      m5b_10b_hsI m5b_10b_hσI m5b_10b_heI
      10 48 1
      11 1 m5b_10b_ev10_boxes = true :=
  m5b_10b_ev10_ok_s0 <|
  m5b_10b_ev10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
