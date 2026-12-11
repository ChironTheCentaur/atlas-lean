/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Core

/-!
# Mixed Even Chunk 6 for `[0.515,0.5155]x[1.364688,1.36625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `sms3_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms3_00_ev12_0 :
    sms3_00_evBoxOk 12 ⟨208, 209, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_1 :
    sms3_00_evBoxOk 12 ⟨209, 211, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_2 :
    sms3_00_evBoxOk 12 ⟨211, 213, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_3 :
    sms3_00_evBoxOk 12 ⟨213, 215, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_4 :
    sms3_00_evBoxOk 12 ⟨215, 217, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_5 :
    sms3_00_evBoxOk 12 ⟨217, 219, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_6 :
    sms3_00_evBoxOk 12 ⟨219, 221, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_7 :
    sms3_00_evBoxOk 12 ⟨221, 223, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_8 :
    sms3_00_evBoxOk 12 ⟨223, 225, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_9 :
    sms3_00_evBoxOk 12 ⟨225, 227, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_10 :
    sms3_00_evBoxOk 12 ⟨227, 229, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_11 :
    sms3_00_evBoxOk 12 ⟨229, 231, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_12 :
    sms3_00_evBoxOk 12 ⟨231, 233, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_13 :
    sms3_00_evBoxOk 12 ⟨233, 235, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_14 :
    sms3_00_evBoxOk 12 ⟨235, 237, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_15 :
    sms3_00_evBoxOk 12 ⟨237, 239, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_16 :
    sms3_00_evBoxOk 12 ⟨239, 241, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_17 :
    sms3_00_evBoxOk 12 ⟨241, 243, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_18 :
    sms3_00_evBoxOk 12 ⟨243, 245, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_19 :
    sms3_00_evBoxOk 12 ⟨245, 247, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_20 :
    sms3_00_evBoxOk 12 ⟨247, 249, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_21 :
    sms3_00_evBoxOk 12 ⟨249, 251, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_22 :
    sms3_00_evBoxOk 12 ⟨251, 253, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_23 :
    sms3_00_evBoxOk 12 ⟨253, 255, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_24 :
    sms3_00_evBoxOk 12 ⟨255, 257, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_25 :
    sms3_00_evBoxOk 12 ⟨257, 259, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_26 :
    sms3_00_evBoxOk 12 ⟨259, 261, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_27 :
    sms3_00_evBoxOk 12 ⟨261, 263, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_28 :
    sms3_00_evBoxOk 12 ⟨263, 265, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_29 :
    sms3_00_evBoxOk 12 ⟨265, 267, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_30 :
    sms3_00_evBoxOk 12 ⟨267, 269, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_31 :
    sms3_00_evBoxOk 12 ⟨269, 271, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_32 :
    sms3_00_evBoxOk 12 ⟨271, 273, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_33 :
    sms3_00_evBoxOk 12 ⟨273, 275, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_34 :
    sms3_00_evBoxOk 12 ⟨275, 277, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_35 :
    sms3_00_evBoxOk 12 ⟨277, 281, 16, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_36 :
    sms3_00_evBoxOk 12 ⟨281, 285, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_37 :
    sms3_00_evBoxOk 12 ⟨285, 289, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_38 :
    sms3_00_evBoxOk 12 ⟨289, 293, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_39 :
    sms3_00_evBoxOk 12 ⟨293, 297, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_40 :
    sms3_00_evBoxOk 12 ⟨297, 301, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_41 :
    sms3_00_evBoxOk 12 ⟨301, 305, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_42 :
    sms3_00_evBoxOk 12 ⟨305, 309, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_43 :
    sms3_00_evBoxOk 12 ⟨309, 313, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_44 :
    sms3_00_evBoxOk 12 ⟨313, 317, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_45 :
    sms3_00_evBoxOk 12 ⟨317, 321, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_46 :
    sms3_00_evBoxOk 12 ⟨321, 325, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_47 :
    sms3_00_evBoxOk 12 ⟨325, 329, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_48 :
    sms3_00_evBoxOk 12 ⟨329, 333, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_49 :
    sms3_00_evBoxOk 12 ⟨333, 337, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_50 :
    sms3_00_evBoxOk 12 ⟨337, 341, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_51 :
    sms3_00_evBoxOk 12 ⟨341, 345, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_52 :
    sms3_00_evBoxOk 12 ⟨345, 349, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_53 :
    sms3_00_evBoxOk 12 ⟨349, 353, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_54 :
    sms3_00_evBoxOk 12 ⟨353, 357, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_55 :
    sms3_00_evBoxOk 12 ⟨357, 361, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_56 :
    sms3_00_evBoxOk 12 ⟨361, 365, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_57 :
    sms3_00_evBoxOk 12 ⟨365, 369, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_58 :
    sms3_00_evBoxOk 12 ⟨369, 373, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_59 :
    sms3_00_evBoxOk 12 ⟨373, 377, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_60 :
    sms3_00_evBoxOk 12 ⟨377, 381, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_61 :
    sms3_00_evBoxOk 12 ⟨381, 385, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_62 :
    sms3_00_evBoxOk 12 ⟨385, 389, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_63 :
    sms3_00_evBoxOk 12 ⟨389, 393, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_64 :
    sms3_00_evBoxOk 12 ⟨393, 397, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_65 :
    sms3_00_evBoxOk 12 ⟨397, 401, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_66 :
    sms3_00_evBoxOk 12 ⟨401, 405, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_67 :
    sms3_00_evBoxOk 12 ⟨405, 409, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_68 :
    sms3_00_evBoxOk 12 ⟨409, 413, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_69 :
    sms3_00_evBoxOk 12 ⟨413, 417, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_70 :
    sms3_00_evBoxOk 12 ⟨417, 421, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_71 :
    sms3_00_evBoxOk 12 ⟨421, 425, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_72 :
    sms3_00_evBoxOk 12 ⟨425, 429, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_73 :
    sms3_00_evBoxOk 12 ⟨429, 437, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_74 :
    sms3_00_evBoxOk 12 ⟨437, 445, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_75 :
    sms3_00_evBoxOk 12 ⟨445, 453, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_76 :
    sms3_00_evBoxOk 12 ⟨453, 461, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_77 :
    sms3_00_evBoxOk 12 ⟨461, 469, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_78 :
    sms3_00_evBoxOk 12 ⟨469, 477, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_79 :
    sms3_00_evBoxOk 12 ⟨477, 485, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_80 :
    sms3_00_evBoxOk 12 ⟨485, 493, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_81 :
    sms3_00_evBoxOk 12 ⟨493, 501, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_82 :
    sms3_00_evBoxOk 12 ⟨501, 509, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_83 :
    sms3_00_evBoxOk 12 ⟨509, 517, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_84 :
    sms3_00_evBoxOk 12 ⟨517, 525, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_85 :
    sms3_00_evBoxOk 12 ⟨525, 533, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_86 :
    sms3_00_evBoxOk 12 ⟨533, 541, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_87 :
    sms3_00_evBoxOk 12 ⟨541, 549, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_88 :
    sms3_00_evBoxOk 12 ⟨549, 557, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_89 :
    sms3_00_evBoxOk 12 ⟨557, 565, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_90 :
    sms3_00_evBoxOk 12 ⟨565, 573, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_91 :
    sms3_00_evBoxOk 12 ⟨573, 581, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_92 :
    sms3_00_evBoxOk 12 ⟨581, 597, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_93 :
    sms3_00_evBoxOk 12 ⟨597, 613, 16, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_94 :
    sms3_00_evBoxOk 12 ⟨613, 629, 16, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_95 :
    sms3_00_evBoxOk 12 ⟨629, 645, 16, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_96 :
    sms3_00_evBoxOk 12 ⟨645, 661, 16, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_97 :
    sms3_00_evBoxOk 12 ⟨661, 677, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_98 :
    sms3_00_evBoxOk 12 ⟨677, 693, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_99 :
    sms3_00_evBoxOk 12 ⟨693, 709, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_100 :
    sms3_00_evBoxOk 12 ⟨709, 725, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_101 :
    sms3_00_evBoxOk 12 ⟨725, 741, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_102 :
    sms3_00_evBoxOk 12 ⟨1482, 1509, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_103 :
    sms3_00_evBoxOk 12 ⟨1509, 1536, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev12_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      12 48 1
      377 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      12 48 1
      13 1 (sms3_00_ev12_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_59 <|
  hr
private theorem sms3_00_ev12_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      12 48 1
      377 16 sms3_00_ev12_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev12_103 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem sms3_00_ev12_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      12 48 1
      13 1 sms3_00_ev12_boxes = true :=
  sms3_00_ev12_ok_s0 <|
  sms3_00_ev12_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
