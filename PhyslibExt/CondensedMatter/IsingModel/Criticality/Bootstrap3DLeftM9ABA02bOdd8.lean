/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA02bCore

/-!
# Mixed Odd Chunk 8 for `[0.5155,0.516]x[1.375625,1.377188]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9aba_02b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aba_02b_od8_0 :
    m9aba_02b_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_1 :
    m9aba_02b_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_2 :
    m9aba_02b_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_3 :
    m9aba_02b_odBoxOk 8
      ⟨75, 76, 8, 39, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_4 :
    m9aba_02b_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_5 :
    m9aba_02b_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_6 :
    m9aba_02b_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_7 :
    m9aba_02b_odBoxOk 8
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_8 :
    m9aba_02b_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_9 :
    m9aba_02b_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_10 :
    m9aba_02b_odBoxOk 8
      ⟨316, 317, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_11 :
    m9aba_02b_odBoxOk 8
      ⟨317, 318, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_12 :
    m9aba_02b_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_13 :
    m9aba_02b_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_14 :
    m9aba_02b_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_15 :
    m9aba_02b_odBoxOk 8
      ⟨321, 322, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_16 :
    m9aba_02b_odBoxOk 8
      ⟨322, 323, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_17 :
    m9aba_02b_odBoxOk 8
      ⟨323, 324, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_18 :
    m9aba_02b_odBoxOk 8
      ⟨324, 325, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_19 :
    m9aba_02b_odBoxOk 8
      ⟨325, 326, 32, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_20 :
    m9aba_02b_odBoxOk 8
      ⟨326, 327, 32, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_21 :
    m9aba_02b_odBoxOk 8
      ⟨327, 328, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_22 :
    m9aba_02b_odBoxOk 8
      ⟨328, 329, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_23 :
    m9aba_02b_odBoxOk 8
      ⟨329, 330, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_24 :
    m9aba_02b_odBoxOk 8
      ⟨330, 331, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_25 :
    m9aba_02b_odBoxOk 8
      ⟨331, 332, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_26 :
    m9aba_02b_odBoxOk 8
      ⟨332, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_27 :
    m9aba_02b_odBoxOk 8
      ⟨333, 334, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_28 :
    m9aba_02b_odBoxOk 8
      ⟨334, 335, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_29 :
    m9aba_02b_odBoxOk 8
      ⟨335, 337, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_30 :
    m9aba_02b_odBoxOk 8
      ⟨337, 339, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_31 :
    m9aba_02b_odBoxOk 8
      ⟨339, 341, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_32 :
    m9aba_02b_odBoxOk 8
      ⟨341, 343, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_33 :
    m9aba_02b_odBoxOk 8
      ⟨343, 345, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_34 :
    m9aba_02b_odBoxOk 8
      ⟨345, 347, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_35 :
    m9aba_02b_odBoxOk 8
      ⟨347, 349, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_36 :
    m9aba_02b_odBoxOk 8
      ⟨349, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_37 :
    m9aba_02b_odBoxOk 8
      ⟨351, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_38 :
    m9aba_02b_odBoxOk 8
      ⟨353, 355, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_39 :
    m9aba_02b_odBoxOk 8
      ⟨355, 357, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_40 :
    m9aba_02b_odBoxOk 8
      ⟨357, 361, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_41 :
    m9aba_02b_odBoxOk 8
      ⟨361, 365, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_42 :
    m9aba_02b_odBoxOk 8
      ⟨365, 369, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_43 :
    m9aba_02b_odBoxOk 8
      ⟨369, 373, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_44 :
    m9aba_02b_odBoxOk 8
      ⟨373, 377, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_45 :
    m9aba_02b_odBoxOk 8
      ⟨377, 381, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_46 :
    m9aba_02b_odBoxOk 8
      ⟨381, 385, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_47 :
    m9aba_02b_odBoxOk 8
      ⟨385, 389, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_48 :
    m9aba_02b_odBoxOk 8
      ⟨389, 393, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_49 :
    m9aba_02b_odBoxOk 8
      ⟨393, 397, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_50 :
    m9aba_02b_odBoxOk 8
      ⟨397, 401, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_51 :
    m9aba_02b_odBoxOk 8
      ⟨401, 405, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_52 :
    m9aba_02b_odBoxOk 8
      ⟨405, 409, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_53 :
    m9aba_02b_odBoxOk 8
      ⟨409, 413, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_54 :
    m9aba_02b_odBoxOk 8
      ⟨413, 417, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_55 :
    m9aba_02b_odBoxOk 8
      ⟨417, 421, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_56 :
    m9aba_02b_odBoxOk 8
      ⟨421, 425, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_57 :
    m9aba_02b_odBoxOk 8
      ⟨425, 429, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_58 :
    m9aba_02b_odBoxOk 8
      ⟨429, 437, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_59 :
    m9aba_02b_odBoxOk 8
      ⟨437, 445, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_60 :
    m9aba_02b_odBoxOk 8
      ⟨445, 453, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_61 :
    m9aba_02b_odBoxOk 8
      ⟨453, 461, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_62 :
    m9aba_02b_odBoxOk 8
      ⟨461, 469, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_63 :
    m9aba_02b_odBoxOk 8
      ⟨469, 477, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_64 :
    m9aba_02b_odBoxOk 8
      ⟨477, 485, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_65 :
    m9aba_02b_odBoxOk 8
      ⟨485, 493, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_66 :
    m9aba_02b_odBoxOk 8
      ⟨493, 501, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_67 :
    m9aba_02b_odBoxOk 8
      ⟨501, 509, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_68 :
    m9aba_02b_odBoxOk 8
      ⟨509, 517, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_69 :
    m9aba_02b_odBoxOk 8
      ⟨517, 525, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_70 :
    m9aba_02b_odBoxOk 8
      ⟨525, 533, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_71 :
    m9aba_02b_odBoxOk 8
      ⟨533, 541, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_72 :
    m9aba_02b_odBoxOk 8
      ⟨541, 549, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_73 :
    m9aba_02b_odBoxOk 8
      ⟨549, 557, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_74 :
    m9aba_02b_odBoxOk 8
      ⟨557, 565, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_75 :
    m9aba_02b_odBoxOk 8
      ⟨565, 581, 32, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_76 :
    m9aba_02b_odBoxOk 8
      ⟨581, 597, 32, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_77 :
    m9aba_02b_odBoxOk 8
      ⟨597, 613, 32, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_78 :
    m9aba_02b_odBoxOk 8
      ⟨613, 629, 32, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_79 :
    m9aba_02b_odBoxOk 8
      ⟨629, 645, 32, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_80 :
    m9aba_02b_odBoxOk 8
      ⟨645, 661, 32, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_81 :
    m9aba_02b_odBoxOk 8
      ⟨661, 677, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_82 :
    m9aba_02b_odBoxOk 8
      ⟨677, 693, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_83 :
    m9aba_02b_odBoxOk 8
      ⟨693, 709, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_84 :
    m9aba_02b_odBoxOk 8
      ⟨709, 725, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_85 :
    m9aba_02b_odBoxOk 8
      ⟨725, 741, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_86 :
    m9aba_02b_odBoxOk 8
      ⟨741, 757, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_87 :
    m9aba_02b_odBoxOk 8
      ⟨757, 773, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_88 :
    m9aba_02b_odBoxOk 8
      ⟨773, 789, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_89 :
    m9aba_02b_odBoxOk 8
      ⟨789, 805, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_90 :
    m9aba_02b_odBoxOk 8
      ⟨805, 821, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_91 :
    m9aba_02b_odBoxOk 8
      ⟨821, 853, 32, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_92 :
    m9aba_02b_odBoxOk 8
      ⟨853, 885, 32, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_93 :
    m9aba_02b_odBoxOk 8
      ⟨885, 917, 32, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_94 :
    m9aba_02b_odBoxOk 8
      ⟨917, 949, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_95 :
    m9aba_02b_odBoxOk 8
      ⟨949, 981, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_96 :
    m9aba_02b_odBoxOk 8
      ⟨981, 1013, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_97 :
    m9aba_02b_odBoxOk 8
      ⟨1013, 1045, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_98 :
    m9aba_02b_odBoxOk 8
      ⟨1045, 1077, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_99 :
    m9aba_02b_odBoxOk 8
      ⟨1077, 1109, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_100 :
    m9aba_02b_odBoxOk 8
      ⟨1109, 1141, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_101 :
    m9aba_02b_odBoxOk 8
      ⟨1141, 1173, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_102 :
    m9aba_02b_odBoxOk 8
      ⟨1173, 1205, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_103 :
    m9aba_02b_odBoxOk 8
      ⟨1205, 1237, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_104 :
    m9aba_02b_odBoxOk 8
      ⟨1237, 1269, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_105 :
    m9aba_02b_odBoxOk 8
      ⟨1269, 1301, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_106 :
    m9aba_02b_odBoxOk 8
      ⟨1301, 1333, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_107 :
    m9aba_02b_odBoxOk 8
      ⟨1333, 1397, 32, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_108 :
    m9aba_02b_odBoxOk 8
      ⟨1397, 1461, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_109 :
    m9aba_02b_odBoxOk 8
      ⟨2922, 2997, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_110 :
    m9aba_02b_odBoxOk 8
      ⟨2997, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_02b_pPos m9aba_02b_pNeg m9aba_02b_pPosCol m9aba_02b_pNegCol
      8248 8256 22010 22035 16000 8
      48 1
      445 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_02b_pPos m9aba_02b_pNeg m9aba_02b_pPosCol m9aba_02b_pNegCol
      8248 8256 22010 22035 16000 8
      48 1
      9 1 (m9aba_02b_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_59 <|
  hr
private theorem m9aba_02b_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_02b_pPos m9aba_02b_pNeg m9aba_02b_pPosCol m9aba_02b_pNegCol
      8248 8256 22010 22035 16000 8
      48 1
      445 32 m9aba_02b_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od8_110 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aba_02b_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_02b_pPos m9aba_02b_pNeg m9aba_02b_pPosCol m9aba_02b_pNegCol
      8248 8256 22010 22035 16000 8
      48 1
      9 1 m9aba_02b_od8_boxes = true :=
  m9aba_02b_od8_ok_s0 <|
  m9aba_02b_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
