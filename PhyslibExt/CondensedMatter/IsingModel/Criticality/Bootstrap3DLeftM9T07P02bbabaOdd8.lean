/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P02bbabaCore

/-!
# Mixed Odd Chunk 8 for `[0.516875,0.517]x[1.3965,1.396625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9t07p_02bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07p_02bbaba_od8_0 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨72, 73, 8, 39, 12, 3, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_1 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_2 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_3 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_4 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_5 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_6 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_7 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_8 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_9 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨157, 158, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_10 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_11 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_12 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_13 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨319, 320, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_14 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨320, 321, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_15 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨642, 643, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_16 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨643, 644, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_17 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨644, 645, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_18 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨645, 646, 64, 38, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_19 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨1292, 1293, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_20 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨1293, 1294, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_21 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨2588, 2589, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_22 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨2589, 2590, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_23 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨2590, 2591, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_24 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨2591, 2592, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_25 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨2592, 2593, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_26 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨2593, 2594, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_27 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨1297, 1298, 128, 38, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_28 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨1298, 1299, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_29 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨1299, 1300, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_30 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨650, 651, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_31 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨651, 652, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_32 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨652, 653, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_33 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨653, 654, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_34 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨327, 328, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_35 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨328, 329, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_36 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨329, 330, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_37 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨330, 331, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_38 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨331, 332, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_39 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨332, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_40 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨333, 335, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_41 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨335, 337, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_42 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨337, 339, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_43 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨339, 341, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_44 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨341, 343, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_45 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨343, 345, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_46 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨345, 347, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_47 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨347, 349, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_48 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨349, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_49 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨351, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_50 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨353, 355, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_51 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨355, 357, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_52 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨357, 361, 32, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_53 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨361, 365, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_54 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨365, 369, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_55 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨369, 373, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_56 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨373, 377, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_57 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨377, 381, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_58 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨381, 385, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_59 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨385, 389, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_60 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨389, 393, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_61 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨393, 397, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_62 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨397, 401, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_63 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨401, 405, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_64 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨405, 409, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_65 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨409, 413, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_66 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨413, 417, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_67 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨417, 421, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_68 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨421, 425, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_69 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨425, 429, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_70 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨429, 433, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_71 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨433, 437, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_72 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨437, 441, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_73 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨441, 445, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_74 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨445, 449, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_75 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨449, 457, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_76 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨457, 465, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_77 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨465, 473, 32, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_78 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨473, 481, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_79 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨481, 489, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_80 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨489, 497, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_81 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨497, 505, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_82 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨505, 513, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_83 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨513, 521, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_84 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨521, 529, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_85 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨529, 537, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_86 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨537, 545, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_87 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨545, 561, 32, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_88 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨561, 577, 32, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_89 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨577, 593, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_90 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨593, 609, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_91 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨609, 625, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_92 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨625, 641, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_93 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨641, 657, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_94 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨657, 673, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_95 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨673, 689, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_96 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨689, 705, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_97 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨705, 721, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_98 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨721, 737, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_99 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨737, 769, 32, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_100 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨769, 801, 32, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_101 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨801, 833, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_102 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨833, 865, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_103 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨865, 897, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_104 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨897, 929, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_105 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨929, 961, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_106 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨961, 993, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_107 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨993, 1025, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_108 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨1025, 1057, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_109 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨1057, 1089, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_110 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨1089, 1121, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_111 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨1121, 1153, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_112 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨1153, 1185, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_113 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨1185, 1249, 32, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_114 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨1249, 1313, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_115 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨1313, 1377, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_116 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨1377, 1441, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_117 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨2882, 2977, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_118 :
    m9t07p_02bbaba_odBoxOk 8
      ⟨2977, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbaba_pPos m9t07p_02bbaba_pNeg m9t07p_02bbaba_pPosCol m9t07p_02bbaba_pNegCol
      4135 4136 11172 11173 8000 8
      48 1
      389 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbaba_pPos m9t07p_02bbaba_pNeg m9t07p_02bbaba_pPosCol m9t07p_02bbaba_pNegCol
      4135 4136 11172 11173 8000 8
      48 1
      9 1 (m9t07p_02bbaba_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_59 <|
  hr
private theorem m9t07p_02bbaba_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbaba_pPos m9t07p_02bbaba_pNeg m9t07p_02bbaba_pPosCol m9t07p_02bbaba_pNegCol
      4135 4136 11172 11173 8000 8
      48 1
      389 32 m9t07p_02bbaba_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od8_118 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07p_02bbaba_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbaba_pPos m9t07p_02bbaba_pNeg m9t07p_02bbaba_pPosCol m9t07p_02bbaba_pNegCol
      4135 4136 11172 11173 8000 8
      48 1
      9 1 m9t07p_02bbaba_od8_boxes = true :=
  m9t07p_02bbaba_od8_ok_s0 <|
  m9t07p_02bbaba_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
