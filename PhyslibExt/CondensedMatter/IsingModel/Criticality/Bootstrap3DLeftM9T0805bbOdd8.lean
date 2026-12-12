/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0805bbCore

/-!
# Mixed Odd Chunk 8 for `[0.51675,0.517]x[1.3985,1.399]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9t08_05bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_05bb_od8_0 :
    m9t08_05bb_odBoxOk 8
      ⟨72, 73, 8, 51, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_1 :
    m9t08_05bb_odBoxOk 8
      ⟨73, 74, 8, 51, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_2 :
    m9t08_05bb_odBoxOk 8
      ⟨74, 75, 8, 51, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_3 :
    m9t08_05bb_odBoxOk 8
      ⟨150, 151, 16, 51, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_4 :
    m9t08_05bb_odBoxOk 8
      ⟨151, 152, 16, 51, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_5 :
    m9t08_05bb_odBoxOk 8
      ⟨152, 153, 16, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_6 :
    m9t08_05bb_odBoxOk 8
      ⟨153, 154, 16, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_7 :
    m9t08_05bb_odBoxOk 8
      ⟨154, 155, 16, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_8 :
    m9t08_05bb_odBoxOk 8
      ⟨310, 311, 32, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_9 :
    m9t08_05bb_odBoxOk 8
      ⟨311, 312, 32, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_10 :
    m9t08_05bb_odBoxOk 8
      ⟨312, 313, 32, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_11 :
    m9t08_05bb_odBoxOk 8
      ⟨313, 314, 32, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_12 :
    m9t08_05bb_odBoxOk 8
      ⟨314, 315, 32, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_13 :
    m9t08_05bb_odBoxOk 8
      ⟨315, 316, 32, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_14 :
    m9t08_05bb_odBoxOk 8
      ⟨316, 317, 32, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_15 :
    m9t08_05bb_odBoxOk 8
      ⟨317, 318, 32, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_16 :
    m9t08_05bb_odBoxOk 8
      ⟨318, 319, 32, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_17 :
    m9t08_05bb_odBoxOk 8
      ⟨638, 639, 64, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_18 :
    m9t08_05bb_odBoxOk 8
      ⟨639, 640, 64, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_19 :
    m9t08_05bb_odBoxOk 8
      ⟨640, 641, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_20 :
    m9t08_05bb_odBoxOk 8
      ⟨641, 642, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_21 :
    m9t08_05bb_odBoxOk 8
      ⟨642, 643, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_22 :
    m9t08_05bb_odBoxOk 8
      ⟨643, 644, 64, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_23 :
    m9t08_05bb_odBoxOk 8
      ⟨644, 645, 64, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_24 :
    m9t08_05bb_odBoxOk 8
      ⟨645, 646, 64, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_25 :
    m9t08_05bb_odBoxOk 8
      ⟨1292, 1293, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_26 :
    m9t08_05bb_odBoxOk 8
      ⟨1293, 1294, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_27 :
    m9t08_05bb_odBoxOk 8
      ⟨1294, 1295, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_28 :
    m9t08_05bb_odBoxOk 8
      ⟨1295, 1296, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_29 :
    m9t08_05bb_odBoxOk 8
      ⟨1296, 1297, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_30 :
    m9t08_05bb_odBoxOk 8
      ⟨1297, 1298, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_31 :
    m9t08_05bb_odBoxOk 8
      ⟨649, 650, 64, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_32 :
    m9t08_05bb_odBoxOk 8
      ⟨650, 651, 64, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_33 :
    m9t08_05bb_odBoxOk 8
      ⟨651, 652, 64, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_34 :
    m9t08_05bb_odBoxOk 8
      ⟨652, 653, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_35 :
    m9t08_05bb_odBoxOk 8
      ⟨653, 654, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_36 :
    m9t08_05bb_odBoxOk 8
      ⟨654, 655, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_37 :
    m9t08_05bb_odBoxOk 8
      ⟨655, 656, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_38 :
    m9t08_05bb_odBoxOk 8
      ⟨656, 657, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_39 :
    m9t08_05bb_odBoxOk 8
      ⟨657, 658, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_40 :
    m9t08_05bb_odBoxOk 8
      ⟨329, 330, 32, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_41 :
    m9t08_05bb_odBoxOk 8
      ⟨330, 331, 32, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_42 :
    m9t08_05bb_odBoxOk 8
      ⟨331, 332, 32, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_43 :
    m9t08_05bb_odBoxOk 8
      ⟨332, 333, 32, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_44 :
    m9t08_05bb_odBoxOk 8
      ⟨333, 334, 32, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_45 :
    m9t08_05bb_odBoxOk 8
      ⟨334, 335, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_46 :
    m9t08_05bb_odBoxOk 8
      ⟨335, 336, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_47 :
    m9t08_05bb_odBoxOk 8
      ⟨336, 337, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_48 :
    m9t08_05bb_odBoxOk 8
      ⟨337, 338, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_49 :
    m9t08_05bb_odBoxOk 8
      ⟨338, 339, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_50 :
    m9t08_05bb_odBoxOk 8
      ⟨339, 340, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_51 :
    m9t08_05bb_odBoxOk 8
      ⟨340, 341, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_52 :
    m9t08_05bb_odBoxOk 8
      ⟨341, 343, 32, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_53 :
    m9t08_05bb_odBoxOk 8
      ⟨343, 345, 32, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_54 :
    m9t08_05bb_odBoxOk 8
      ⟨345, 347, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_55 :
    m9t08_05bb_odBoxOk 8
      ⟨347, 349, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_56 :
    m9t08_05bb_odBoxOk 8
      ⟨349, 351, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_57 :
    m9t08_05bb_odBoxOk 8
      ⟨351, 353, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_58 :
    m9t08_05bb_odBoxOk 8
      ⟨353, 355, 32, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_59 :
    m9t08_05bb_odBoxOk 8
      ⟨355, 357, 32, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_60 :
    m9t08_05bb_odBoxOk 8
      ⟨357, 359, 32, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_61 :
    m9t08_05bb_odBoxOk 8
      ⟨359, 361, 32, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_62 :
    m9t08_05bb_odBoxOk 8
      ⟨361, 363, 32, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_63 :
    m9t08_05bb_odBoxOk 8
      ⟨363, 365, 32, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_64 :
    m9t08_05bb_odBoxOk 8
      ⟨365, 367, 32, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_65 :
    m9t08_05bb_odBoxOk 8
      ⟨367, 369, 32, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_66 :
    m9t08_05bb_odBoxOk 8
      ⟨369, 371, 32, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_67 :
    m9t08_05bb_odBoxOk 8
      ⟨371, 373, 32, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_68 :
    m9t08_05bb_odBoxOk 8
      ⟨373, 375, 32, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_69 :
    m9t08_05bb_odBoxOk 8
      ⟨375, 377, 32, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_70 :
    m9t08_05bb_odBoxOk 8
      ⟨377, 379, 32, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_71 :
    m9t08_05bb_odBoxOk 8
      ⟨379, 381, 32, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_72 :
    m9t08_05bb_odBoxOk 8
      ⟨381, 383, 32, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_73 :
    m9t08_05bb_odBoxOk 8
      ⟨383, 385, 32, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_74 :
    m9t08_05bb_odBoxOk 8
      ⟨385, 389, 32, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_75 :
    m9t08_05bb_odBoxOk 8
      ⟨389, 393, 32, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_76 :
    m9t08_05bb_odBoxOk 8
      ⟨393, 397, 32, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_77 :
    m9t08_05bb_odBoxOk 8
      ⟨397, 401, 32, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_78 :
    m9t08_05bb_odBoxOk 8
      ⟨401, 405, 32, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_79 :
    m9t08_05bb_odBoxOk 8
      ⟨405, 409, 32, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_80 :
    m9t08_05bb_odBoxOk 8
      ⟨409, 413, 32, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_81 :
    m9t08_05bb_odBoxOk 8
      ⟨413, 417, 32, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_82 :
    m9t08_05bb_odBoxOk 8
      ⟨417, 421, 32, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_83 :
    m9t08_05bb_odBoxOk 8
      ⟨421, 425, 32, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_84 :
    m9t08_05bb_odBoxOk 8
      ⟨425, 429, 32, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_85 :
    m9t08_05bb_odBoxOk 8
      ⟨429, 433, 32, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_86 :
    m9t08_05bb_odBoxOk 8
      ⟨433, 437, 32, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_87 :
    m9t08_05bb_odBoxOk 8
      ⟨437, 441, 32, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_88 :
    m9t08_05bb_odBoxOk 8
      ⟨441, 445, 32, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_89 :
    m9t08_05bb_odBoxOk 8
      ⟨445, 449, 32, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_90 :
    m9t08_05bb_odBoxOk 8
      ⟨449, 453, 32, 46, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_91 :
    m9t08_05bb_odBoxOk 8
      ⟨453, 461, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_92 :
    m9t08_05bb_odBoxOk 8
      ⟨461, 469, 32, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_93 :
    m9t08_05bb_odBoxOk 8
      ⟨469, 477, 32, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_94 :
    m9t08_05bb_odBoxOk 8
      ⟨477, 485, 32, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_95 :
    m9t08_05bb_odBoxOk 8
      ⟨485, 493, 32, 45, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_96 :
    m9t08_05bb_odBoxOk 8
      ⟨493, 501, 32, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_97 :
    m9t08_05bb_odBoxOk 8
      ⟨501, 509, 32, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_98 :
    m9t08_05bb_odBoxOk 8
      ⟨509, 517, 32, 45, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_99 :
    m9t08_05bb_odBoxOk 8
      ⟨517, 525, 32, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_100 :
    m9t08_05bb_odBoxOk 8
      ⟨525, 533, 32, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_101 :
    m9t08_05bb_odBoxOk 8
      ⟨533, 541, 32, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_102 :
    m9t08_05bb_odBoxOk 8
      ⟨541, 549, 32, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_103 :
    m9t08_05bb_odBoxOk 8
      ⟨549, 557, 32, 43, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_104 :
    m9t08_05bb_odBoxOk 8
      ⟨557, 565, 32, 43, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_105 :
    m9t08_05bb_odBoxOk 8
      ⟨565, 581, 32, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_106 :
    m9t08_05bb_odBoxOk 8
      ⟨581, 597, 32, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_107 :
    m9t08_05bb_odBoxOk 8
      ⟨597, 613, 32, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_108 :
    m9t08_05bb_odBoxOk 8
      ⟨613, 629, 32, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_109 :
    m9t08_05bb_odBoxOk 8
      ⟨629, 645, 32, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_110 :
    m9t08_05bb_odBoxOk 8
      ⟨645, 661, 32, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_111 :
    m9t08_05bb_odBoxOk 8
      ⟨661, 677, 32, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_112 :
    m9t08_05bb_odBoxOk 8
      ⟨677, 693, 32, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_113 :
    m9t08_05bb_odBoxOk 8
      ⟨693, 709, 32, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_114 :
    m9t08_05bb_odBoxOk 8
      ⟨709, 725, 32, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_115 :
    m9t08_05bb_odBoxOk 8
      ⟨725, 741, 32, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_116 :
    m9t08_05bb_odBoxOk 8
      ⟨741, 757, 32, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_117 :
    m9t08_05bb_odBoxOk 8
      ⟨757, 773, 32, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_118 :
    m9t08_05bb_odBoxOk 8
      ⟨773, 789, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_119 :
    m9t08_05bb_odBoxOk 8
      ⟨789, 805, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_120 :
    m9t08_05bb_odBoxOk 8
      ⟨805, 837, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_121 :
    m9t08_05bb_odBoxOk 8
      ⟨837, 869, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_122 :
    m9t08_05bb_odBoxOk 8
      ⟨869, 901, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_123 :
    m9t08_05bb_odBoxOk 8
      ⟨901, 933, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_124 :
    m9t08_05bb_odBoxOk 8
      ⟨933, 965, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_125 :
    m9t08_05bb_odBoxOk 8
      ⟨965, 997, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_126 :
    m9t08_05bb_odBoxOk 8
      ⟨997, 1029, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_127 :
    m9t08_05bb_odBoxOk 8
      ⟨1029, 1061, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_128 :
    m9t08_05bb_odBoxOk 8
      ⟨1061, 1093, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_129 :
    m9t08_05bb_odBoxOk 8
      ⟨1093, 1125, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_130 :
    m9t08_05bb_odBoxOk 8
      ⟨1125, 1157, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_131 :
    m9t08_05bb_odBoxOk 8
      ⟨1157, 1189, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_132 :
    m9t08_05bb_odBoxOk 8
      ⟨1189, 1221, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_133 :
    m9t08_05bb_odBoxOk 8
      ⟨1221, 1253, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_134 :
    m9t08_05bb_odBoxOk 8
      ⟨1253, 1285, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_135 :
    m9t08_05bb_odBoxOk 8
      ⟨1285, 1317, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_136 :
    m9t08_05bb_odBoxOk 8
      ⟨1317, 1349, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_137 :
    m9t08_05bb_odBoxOk 8
      ⟨1349, 1413, 32, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_138 :
    m9t08_05bb_odBoxOk 8
      ⟨1413, 1477, 32, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_139 :
    m9t08_05bb_odBoxOk 8
      ⟨1477, 1541, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_140 :
    m9t08_05bb_odBoxOk 8
      ⟨1541, 1605, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_141 :
    m9t08_05bb_odBoxOk 8
      ⟨1605, 1669, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_142 :
    m9t08_05bb_odBoxOk 8
      ⟨1669, 1733, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_143 :
    m9t08_05bb_odBoxOk 8
      ⟨1733, 1797, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_144 :
    m9t08_05bb_odBoxOk 8
      ⟨3594, 3717, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_145 :
    m9t08_05bb_odBoxOk 8
      ⟨3717, 3840, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_pPos m9t08_05bb_pNeg m9t08_05bb_pPosCol m9t08_05bb_pNegCol
      2067 2068 5594 5596 4000 8
      60 1
      357 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_pPos m9t08_05bb_pNeg m9t08_05bb_pPosCol m9t08_05bb_pNegCol
      2067 2068 5594 5596 4000 8
      60 1
      9 1 (m9t08_05bb_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_59 <|
  hr
private theorem m9t08_05bb_od8_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_pPos m9t08_05bb_pNeg m9t08_05bb_pPosCol m9t08_05bb_pNegCol
      2067 2068 5594 5596 4000 8
      60 1
      805 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_pPos m9t08_05bb_pNeg m9t08_05bb_pPosCol m9t08_05bb_pNegCol
      2067 2068 5594 5596 4000 8
      60 1
      357 32 (m9t08_05bb_od8_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_119 <|
  hr
private theorem m9t08_05bb_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_pPos m9t08_05bb_pNeg m9t08_05bb_pPosCol m9t08_05bb_pNegCol
      2067 2068 5594 5596 4000 8
      60 1
      805 32 m9t08_05bb_od8_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od8_145 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t08_05bb_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_pPos m9t08_05bb_pNeg m9t08_05bb_pPosCol m9t08_05bb_pNegCol
      2067 2068 5594 5596 4000 8
      60 1
      9 1 m9t08_05bb_od8_boxes = true :=
  m9t08_05bb_od8_ok_s0 <|
  m9t08_05bb_od8_ok_s1 <|
  m9t08_05bb_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
