/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9SeamBB00aCore

/-!
# Mixed Odd Chunk 8 for `[0.516,0.5165]x[1.3725,1.3735]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9sbb_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sbb_00a_od8_0 :
    m9sbb_00a_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_1 :
    m9sbb_00a_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_2 :
    m9sbb_00a_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_3 :
    m9sbb_00a_odBoxOk 8
      ⟨150, 151, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_4 :
    m9sbb_00a_odBoxOk 8
      ⟨151, 152, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_5 :
    m9sbb_00a_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_6 :
    m9sbb_00a_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_7 :
    m9sbb_00a_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_8 :
    m9sbb_00a_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_9 :
    m9sbb_00a_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_10 :
    m9sbb_00a_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_11 :
    m9sbb_00a_odBoxOk 8
      ⟨316, 317, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_12 :
    m9sbb_00a_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_13 :
    m9sbb_00a_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_14 :
    m9sbb_00a_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_15 :
    m9sbb_00a_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_16 :
    m9sbb_00a_odBoxOk 8
      ⟨321, 322, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_17 :
    m9sbb_00a_odBoxOk 8
      ⟨322, 323, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_18 :
    m9sbb_00a_odBoxOk 8
      ⟨646, 647, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_19 :
    m9sbb_00a_odBoxOk 8
      ⟨647, 648, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_20 :
    m9sbb_00a_odBoxOk 8
      ⟨648, 649, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_21 :
    m9sbb_00a_odBoxOk 8
      ⟨649, 650, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_22 :
    m9sbb_00a_odBoxOk 8
      ⟨650, 651, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_23 :
    m9sbb_00a_odBoxOk 8
      ⟨651, 652, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_24 :
    m9sbb_00a_odBoxOk 8
      ⟨652, 653, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_25 :
    m9sbb_00a_odBoxOk 8
      ⟨653, 654, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_26 :
    m9sbb_00a_odBoxOk 8
      ⟨654, 655, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_27 :
    m9sbb_00a_odBoxOk 8
      ⟨655, 656, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_28 :
    m9sbb_00a_odBoxOk 8
      ⟨656, 657, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_29 :
    m9sbb_00a_odBoxOk 8
      ⟨657, 658, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_30 :
    m9sbb_00a_odBoxOk 8
      ⟨329, 330, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_31 :
    m9sbb_00a_odBoxOk 8
      ⟨330, 331, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_32 :
    m9sbb_00a_odBoxOk 8
      ⟨331, 332, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_33 :
    m9sbb_00a_odBoxOk 8
      ⟨332, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_34 :
    m9sbb_00a_odBoxOk 8
      ⟨333, 334, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_35 :
    m9sbb_00a_odBoxOk 8
      ⟨334, 335, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_36 :
    m9sbb_00a_odBoxOk 8
      ⟨335, 336, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_37 :
    m9sbb_00a_odBoxOk 8
      ⟨336, 337, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_38 :
    m9sbb_00a_odBoxOk 8
      ⟨337, 339, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_39 :
    m9sbb_00a_odBoxOk 8
      ⟨339, 341, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_40 :
    m9sbb_00a_odBoxOk 8
      ⟨341, 343, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_41 :
    m9sbb_00a_odBoxOk 8
      ⟨343, 345, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_42 :
    m9sbb_00a_odBoxOk 8
      ⟨345, 347, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_43 :
    m9sbb_00a_odBoxOk 8
      ⟨347, 349, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_44 :
    m9sbb_00a_odBoxOk 8
      ⟨349, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_45 :
    m9sbb_00a_odBoxOk 8
      ⟨351, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_46 :
    m9sbb_00a_odBoxOk 8
      ⟨353, 355, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_47 :
    m9sbb_00a_odBoxOk 8
      ⟨355, 357, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_48 :
    m9sbb_00a_odBoxOk 8
      ⟨357, 359, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_49 :
    m9sbb_00a_odBoxOk 8
      ⟨359, 361, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_50 :
    m9sbb_00a_odBoxOk 8
      ⟨361, 365, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_51 :
    m9sbb_00a_odBoxOk 8
      ⟨365, 369, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_52 :
    m9sbb_00a_odBoxOk 8
      ⟨369, 373, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_53 :
    m9sbb_00a_odBoxOk 8
      ⟨373, 377, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_54 :
    m9sbb_00a_odBoxOk 8
      ⟨377, 381, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_55 :
    m9sbb_00a_odBoxOk 8
      ⟨381, 385, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_56 :
    m9sbb_00a_odBoxOk 8
      ⟨385, 389, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_57 :
    m9sbb_00a_odBoxOk 8
      ⟨389, 393, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_58 :
    m9sbb_00a_odBoxOk 8
      ⟨393, 397, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_59 :
    m9sbb_00a_odBoxOk 8
      ⟨397, 401, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_60 :
    m9sbb_00a_odBoxOk 8
      ⟨401, 405, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_61 :
    m9sbb_00a_odBoxOk 8
      ⟨405, 409, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_62 :
    m9sbb_00a_odBoxOk 8
      ⟨409, 413, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_63 :
    m9sbb_00a_odBoxOk 8
      ⟨413, 417, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_64 :
    m9sbb_00a_odBoxOk 8
      ⟨417, 421, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_65 :
    m9sbb_00a_odBoxOk 8
      ⟨421, 425, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_66 :
    m9sbb_00a_odBoxOk 8
      ⟨425, 429, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_67 :
    m9sbb_00a_odBoxOk 8
      ⟨429, 433, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_68 :
    m9sbb_00a_odBoxOk 8
      ⟨433, 437, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_69 :
    m9sbb_00a_odBoxOk 8
      ⟨437, 445, 32, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_70 :
    m9sbb_00a_odBoxOk 8
      ⟨445, 453, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_71 :
    m9sbb_00a_odBoxOk 8
      ⟨453, 461, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_72 :
    m9sbb_00a_odBoxOk 8
      ⟨461, 469, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_73 :
    m9sbb_00a_odBoxOk 8
      ⟨469, 477, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_74 :
    m9sbb_00a_odBoxOk 8
      ⟨477, 485, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_75 :
    m9sbb_00a_odBoxOk 8
      ⟨485, 493, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_76 :
    m9sbb_00a_odBoxOk 8
      ⟨493, 501, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_77 :
    m9sbb_00a_odBoxOk 8
      ⟨501, 509, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_78 :
    m9sbb_00a_odBoxOk 8
      ⟨509, 517, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_79 :
    m9sbb_00a_odBoxOk 8
      ⟨517, 525, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_80 :
    m9sbb_00a_odBoxOk 8
      ⟨525, 533, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_81 :
    m9sbb_00a_odBoxOk 8
      ⟨533, 541, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_82 :
    m9sbb_00a_odBoxOk 8
      ⟨541, 549, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_83 :
    m9sbb_00a_odBoxOk 8
      ⟨549, 557, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_84 :
    m9sbb_00a_odBoxOk 8
      ⟨557, 565, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_85 :
    m9sbb_00a_odBoxOk 8
      ⟨565, 573, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_86 :
    m9sbb_00a_odBoxOk 8
      ⟨573, 581, 32, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_87 :
    m9sbb_00a_odBoxOk 8
      ⟨581, 589, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_88 :
    m9sbb_00a_odBoxOk 8
      ⟨589, 605, 32, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_89 :
    m9sbb_00a_odBoxOk 8
      ⟨605, 621, 32, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_90 :
    m9sbb_00a_odBoxOk 8
      ⟨621, 637, 32, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_91 :
    m9sbb_00a_odBoxOk 8
      ⟨637, 653, 32, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_92 :
    m9sbb_00a_odBoxOk 8
      ⟨653, 669, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_93 :
    m9sbb_00a_odBoxOk 8
      ⟨669, 685, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_94 :
    m9sbb_00a_odBoxOk 8
      ⟨685, 701, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_95 :
    m9sbb_00a_odBoxOk 8
      ⟨701, 717, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_96 :
    m9sbb_00a_odBoxOk 8
      ⟨717, 733, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_97 :
    m9sbb_00a_odBoxOk 8
      ⟨733, 749, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_98 :
    m9sbb_00a_odBoxOk 8
      ⟨749, 765, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_99 :
    m9sbb_00a_odBoxOk 8
      ⟨765, 781, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_100 :
    m9sbb_00a_odBoxOk 8
      ⟨781, 797, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_101 :
    m9sbb_00a_odBoxOk 8
      ⟨797, 813, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_102 :
    m9sbb_00a_odBoxOk 8
      ⟨813, 829, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_103 :
    m9sbb_00a_odBoxOk 8
      ⟨829, 845, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_104 :
    m9sbb_00a_odBoxOk 8
      ⟨845, 861, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_105 :
    m9sbb_00a_odBoxOk 8
      ⟨861, 893, 32, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_106 :
    m9sbb_00a_odBoxOk 8
      ⟨893, 925, 32, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_107 :
    m9sbb_00a_odBoxOk 8
      ⟨925, 957, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_108 :
    m9sbb_00a_odBoxOk 8
      ⟨957, 989, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_109 :
    m9sbb_00a_odBoxOk 8
      ⟨989, 1021, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_110 :
    m9sbb_00a_odBoxOk 8
      ⟨1021, 1053, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_111 :
    m9sbb_00a_odBoxOk 8
      ⟨1053, 1085, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_112 :
    m9sbb_00a_odBoxOk 8
      ⟨1085, 1117, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_113 :
    m9sbb_00a_odBoxOk 8
      ⟨1117, 1149, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_114 :
    m9sbb_00a_odBoxOk 8
      ⟨1149, 1181, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_115 :
    m9sbb_00a_odBoxOk 8
      ⟨1181, 1213, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_116 :
    m9sbb_00a_odBoxOk 8
      ⟨1213, 1245, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_117 :
    m9sbb_00a_odBoxOk 8
      ⟨1245, 1277, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_118 :
    m9sbb_00a_odBoxOk 8
      ⟨1277, 1309, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_119 :
    m9sbb_00a_odBoxOk 8
      ⟨1309, 1341, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_120 :
    m9sbb_00a_odBoxOk 8
      ⟨1341, 1373, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_121 :
    m9sbb_00a_odBoxOk 8
      ⟨1373, 1405, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_122 :
    m9sbb_00a_odBoxOk 8
      ⟨1405, 1469, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_123 :
    m9sbb_00a_odBoxOk 8
      ⟨1469, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00a_pPos m9sbb_00a_pNeg m9sbb_00a_pPosCol m9sbb_00a_pNegCol
      1032 1033 2745 2747 2000 8
      48 1
      401 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00a_pPos m9sbb_00a_pNeg m9sbb_00a_pPosCol m9sbb_00a_pNegCol
      1032 1033 2745 2747 2000 8
      48 1
      9 1 (m9sbb_00a_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_59 <|
  hr
private theorem m9sbb_00a_od8_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00a_pPos m9sbb_00a_pNeg m9sbb_00a_pPosCol m9sbb_00a_pNegCol
      1032 1033 2745 2747 2000 8
      48 1
      1341 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00a_pPos m9sbb_00a_pNeg m9sbb_00a_pPosCol m9sbb_00a_pNegCol
      1032 1033 2745 2747 2000 8
      48 1
      401 32 (m9sbb_00a_od8_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_119 <|
  hr
private theorem m9sbb_00a_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00a_pPos m9sbb_00a_pNeg m9sbb_00a_pPosCol m9sbb_00a_pNegCol
      1032 1033 2745 2747 2000 8
      48 1
      1341 32 m9sbb_00a_od8_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od8_123 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9sbb_00a_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00a_pPos m9sbb_00a_pNeg m9sbb_00a_pPosCol m9sbb_00a_pNegCol
      1032 1033 2745 2747 2000 8
      48 1
      9 1 m9sbb_00a_od8_boxes = true :=
  m9sbb_00a_od8_ok_s0 <|
  m9sbb_00a_od8_ok_s1 <|
  m9sbb_00a_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
