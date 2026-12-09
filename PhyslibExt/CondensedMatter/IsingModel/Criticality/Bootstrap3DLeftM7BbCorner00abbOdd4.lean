/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner00abbCore

/-!
# Mixed Odd Chunk 4 for `[0.51425,0.515]x[1.354688,1.355625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m7bbco_00abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbco_00abb_od4_0 :
    m7bbco_00abb_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_1 :
    m7bbco_00abb_odBoxOk 4
      ⟨41, 42, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_2 :
    m7bbco_00abb_odBoxOk 4
      ⟨42, 43, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_3 :
    m7bbco_00abb_odBoxOk 4
      ⟨43, 44, 8, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_4 :
    m7bbco_00abb_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_5 :
    m7bbco_00abb_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_6 :
    m7bbco_00abb_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_7 :
    m7bbco_00abb_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_8 :
    m7bbco_00abb_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_9 :
    m7bbco_00abb_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_10 :
    m7bbco_00abb_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_11 :
    m7bbco_00abb_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_12 :
    m7bbco_00abb_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_13 :
    m7bbco_00abb_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_14 :
    m7bbco_00abb_odBoxOk 4
      ⟨191, 192, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_15 :
    m7bbco_00abb_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_16 :
    m7bbco_00abb_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_17 :
    m7bbco_00abb_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_18 :
    m7bbco_00abb_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_19 :
    m7bbco_00abb_odBoxOk 4
      ⟨776, 777, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_20 :
    m7bbco_00abb_odBoxOk 4
      ⟨777, 778, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_21 :
    m7bbco_00abb_odBoxOk 4
      ⟨778, 779, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_22 :
    m7bbco_00abb_odBoxOk 4
      ⟨779, 780, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_23 :
    m7bbco_00abb_odBoxOk 4
      ⟨780, 781, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_24 :
    m7bbco_00abb_odBoxOk 4
      ⟨781, 782, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_25 :
    m7bbco_00abb_odBoxOk 4
      ⟨391, 392, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_26 :
    m7bbco_00abb_odBoxOk 4
      ⟨392, 393, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_27 :
    m7bbco_00abb_odBoxOk 4
      ⟨393, 394, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_28 :
    m7bbco_00abb_odBoxOk 4
      ⟨394, 395, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_29 :
    m7bbco_00abb_odBoxOk 4
      ⟨395, 397, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_30 :
    m7bbco_00abb_odBoxOk 4
      ⟨397, 399, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_31 :
    m7bbco_00abb_odBoxOk 4
      ⟨399, 401, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_32 :
    m7bbco_00abb_odBoxOk 4
      ⟨401, 403, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_33 :
    m7bbco_00abb_odBoxOk 4
      ⟨403, 405, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_34 :
    m7bbco_00abb_odBoxOk 4
      ⟨405, 409, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_35 :
    m7bbco_00abb_odBoxOk 4
      ⟨409, 413, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_36 :
    m7bbco_00abb_odBoxOk 4
      ⟨413, 417, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_37 :
    m7bbco_00abb_odBoxOk 4
      ⟨417, 421, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_38 :
    m7bbco_00abb_odBoxOk 4
      ⟨421, 425, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_39 :
    m7bbco_00abb_odBoxOk 4
      ⟨425, 429, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_40 :
    m7bbco_00abb_odBoxOk 4
      ⟨429, 433, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_41 :
    m7bbco_00abb_odBoxOk 4
      ⟨433, 437, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_42 :
    m7bbco_00abb_odBoxOk 4
      ⟨437, 445, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_43 :
    m7bbco_00abb_odBoxOk 4
      ⟨445, 453, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_44 :
    m7bbco_00abb_odBoxOk 4
      ⟨453, 461, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_45 :
    m7bbco_00abb_odBoxOk 4
      ⟨461, 469, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_46 :
    m7bbco_00abb_odBoxOk 4
      ⟨469, 477, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_47 :
    m7bbco_00abb_odBoxOk 4
      ⟨477, 485, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_48 :
    m7bbco_00abb_odBoxOk 4
      ⟨485, 493, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_49 :
    m7bbco_00abb_odBoxOk 4
      ⟨493, 501, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_50 :
    m7bbco_00abb_odBoxOk 4
      ⟨501, 509, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_51 :
    m7bbco_00abb_odBoxOk 4
      ⟨509, 517, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_52 :
    m7bbco_00abb_odBoxOk 4
      ⟨517, 525, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_53 :
    m7bbco_00abb_odBoxOk 4
      ⟨525, 533, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_54 :
    m7bbco_00abb_odBoxOk 4
      ⟨533, 541, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_55 :
    m7bbco_00abb_odBoxOk 4
      ⟨541, 549, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_56 :
    m7bbco_00abb_odBoxOk 4
      ⟨549, 557, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_57 :
    m7bbco_00abb_odBoxOk 4
      ⟨557, 565, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_58 :
    m7bbco_00abb_odBoxOk 4
      ⟨565, 573, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_59 :
    m7bbco_00abb_odBoxOk 4
      ⟨573, 581, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_60 :
    m7bbco_00abb_odBoxOk 4
      ⟨581, 589, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_61 :
    m7bbco_00abb_odBoxOk 4
      ⟨589, 597, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_62 :
    m7bbco_00abb_odBoxOk 4
      ⟨597, 605, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_63 :
    m7bbco_00abb_odBoxOk 4
      ⟨605, 613, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_64 :
    m7bbco_00abb_odBoxOk 4
      ⟨613, 621, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_65 :
    m7bbco_00abb_odBoxOk 4
      ⟨621, 629, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_66 :
    m7bbco_00abb_odBoxOk 4
      ⟨629, 637, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_67 :
    m7bbco_00abb_odBoxOk 4
      ⟨637, 645, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_68 :
    m7bbco_00abb_odBoxOk 4
      ⟨645, 653, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_69 :
    m7bbco_00abb_odBoxOk 4
      ⟨653, 661, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_70 :
    m7bbco_00abb_odBoxOk 4
      ⟨661, 669, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_71 :
    m7bbco_00abb_odBoxOk 4
      ⟨669, 677, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_72 :
    m7bbco_00abb_odBoxOk 4
      ⟨677, 685, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_73 :
    m7bbco_00abb_odBoxOk 4
      ⟨685, 693, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_74 :
    m7bbco_00abb_odBoxOk 4
      ⟨693, 701, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_75 :
    m7bbco_00abb_odBoxOk 4
      ⟨701, 709, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_76 :
    m7bbco_00abb_odBoxOk 4
      ⟨709, 717, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_77 :
    m7bbco_00abb_odBoxOk 4
      ⟨717, 725, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_78 :
    m7bbco_00abb_odBoxOk 4
      ⟨725, 733, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_79 :
    m7bbco_00abb_odBoxOk 4
      ⟨733, 741, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_80 :
    m7bbco_00abb_odBoxOk 4
      ⟨741, 757, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_81 :
    m7bbco_00abb_odBoxOk 4
      ⟨757, 773, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_82 :
    m7bbco_00abb_odBoxOk 4
      ⟨773, 789, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_83 :
    m7bbco_00abb_odBoxOk 4
      ⟨789, 805, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_84 :
    m7bbco_00abb_odBoxOk 4
      ⟨805, 821, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_85 :
    m7bbco_00abb_odBoxOk 4
      ⟨821, 837, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_86 :
    m7bbco_00abb_odBoxOk 4
      ⟨837, 853, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_87 :
    m7bbco_00abb_odBoxOk 4
      ⟨853, 869, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_88 :
    m7bbco_00abb_odBoxOk 4
      ⟨869, 885, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_89 :
    m7bbco_00abb_odBoxOk 4
      ⟨885, 901, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_90 :
    m7bbco_00abb_odBoxOk 4
      ⟨901, 917, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_91 :
    m7bbco_00abb_odBoxOk 4
      ⟨917, 949, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_92 :
    m7bbco_00abb_odBoxOk 4
      ⟨949, 981, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_93 :
    m7bbco_00abb_odBoxOk 4
      ⟨981, 1013, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_94 :
    m7bbco_00abb_odBoxOk 4
      ⟨1013, 1045, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_95 :
    m7bbco_00abb_odBoxOk 4
      ⟨1045, 1077, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_96 :
    m7bbco_00abb_odBoxOk 4
      ⟨1077, 1109, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_97 :
    m7bbco_00abb_odBoxOk 4
      ⟨1109, 1141, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_98 :
    m7bbco_00abb_odBoxOk 4
      ⟨1141, 1173, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_99 :
    m7bbco_00abb_odBoxOk 4
      ⟨1173, 1205, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_100 :
    m7bbco_00abb_odBoxOk 4
      ⟨1205, 1237, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_101 :
    m7bbco_00abb_odBoxOk 4
      ⟨1237, 1301, 64, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_102 :
    m7bbco_00abb_odBoxOk 4
      ⟨1301, 1365, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_103 :
    m7bbco_00abb_odBoxOk 4
      ⟨1365, 1429, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_104 :
    m7bbco_00abb_odBoxOk 4
      ⟨1429, 1493, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_105 :
    m7bbco_00abb_odBoxOk 4
      ⟨1493, 1557, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_106 :
    m7bbco_00abb_odBoxOk 4
      ⟨1557, 1621, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_107 :
    m7bbco_00abb_odBoxOk 4
      ⟨1621, 1685, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_108 :
    m7bbco_00abb_odBoxOk 4
      ⟨1685, 1749, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_109 :
    m7bbco_00abb_odBoxOk 4
      ⟨1749, 1813, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_110 :
    m7bbco_00abb_odBoxOk 4
      ⟨1813, 1877, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_111 :
    m7bbco_00abb_odBoxOk 4
      ⟨1877, 2005, 64, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_112 :
    m7bbco_00abb_odBoxOk 4
      ⟨2005, 2133, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_113 :
    m7bbco_00abb_odBoxOk 4
      ⟨2133, 2261, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_114 :
    m7bbco_00abb_odBoxOk 4
      ⟨2261, 2389, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_115 :
    m7bbco_00abb_odBoxOk 4
      ⟨2389, 2517, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_116 :
    m7bbco_00abb_odBoxOk 4
      ⟨2517, 2645, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_117 :
    m7bbco_00abb_odBoxOk 4
      ⟨2645, 2773, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_118 :
    m7bbco_00abb_odBoxOk 4
      ⟨2773, 2901, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_119 :
    m7bbco_00abb_odBoxOk 4
      ⟨2901, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00abb_pPos m7bbco_00abb_pNeg m7bbco_00abb_pPosCol m7bbco_00abb_pNegCol
      8228 8240 21675 21690 16000 4
      48 1
      581 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00abb_pPos m7bbco_00abb_pNeg m7bbco_00abb_pPosCol m7bbco_00abb_pNegCol
      8228 8240 21675 21690 16000 4
      48 1
      5 1 (m7bbco_00abb_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_59 <|
  hr
private theorem m7bbco_00abb_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00abb_pPos m7bbco_00abb_pNeg m7bbco_00abb_pPosCol m7bbco_00abb_pNegCol
      8228 8240 21675 21690 16000 4
      48 1
      581 64 m7bbco_00abb_od4_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od4_119 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbco_00abb_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00abb_pPos m7bbco_00abb_pNeg m7bbco_00abb_pPosCol m7bbco_00abb_pNegCol
      8228 8240 21675 21690 16000 4
      48 1
      5 1 m7bbco_00abb_od4_boxes = true :=
  m7bbco_00abb_od4_ok_s0 <|
  m7bbco_00abb_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
