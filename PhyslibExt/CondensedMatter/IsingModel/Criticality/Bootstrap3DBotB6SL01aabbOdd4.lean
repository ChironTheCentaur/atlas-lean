/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL01aabbCore

/-!
# Mixed Odd Chunk 4 for `[0.517744,0.517787]x[1.396875,1.397]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b6sl_01aabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sl_01aabb_od4_0 :
    b6sl_01aabb_odBoxOk 4
      ⟨80, 81, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_1 :
    b6sl_01aabb_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_2 :
    b6sl_01aabb_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_3 :
    b6sl_01aabb_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_4 :
    b6sl_01aabb_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_5 :
    b6sl_01aabb_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_6 :
    b6sl_01aabb_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_7 :
    b6sl_01aabb_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_8 :
    b6sl_01aabb_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_9 :
    b6sl_01aabb_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_10 :
    b6sl_01aabb_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_11 :
    b6sl_01aabb_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_12 :
    b6sl_01aabb_odBoxOk 4
      ⟨92, 93, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_13 :
    b6sl_01aabb_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_14 :
    b6sl_01aabb_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_15 :
    b6sl_01aabb_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_16 :
    b6sl_01aabb_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_17 :
    b6sl_01aabb_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_18 :
    b6sl_01aabb_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_19 :
    b6sl_01aabb_odBoxOk 4
      ⟨192, 193, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_20 :
    b6sl_01aabb_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_21 :
    b6sl_01aabb_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_22 :
    b6sl_01aabb_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_23 :
    b6sl_01aabb_odBoxOk 4
      ⟨389, 390, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_24 :
    b6sl_01aabb_odBoxOk 4
      ⟨390, 391, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_25 :
    b6sl_01aabb_odBoxOk 4
      ⟨391, 392, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_26 :
    b6sl_01aabb_odBoxOk 4
      ⟨784, 785, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_27 :
    b6sl_01aabb_odBoxOk 4
      ⟨785, 786, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_28 :
    b6sl_01aabb_odBoxOk 4
      ⟨786, 787, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_29 :
    b6sl_01aabb_odBoxOk 4
      ⟨787, 788, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_30 :
    b6sl_01aabb_odBoxOk 4
      ⟨394, 395, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_31 :
    b6sl_01aabb_odBoxOk 4
      ⟨395, 396, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_32 :
    b6sl_01aabb_odBoxOk 4
      ⟨396, 397, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_33 :
    b6sl_01aabb_odBoxOk 4
      ⟨397, 398, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_34 :
    b6sl_01aabb_odBoxOk 4
      ⟨398, 399, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_35 :
    b6sl_01aabb_odBoxOk 4
      ⟨399, 401, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_36 :
    b6sl_01aabb_odBoxOk 4
      ⟨401, 403, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_37 :
    b6sl_01aabb_odBoxOk 4
      ⟨403, 405, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_38 :
    b6sl_01aabb_odBoxOk 4
      ⟨405, 407, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_39 :
    b6sl_01aabb_odBoxOk 4
      ⟨407, 409, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_40 :
    b6sl_01aabb_odBoxOk 4
      ⟨409, 411, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_41 :
    b6sl_01aabb_odBoxOk 4
      ⟨411, 413, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_42 :
    b6sl_01aabb_odBoxOk 4
      ⟨413, 417, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_43 :
    b6sl_01aabb_odBoxOk 4
      ⟨417, 421, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_44 :
    b6sl_01aabb_odBoxOk 4
      ⟨421, 425, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_45 :
    b6sl_01aabb_odBoxOk 4
      ⟨425, 429, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_46 :
    b6sl_01aabb_odBoxOk 4
      ⟨429, 433, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_47 :
    b6sl_01aabb_odBoxOk 4
      ⟨433, 437, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_48 :
    b6sl_01aabb_odBoxOk 4
      ⟨437, 441, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_49 :
    b6sl_01aabb_odBoxOk 4
      ⟨441, 445, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_50 :
    b6sl_01aabb_odBoxOk 4
      ⟨445, 449, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_51 :
    b6sl_01aabb_odBoxOk 4
      ⟨449, 453, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_52 :
    b6sl_01aabb_odBoxOk 4
      ⟨453, 457, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_53 :
    b6sl_01aabb_odBoxOk 4
      ⟨457, 461, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_54 :
    b6sl_01aabb_odBoxOk 4
      ⟨461, 469, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_55 :
    b6sl_01aabb_odBoxOk 4
      ⟨469, 477, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_56 :
    b6sl_01aabb_odBoxOk 4
      ⟨477, 485, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_57 :
    b6sl_01aabb_odBoxOk 4
      ⟨485, 493, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_58 :
    b6sl_01aabb_odBoxOk 4
      ⟨493, 501, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_59 :
    b6sl_01aabb_odBoxOk 4
      ⟨501, 509, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_60 :
    b6sl_01aabb_odBoxOk 4
      ⟨509, 517, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_61 :
    b6sl_01aabb_odBoxOk 4
      ⟨517, 525, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_62 :
    b6sl_01aabb_odBoxOk 4
      ⟨525, 533, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_63 :
    b6sl_01aabb_odBoxOk 4
      ⟨533, 541, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_64 :
    b6sl_01aabb_odBoxOk 4
      ⟨541, 549, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_65 :
    b6sl_01aabb_odBoxOk 4
      ⟨549, 557, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_66 :
    b6sl_01aabb_odBoxOk 4
      ⟨557, 565, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_67 :
    b6sl_01aabb_odBoxOk 4
      ⟨565, 573, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_68 :
    b6sl_01aabb_odBoxOk 4
      ⟨573, 581, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_69 :
    b6sl_01aabb_odBoxOk 4
      ⟨581, 589, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_70 :
    b6sl_01aabb_odBoxOk 4
      ⟨589, 597, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_71 :
    b6sl_01aabb_odBoxOk 4
      ⟨597, 601, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_72 :
    b6sl_01aabb_odBoxOk 4
      ⟨601, 605, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_73 :
    b6sl_01aabb_odBoxOk 4
      ⟨605, 609, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_74 :
    b6sl_01aabb_odBoxOk 4
      ⟨609, 613, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_75 :
    b6sl_01aabb_odBoxOk 4
      ⟨613, 617, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_76 :
    b6sl_01aabb_odBoxOk 4
      ⟨617, 621, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_77 :
    b6sl_01aabb_odBoxOk 4
      ⟨621, 625, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_78 :
    b6sl_01aabb_odBoxOk 4
      ⟨625, 629, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_79 :
    b6sl_01aabb_odBoxOk 4
      ⟨629, 633, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_80 :
    b6sl_01aabb_odBoxOk 4
      ⟨633, 637, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_81 :
    b6sl_01aabb_odBoxOk 4
      ⟨637, 641, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_82 :
    b6sl_01aabb_odBoxOk 4
      ⟨641, 645, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_83 :
    b6sl_01aabb_odBoxOk 4
      ⟨645, 649, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_84 :
    b6sl_01aabb_odBoxOk 4
      ⟨649, 653, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_85 :
    b6sl_01aabb_odBoxOk 4
      ⟨653, 657, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_86 :
    b6sl_01aabb_odBoxOk 4
      ⟨657, 661, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_87 :
    b6sl_01aabb_odBoxOk 4
      ⟨661, 665, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_88 :
    b6sl_01aabb_odBoxOk 4
      ⟨665, 669, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_89 :
    b6sl_01aabb_odBoxOk 4
      ⟨669, 673, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_90 :
    b6sl_01aabb_odBoxOk 4
      ⟨673, 677, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_91 :
    b6sl_01aabb_odBoxOk 4
      ⟨677, 681, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_92 :
    b6sl_01aabb_odBoxOk 4
      ⟨681, 685, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_93 :
    b6sl_01aabb_odBoxOk 4
      ⟨685, 689, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_94 :
    b6sl_01aabb_odBoxOk 4
      ⟨689, 693, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_95 :
    b6sl_01aabb_odBoxOk 4
      ⟨693, 697, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_96 :
    b6sl_01aabb_odBoxOk 4
      ⟨697, 701, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_97 :
    b6sl_01aabb_odBoxOk 4
      ⟨701, 705, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_98 :
    b6sl_01aabb_odBoxOk 4
      ⟨705, 709, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_99 :
    b6sl_01aabb_odBoxOk 4
      ⟨709, 713, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_100 :
    b6sl_01aabb_odBoxOk 4
      ⟨713, 717, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_101 :
    b6sl_01aabb_odBoxOk 4
      ⟨717, 721, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_102 :
    b6sl_01aabb_odBoxOk 4
      ⟨721, 725, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_103 :
    b6sl_01aabb_odBoxOk 4
      ⟨725, 733, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_104 :
    b6sl_01aabb_odBoxOk 4
      ⟨733, 741, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_105 :
    b6sl_01aabb_odBoxOk 4
      ⟨741, 749, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_106 :
    b6sl_01aabb_odBoxOk 4
      ⟨749, 757, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_107 :
    b6sl_01aabb_odBoxOk 4
      ⟨757, 765, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_108 :
    b6sl_01aabb_odBoxOk 4
      ⟨765, 773, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_109 :
    b6sl_01aabb_odBoxOk 4
      ⟨773, 781, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_110 :
    b6sl_01aabb_odBoxOk 4
      ⟨781, 789, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_111 :
    b6sl_01aabb_odBoxOk 4
      ⟨789, 797, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_112 :
    b6sl_01aabb_odBoxOk 4
      ⟨797, 805, 64, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_113 :
    b6sl_01aabb_odBoxOk 4
      ⟨805, 813, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_114 :
    b6sl_01aabb_odBoxOk 4
      ⟨813, 821, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_115 :
    b6sl_01aabb_odBoxOk 4
      ⟨821, 837, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_116 :
    b6sl_01aabb_odBoxOk 4
      ⟨837, 853, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_117 :
    b6sl_01aabb_odBoxOk 4
      ⟨853, 869, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_118 :
    b6sl_01aabb_odBoxOk 4
      ⟨869, 885, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_119 :
    b6sl_01aabb_odBoxOk 4
      ⟨885, 901, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_120 :
    b6sl_01aabb_odBoxOk 4
      ⟨901, 917, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_121 :
    b6sl_01aabb_odBoxOk 4
      ⟨917, 933, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_122 :
    b6sl_01aabb_odBoxOk 4
      ⟨933, 949, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_123 :
    b6sl_01aabb_odBoxOk 4
      ⟨949, 965, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_124 :
    b6sl_01aabb_odBoxOk 4
      ⟨965, 981, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_125 :
    b6sl_01aabb_odBoxOk 4
      ⟨981, 997, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_126 :
    b6sl_01aabb_odBoxOk 4
      ⟨997, 1013, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_127 :
    b6sl_01aabb_odBoxOk 4
      ⟨1013, 1029, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_128 :
    b6sl_01aabb_odBoxOk 4
      ⟨1029, 1061, 64, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_129 :
    b6sl_01aabb_odBoxOk 4
      ⟨1061, 1093, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_130 :
    b6sl_01aabb_odBoxOk 4
      ⟨1093, 1125, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_131 :
    b6sl_01aabb_odBoxOk 4
      ⟨1125, 1157, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_132 :
    b6sl_01aabb_odBoxOk 4
      ⟨1157, 1189, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_133 :
    b6sl_01aabb_odBoxOk 4
      ⟨1189, 1221, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_134 :
    b6sl_01aabb_odBoxOk 4
      ⟨1221, 1253, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_135 :
    b6sl_01aabb_odBoxOk 4
      ⟨1253, 1285, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_136 :
    b6sl_01aabb_odBoxOk 4
      ⟨1285, 1317, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_137 :
    b6sl_01aabb_odBoxOk 4
      ⟨1317, 1349, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_138 :
    b6sl_01aabb_odBoxOk 4
      ⟨1349, 1381, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_139 :
    b6sl_01aabb_odBoxOk 4
      ⟨1381, 1413, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_140 :
    b6sl_01aabb_odBoxOk 4
      ⟨1413, 1445, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_141 :
    b6sl_01aabb_odBoxOk 4
      ⟨1445, 1477, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_142 :
    b6sl_01aabb_odBoxOk 4
      ⟨1477, 1541, 64, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_143 :
    b6sl_01aabb_odBoxOk 4
      ⟨1541, 1605, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_144 :
    b6sl_01aabb_odBoxOk 4
      ⟨1605, 1669, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_145 :
    b6sl_01aabb_odBoxOk 4
      ⟨1669, 1733, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_146 :
    b6sl_01aabb_odBoxOk 4
      ⟨1733, 1797, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_147 :
    b6sl_01aabb_odBoxOk 4
      ⟨1797, 1861, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_148 :
    b6sl_01aabb_odBoxOk 4
      ⟨1861, 1925, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_149 :
    b6sl_01aabb_odBoxOk 4
      ⟨1925, 1989, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_150 :
    b6sl_01aabb_odBoxOk 4
      ⟨1989, 2053, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_151 :
    b6sl_01aabb_odBoxOk 4
      ⟨2053, 2117, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_152 :
    b6sl_01aabb_odBoxOk 4
      ⟨2117, 2181, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_153 :
    b6sl_01aabb_odBoxOk 4
      ⟨2181, 2245, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_154 :
    b6sl_01aabb_odBoxOk 4
      ⟨2245, 2309, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_155 :
    b6sl_01aabb_odBoxOk 4
      ⟨2309, 2373, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_156 :
    b6sl_01aabb_odBoxOk 4
      ⟨2373, 2437, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_157 :
    b6sl_01aabb_odBoxOk 4
      ⟨2437, 2565, 64, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_158 :
    b6sl_01aabb_odBoxOk 4
      ⟨2565, 2693, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_159 :
    b6sl_01aabb_odBoxOk 4
      ⟨2693, 2821, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_160 :
    b6sl_01aabb_odBoxOk 4
      ⟨5642, 5893, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_161 :
    b6sl_01aabb_odBoxOk 4
      ⟨5893, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01aabb_pPos b6sl_01aabb_pNeg b6sl_01aabb_pPosCol b6sl_01aabb_pNegCol
      82839 82846 223500 223520 160000 4
      48 1
      509 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01aabb_pPos b6sl_01aabb_pNeg b6sl_01aabb_pPosCol b6sl_01aabb_pNegCol
      82839 82846 223500 223520 160000 4
      48 1
      5 1 (b6sl_01aabb_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_59 <|
  hr
private theorem b6sl_01aabb_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01aabb_pPos b6sl_01aabb_pNeg b6sl_01aabb_pPosCol b6sl_01aabb_pNegCol
      82839 82846 223500 223520 160000 4
      48 1
      901 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01aabb_pPos b6sl_01aabb_pNeg b6sl_01aabb_pPosCol b6sl_01aabb_pNegCol
      82839 82846 223500 223520 160000 4
      48 1
      509 64 (b6sl_01aabb_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_119 <|
  hr
private theorem b6sl_01aabb_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01aabb_pPos b6sl_01aabb_pNeg b6sl_01aabb_pPosCol b6sl_01aabb_pNegCol
      82839 82846 223500 223520 160000 4
      48 1
      901 64 b6sl_01aabb_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od4_161 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6sl_01aabb_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01aabb_pPos b6sl_01aabb_pNeg b6sl_01aabb_pPosCol b6sl_01aabb_pNegCol
      82839 82846 223500 223520 160000 4
      48 1
      5 1 b6sl_01aabb_od4_boxes = true :=
  b6sl_01aabb_od4_ok_s0 <|
  b6sl_01aabb_od4_ok_s1 <|
  b6sl_01aabb_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
