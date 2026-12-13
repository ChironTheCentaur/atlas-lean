/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BM01aCore

/-!
# Mixed Odd Chunk 4 for `[0.5177,0.51805]x[1.38725,1.38825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b5bm_01a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bm_01a_od4_0 :
    b5bm_01a_odBoxOk 4
      ⟨80, 81, 16, 43, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_1 :
    b5bm_01a_odBoxOk 4
      ⟨81, 82, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_2 :
    b5bm_01a_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_3 :
    b5bm_01a_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_4 :
    b5bm_01a_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_5 :
    b5bm_01a_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_6 :
    b5bm_01a_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_7 :
    b5bm_01a_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_8 :
    b5bm_01a_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_9 :
    b5bm_01a_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_10 :
    b5bm_01a_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_11 :
    b5bm_01a_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_12 :
    b5bm_01a_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_13 :
    b5bm_01a_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_14 :
    b5bm_01a_odBoxOk 4
      ⟨187, 188, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_15 :
    b5bm_01a_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_16 :
    b5bm_01a_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_17 :
    b5bm_01a_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_18 :
    b5bm_01a_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_19 :
    b5bm_01a_odBoxOk 4
      ⟨192, 193, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_20 :
    b5bm_01a_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_21 :
    b5bm_01a_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_22 :
    b5bm_01a_odBoxOk 4
      ⟨388, 389, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_23 :
    b5bm_01a_odBoxOk 4
      ⟨389, 390, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_24 :
    b5bm_01a_odBoxOk 4
      ⟨390, 391, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_25 :
    b5bm_01a_odBoxOk 4
      ⟨782, 783, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_26 :
    b5bm_01a_odBoxOk 4
      ⟨783, 784, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_27 :
    b5bm_01a_odBoxOk 4
      ⟨784, 785, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_28 :
    b5bm_01a_odBoxOk 4
      ⟨785, 786, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_29 :
    b5bm_01a_odBoxOk 4
      ⟨786, 787, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_30 :
    b5bm_01a_odBoxOk 4
      ⟨787, 788, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_31 :
    b5bm_01a_odBoxOk 4
      ⟨394, 395, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_32 :
    b5bm_01a_odBoxOk 4
      ⟨395, 396, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_33 :
    b5bm_01a_odBoxOk 4
      ⟨396, 397, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_34 :
    b5bm_01a_odBoxOk 4
      ⟨397, 398, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_35 :
    b5bm_01a_odBoxOk 4
      ⟨398, 399, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_36 :
    b5bm_01a_odBoxOk 4
      ⟨399, 401, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_37 :
    b5bm_01a_odBoxOk 4
      ⟨401, 403, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_38 :
    b5bm_01a_odBoxOk 4
      ⟨403, 405, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_39 :
    b5bm_01a_odBoxOk 4
      ⟨405, 407, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_40 :
    b5bm_01a_odBoxOk 4
      ⟨407, 409, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_41 :
    b5bm_01a_odBoxOk 4
      ⟨409, 411, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_42 :
    b5bm_01a_odBoxOk 4
      ⟨411, 413, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_43 :
    b5bm_01a_odBoxOk 4
      ⟨413, 417, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_44 :
    b5bm_01a_odBoxOk 4
      ⟨417, 421, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_45 :
    b5bm_01a_odBoxOk 4
      ⟨421, 425, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_46 :
    b5bm_01a_odBoxOk 4
      ⟨425, 429, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_47 :
    b5bm_01a_odBoxOk 4
      ⟨429, 433, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_48 :
    b5bm_01a_odBoxOk 4
      ⟨433, 437, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_49 :
    b5bm_01a_odBoxOk 4
      ⟨437, 441, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_50 :
    b5bm_01a_odBoxOk 4
      ⟨441, 445, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_51 :
    b5bm_01a_odBoxOk 4
      ⟨445, 449, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_52 :
    b5bm_01a_odBoxOk 4
      ⟨449, 453, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_53 :
    b5bm_01a_odBoxOk 4
      ⟨453, 457, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_54 :
    b5bm_01a_odBoxOk 4
      ⟨457, 461, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_55 :
    b5bm_01a_odBoxOk 4
      ⟨461, 465, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_56 :
    b5bm_01a_odBoxOk 4
      ⟨465, 469, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_57 :
    b5bm_01a_odBoxOk 4
      ⟨469, 477, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_58 :
    b5bm_01a_odBoxOk 4
      ⟨477, 485, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_59 :
    b5bm_01a_odBoxOk 4
      ⟨485, 493, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_60 :
    b5bm_01a_odBoxOk 4
      ⟨493, 501, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_61 :
    b5bm_01a_odBoxOk 4
      ⟨501, 509, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_62 :
    b5bm_01a_odBoxOk 4
      ⟨509, 517, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_63 :
    b5bm_01a_odBoxOk 4
      ⟨517, 525, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_64 :
    b5bm_01a_odBoxOk 4
      ⟨525, 533, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_65 :
    b5bm_01a_odBoxOk 4
      ⟨533, 541, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_66 :
    b5bm_01a_odBoxOk 4
      ⟨541, 549, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_67 :
    b5bm_01a_odBoxOk 4
      ⟨549, 557, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_68 :
    b5bm_01a_odBoxOk 4
      ⟨557, 565, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_69 :
    b5bm_01a_odBoxOk 4
      ⟨565, 573, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_70 :
    b5bm_01a_odBoxOk 4
      ⟨573, 581, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_71 :
    b5bm_01a_odBoxOk 4
      ⟨581, 589, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_72 :
    b5bm_01a_odBoxOk 4
      ⟨589, 597, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_73 :
    b5bm_01a_odBoxOk 4
      ⟨597, 605, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_74 :
    b5bm_01a_odBoxOk 4
      ⟨605, 613, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_75 :
    b5bm_01a_odBoxOk 4
      ⟨613, 617, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_76 :
    b5bm_01a_odBoxOk 4
      ⟨617, 621, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_77 :
    b5bm_01a_odBoxOk 4
      ⟨621, 625, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_78 :
    b5bm_01a_odBoxOk 4
      ⟨625, 629, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_79 :
    b5bm_01a_odBoxOk 4
      ⟨629, 633, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_80 :
    b5bm_01a_odBoxOk 4
      ⟨633, 637, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_81 :
    b5bm_01a_odBoxOk 4
      ⟨637, 641, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_82 :
    b5bm_01a_odBoxOk 4
      ⟨641, 645, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_83 :
    b5bm_01a_odBoxOk 4
      ⟨645, 649, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_84 :
    b5bm_01a_odBoxOk 4
      ⟨649, 653, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_85 :
    b5bm_01a_odBoxOk 4
      ⟨653, 657, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_86 :
    b5bm_01a_odBoxOk 4
      ⟨657, 661, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_87 :
    b5bm_01a_odBoxOk 4
      ⟨661, 665, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_88 :
    b5bm_01a_odBoxOk 4
      ⟨665, 669, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_89 :
    b5bm_01a_odBoxOk 4
      ⟨669, 673, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_90 :
    b5bm_01a_odBoxOk 4
      ⟨673, 677, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_91 :
    b5bm_01a_odBoxOk 4
      ⟨677, 681, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_92 :
    b5bm_01a_odBoxOk 4
      ⟨681, 685, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_93 :
    b5bm_01a_odBoxOk 4
      ⟨685, 689, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_94 :
    b5bm_01a_odBoxOk 4
      ⟨689, 693, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_95 :
    b5bm_01a_odBoxOk 4
      ⟨693, 697, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_96 :
    b5bm_01a_odBoxOk 4
      ⟨697, 701, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_97 :
    b5bm_01a_odBoxOk 4
      ⟨701, 705, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_98 :
    b5bm_01a_odBoxOk 4
      ⟨705, 709, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_99 :
    b5bm_01a_odBoxOk 4
      ⟨709, 713, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_100 :
    b5bm_01a_odBoxOk 4
      ⟨713, 717, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_101 :
    b5bm_01a_odBoxOk 4
      ⟨717, 721, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_102 :
    b5bm_01a_odBoxOk 4
      ⟨721, 725, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_103 :
    b5bm_01a_odBoxOk 4
      ⟨725, 729, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_104 :
    b5bm_01a_odBoxOk 4
      ⟨729, 733, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_105 :
    b5bm_01a_odBoxOk 4
      ⟨733, 737, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_106 :
    b5bm_01a_odBoxOk 4
      ⟨737, 741, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_107 :
    b5bm_01a_odBoxOk 4
      ⟨741, 745, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_108 :
    b5bm_01a_odBoxOk 4
      ⟨745, 749, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_109 :
    b5bm_01a_odBoxOk 4
      ⟨749, 753, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_110 :
    b5bm_01a_odBoxOk 4
      ⟨753, 757, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_111 :
    b5bm_01a_odBoxOk 4
      ⟨757, 761, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_112 :
    b5bm_01a_odBoxOk 4
      ⟨761, 765, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_113 :
    b5bm_01a_odBoxOk 4
      ⟨765, 769, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_114 :
    b5bm_01a_odBoxOk 4
      ⟨769, 777, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_115 :
    b5bm_01a_odBoxOk 4
      ⟨777, 785, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_116 :
    b5bm_01a_odBoxOk 4
      ⟨785, 793, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_117 :
    b5bm_01a_odBoxOk 4
      ⟨793, 801, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_118 :
    b5bm_01a_odBoxOk 4
      ⟨801, 809, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_119 :
    b5bm_01a_odBoxOk 4
      ⟨809, 817, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_120 :
    b5bm_01a_odBoxOk 4
      ⟨817, 825, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_121 :
    b5bm_01a_odBoxOk 4
      ⟨825, 833, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_122 :
    b5bm_01a_odBoxOk 4
      ⟨833, 841, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_123 :
    b5bm_01a_odBoxOk 4
      ⟨841, 849, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_124 :
    b5bm_01a_odBoxOk 4
      ⟨849, 857, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_125 :
    b5bm_01a_odBoxOk 4
      ⟨857, 865, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_126 :
    b5bm_01a_odBoxOk 4
      ⟨865, 873, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_127 :
    b5bm_01a_odBoxOk 4
      ⟨873, 881, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_128 :
    b5bm_01a_odBoxOk 4
      ⟨881, 889, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_129 :
    b5bm_01a_odBoxOk 4
      ⟨889, 905, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_130 :
    b5bm_01a_odBoxOk 4
      ⟨905, 921, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_131 :
    b5bm_01a_odBoxOk 4
      ⟨921, 937, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_132 :
    b5bm_01a_odBoxOk 4
      ⟨937, 953, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_133 :
    b5bm_01a_odBoxOk 4
      ⟨953, 969, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_134 :
    b5bm_01a_odBoxOk 4
      ⟨969, 985, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_135 :
    b5bm_01a_odBoxOk 4
      ⟨985, 1001, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_136 :
    b5bm_01a_odBoxOk 4
      ⟨1001, 1017, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_137 :
    b5bm_01a_odBoxOk 4
      ⟨1017, 1033, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_138 :
    b5bm_01a_odBoxOk 4
      ⟨1033, 1049, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_139 :
    b5bm_01a_odBoxOk 4
      ⟨1049, 1065, 64, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_140 :
    b5bm_01a_odBoxOk 4
      ⟨1065, 1081, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_141 :
    b5bm_01a_odBoxOk 4
      ⟨1081, 1097, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_142 :
    b5bm_01a_odBoxOk 4
      ⟨1097, 1113, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_143 :
    b5bm_01a_odBoxOk 4
      ⟨1113, 1129, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_144 :
    b5bm_01a_odBoxOk 4
      ⟨1129, 1145, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_145 :
    b5bm_01a_odBoxOk 4
      ⟨1145, 1177, 64, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_146 :
    b5bm_01a_odBoxOk 4
      ⟨1177, 1209, 64, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_147 :
    b5bm_01a_odBoxOk 4
      ⟨1209, 1241, 64, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_148 :
    b5bm_01a_odBoxOk 4
      ⟨1241, 1273, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_149 :
    b5bm_01a_odBoxOk 4
      ⟨1273, 1305, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_150 :
    b5bm_01a_odBoxOk 4
      ⟨1305, 1337, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_151 :
    b5bm_01a_odBoxOk 4
      ⟨1337, 1369, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_152 :
    b5bm_01a_odBoxOk 4
      ⟨1369, 1401, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_153 :
    b5bm_01a_odBoxOk 4
      ⟨1401, 1433, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_154 :
    b5bm_01a_odBoxOk 4
      ⟨1433, 1465, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_155 :
    b5bm_01a_odBoxOk 4
      ⟨1465, 1497, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_156 :
    b5bm_01a_odBoxOk 4
      ⟨1497, 1529, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_157 :
    b5bm_01a_odBoxOk 4
      ⟨1529, 1561, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_158 :
    b5bm_01a_odBoxOk 4
      ⟨1561, 1593, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_159 :
    b5bm_01a_odBoxOk 4
      ⟨1593, 1625, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_160 :
    b5bm_01a_odBoxOk 4
      ⟨1625, 1657, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_161 :
    b5bm_01a_odBoxOk 4
      ⟨1657, 1689, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_162 :
    b5bm_01a_odBoxOk 4
      ⟨1689, 1753, 64, 22, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_163 :
    b5bm_01a_odBoxOk 4
      ⟨1753, 1817, 64, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_164 :
    b5bm_01a_odBoxOk 4
      ⟨1817, 1881, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_165 :
    b5bm_01a_odBoxOk 4
      ⟨1881, 1945, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_166 :
    b5bm_01a_odBoxOk 4
      ⟨1945, 2009, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_167 :
    b5bm_01a_odBoxOk 4
      ⟨2009, 2073, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_168 :
    b5bm_01a_odBoxOk 4
      ⟨2073, 2137, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_169 :
    b5bm_01a_odBoxOk 4
      ⟨2137, 2201, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_170 :
    b5bm_01a_odBoxOk 4
      ⟨2201, 2265, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_171 :
    b5bm_01a_odBoxOk 4
      ⟨2265, 2329, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_172 :
    b5bm_01a_odBoxOk 4
      ⟨2329, 2393, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_173 :
    b5bm_01a_odBoxOk 4
      ⟨2393, 2457, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_174 :
    b5bm_01a_odBoxOk 4
      ⟨2457, 2521, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_175 :
    b5bm_01a_odBoxOk 4
      ⟨2521, 2585, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_176 :
    b5bm_01a_odBoxOk 4
      ⟨2585, 2649, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_177 :
    b5bm_01a_odBoxOk 4
      ⟨2649, 2713, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_178 :
    b5bm_01a_odBoxOk 4
      ⟨2713, 2777, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_179 :
    b5bm_01a_odBoxOk 4
      ⟨2777, 2841, 64, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_180 :
    b5bm_01a_odBoxOk 4
      ⟨2841, 2969, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_181 :
    b5bm_01a_odBoxOk 4
      ⟨2969, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01a_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01a_pPos b5bm_01a_pNeg b5bm_01a_pPosCol b5bm_01a_pNegCol
      10354 10361 27745 27765 20000 4
      48 1
      493 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01a_pPos b5bm_01a_pNeg b5bm_01a_pPosCol b5bm_01a_pNegCol
      10354 10361 27745 27765 20000 4
      48 1
      5 1 (b5bm_01a_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_59 <|
  hr
private theorem b5bm_01a_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01a_pPos b5bm_01a_pNeg b5bm_01a_pPosCol b5bm_01a_pNegCol
      10354 10361 27745 27765 20000 4
      48 1
      817 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01a_pPos b5bm_01a_pNeg b5bm_01a_pPosCol b5bm_01a_pNegCol
      10354 10361 27745 27765 20000 4
      48 1
      493 64 (b5bm_01a_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_119 <|
  hr
private theorem b5bm_01a_od4_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01a_pPos b5bm_01a_pNeg b5bm_01a_pPosCol b5bm_01a_pNegCol
      10354 10361 27745 27765 20000 4
      48 1
      2841 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01a_pPos b5bm_01a_pNeg b5bm_01a_pPosCol b5bm_01a_pNegCol
      10354 10361 27745 27765 20000 4
      48 1
      817 64 (b5bm_01a_od4_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_179 <|
  hr
private theorem b5bm_01a_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01a_pPos b5bm_01a_pNeg b5bm_01a_pPosCol b5bm_01a_pNegCol
      10354 10361 27745 27765 20000 4
      48 1
      2841 64 b5bm_01a_od4_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01a_od4_181 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bm_01a_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01a_pPos b5bm_01a_pNeg b5bm_01a_pPosCol b5bm_01a_pNegCol
      10354 10361 27745 27765 20000 4
      48 1
      5 1 b5bm_01a_od4_boxes = true :=
  b5bm_01a_od4_ok_s0 <|
  b5bm_01a_od4_ok_s1 <|
  b5bm_01a_od4_ok_s2 <|
  b5bm_01a_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
