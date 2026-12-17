/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABB05baCore

/-!
# Mixed Odd Chunk 4 for `[0.5165,0.517]x[1.380313,1.381094]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9abb_05ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9abb_05ba_od4_0 :
    m9abb_05ba_odBoxOk 4
      ⟨80, 81, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_1 :
    m9abb_05ba_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_2 :
    m9abb_05ba_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_3 :
    m9abb_05ba_odBoxOk 4
      ⟨83, 85, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_4 :
    m9abb_05ba_odBoxOk 4
      ⟨85, 87, 16, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_5 :
    m9abb_05ba_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_6 :
    m9abb_05ba_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_7 :
    m9abb_05ba_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_8 :
    m9abb_05ba_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_9 :
    m9abb_05ba_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_10 :
    m9abb_05ba_odBoxOk 4
      ⟨92, 93, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_11 :
    m9abb_05ba_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_12 :
    m9abb_05ba_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_13 :
    m9abb_05ba_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_14 :
    m9abb_05ba_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_15 :
    m9abb_05ba_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_16 :
    m9abb_05ba_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_17 :
    m9abb_05ba_odBoxOk 4
      ⟨192, 193, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_18 :
    m9abb_05ba_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_19 :
    m9abb_05ba_odBoxOk 4
      ⟨387, 388, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_20 :
    m9abb_05ba_odBoxOk 4
      ⟨388, 389, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_21 :
    m9abb_05ba_odBoxOk 4
      ⟨389, 390, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_22 :
    m9abb_05ba_odBoxOk 4
      ⟨780, 781, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_23 :
    m9abb_05ba_odBoxOk 4
      ⟨781, 782, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_24 :
    m9abb_05ba_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_25 :
    m9abb_05ba_odBoxOk 4
      ⟨783, 784, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_26 :
    m9abb_05ba_odBoxOk 4
      ⟨784, 785, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_27 :
    m9abb_05ba_odBoxOk 4
      ⟨785, 786, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_28 :
    m9abb_05ba_odBoxOk 4
      ⟨393, 394, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_29 :
    m9abb_05ba_odBoxOk 4
      ⟨394, 395, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_30 :
    m9abb_05ba_odBoxOk 4
      ⟨395, 396, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_31 :
    m9abb_05ba_odBoxOk 4
      ⟨396, 397, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_32 :
    m9abb_05ba_odBoxOk 4
      ⟨397, 399, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_33 :
    m9abb_05ba_odBoxOk 4
      ⟨399, 401, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_34 :
    m9abb_05ba_odBoxOk 4
      ⟨401, 403, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_35 :
    m9abb_05ba_odBoxOk 4
      ⟨403, 405, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_36 :
    m9abb_05ba_odBoxOk 4
      ⟨405, 407, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_37 :
    m9abb_05ba_odBoxOk 4
      ⟨407, 409, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_38 :
    m9abb_05ba_odBoxOk 4
      ⟨409, 413, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_39 :
    m9abb_05ba_odBoxOk 4
      ⟨413, 417, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_40 :
    m9abb_05ba_odBoxOk 4
      ⟨417, 421, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_41 :
    m9abb_05ba_odBoxOk 4
      ⟨421, 425, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_42 :
    m9abb_05ba_odBoxOk 4
      ⟨425, 429, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_43 :
    m9abb_05ba_odBoxOk 4
      ⟨429, 433, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_44 :
    m9abb_05ba_odBoxOk 4
      ⟨433, 437, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_45 :
    m9abb_05ba_odBoxOk 4
      ⟨437, 441, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_46 :
    m9abb_05ba_odBoxOk 4
      ⟨441, 445, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_47 :
    m9abb_05ba_odBoxOk 4
      ⟨445, 453, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_48 :
    m9abb_05ba_odBoxOk 4
      ⟨453, 461, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_49 :
    m9abb_05ba_odBoxOk 4
      ⟨461, 469, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_50 :
    m9abb_05ba_odBoxOk 4
      ⟨469, 477, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_51 :
    m9abb_05ba_odBoxOk 4
      ⟨477, 485, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_52 :
    m9abb_05ba_odBoxOk 4
      ⟨485, 493, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_53 :
    m9abb_05ba_odBoxOk 4
      ⟨493, 501, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_54 :
    m9abb_05ba_odBoxOk 4
      ⟨501, 509, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_55 :
    m9abb_05ba_odBoxOk 4
      ⟨509, 517, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_56 :
    m9abb_05ba_odBoxOk 4
      ⟨517, 525, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_57 :
    m9abb_05ba_odBoxOk 4
      ⟨525, 533, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_58 :
    m9abb_05ba_odBoxOk 4
      ⟨533, 541, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_59 :
    m9abb_05ba_odBoxOk 4
      ⟨541, 549, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_60 :
    m9abb_05ba_odBoxOk 4
      ⟨549, 557, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_61 :
    m9abb_05ba_odBoxOk 4
      ⟨557, 565, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_62 :
    m9abb_05ba_odBoxOk 4
      ⟨565, 573, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_63 :
    m9abb_05ba_odBoxOk 4
      ⟨573, 581, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_64 :
    m9abb_05ba_odBoxOk 4
      ⟨581, 589, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_65 :
    m9abb_05ba_odBoxOk 4
      ⟨589, 597, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_66 :
    m9abb_05ba_odBoxOk 4
      ⟨597, 605, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_67 :
    m9abb_05ba_odBoxOk 4
      ⟨605, 613, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_68 :
    m9abb_05ba_odBoxOk 4
      ⟨613, 621, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_69 :
    m9abb_05ba_odBoxOk 4
      ⟨621, 629, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_70 :
    m9abb_05ba_odBoxOk 4
      ⟨629, 637, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_71 :
    m9abb_05ba_odBoxOk 4
      ⟨637, 645, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_72 :
    m9abb_05ba_odBoxOk 4
      ⟨645, 653, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_73 :
    m9abb_05ba_odBoxOk 4
      ⟨653, 657, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_74 :
    m9abb_05ba_odBoxOk 4
      ⟨657, 661, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_75 :
    m9abb_05ba_odBoxOk 4
      ⟨661, 665, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_76 :
    m9abb_05ba_odBoxOk 4
      ⟨665, 669, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_77 :
    m9abb_05ba_odBoxOk 4
      ⟨669, 673, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_78 :
    m9abb_05ba_odBoxOk 4
      ⟨673, 677, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_79 :
    m9abb_05ba_odBoxOk 4
      ⟨677, 681, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_80 :
    m9abb_05ba_odBoxOk 4
      ⟨681, 685, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_81 :
    m9abb_05ba_odBoxOk 4
      ⟨685, 689, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_82 :
    m9abb_05ba_odBoxOk 4
      ⟨689, 693, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_83 :
    m9abb_05ba_odBoxOk 4
      ⟨693, 697, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_84 :
    m9abb_05ba_odBoxOk 4
      ⟨697, 701, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_85 :
    m9abb_05ba_odBoxOk 4
      ⟨701, 705, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_86 :
    m9abb_05ba_odBoxOk 4
      ⟨705, 709, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_87 :
    m9abb_05ba_odBoxOk 4
      ⟨709, 713, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_88 :
    m9abb_05ba_odBoxOk 4
      ⟨713, 717, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_89 :
    m9abb_05ba_odBoxOk 4
      ⟨717, 721, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_90 :
    m9abb_05ba_odBoxOk 4
      ⟨721, 725, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_91 :
    m9abb_05ba_odBoxOk 4
      ⟨725, 729, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_92 :
    m9abb_05ba_odBoxOk 4
      ⟨729, 733, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_93 :
    m9abb_05ba_odBoxOk 4
      ⟨733, 737, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_94 :
    m9abb_05ba_odBoxOk 4
      ⟨737, 741, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_95 :
    m9abb_05ba_odBoxOk 4
      ⟨741, 745, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_96 :
    m9abb_05ba_odBoxOk 4
      ⟨745, 749, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_97 :
    m9abb_05ba_odBoxOk 4
      ⟨749, 753, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_98 :
    m9abb_05ba_odBoxOk 4
      ⟨753, 761, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_99 :
    m9abb_05ba_odBoxOk 4
      ⟨761, 769, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_100 :
    m9abb_05ba_odBoxOk 4
      ⟨769, 777, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_101 :
    m9abb_05ba_odBoxOk 4
      ⟨777, 785, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_102 :
    m9abb_05ba_odBoxOk 4
      ⟨785, 793, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_103 :
    m9abb_05ba_odBoxOk 4
      ⟨793, 801, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_104 :
    m9abb_05ba_odBoxOk 4
      ⟨801, 809, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_105 :
    m9abb_05ba_odBoxOk 4
      ⟨809, 817, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_106 :
    m9abb_05ba_odBoxOk 4
      ⟨817, 825, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_107 :
    m9abb_05ba_odBoxOk 4
      ⟨825, 833, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_108 :
    m9abb_05ba_odBoxOk 4
      ⟨833, 841, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_109 :
    m9abb_05ba_odBoxOk 4
      ⟨841, 857, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_110 :
    m9abb_05ba_odBoxOk 4
      ⟨857, 873, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_111 :
    m9abb_05ba_odBoxOk 4
      ⟨873, 889, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_112 :
    m9abb_05ba_odBoxOk 4
      ⟨889, 905, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_113 :
    m9abb_05ba_odBoxOk 4
      ⟨905, 921, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_114 :
    m9abb_05ba_odBoxOk 4
      ⟨921, 937, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_115 :
    m9abb_05ba_odBoxOk 4
      ⟨937, 953, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_116 :
    m9abb_05ba_odBoxOk 4
      ⟨953, 969, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_117 :
    m9abb_05ba_odBoxOk 4
      ⟨969, 985, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_118 :
    m9abb_05ba_odBoxOk 4
      ⟨985, 1001, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_119 :
    m9abb_05ba_odBoxOk 4
      ⟨1001, 1017, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_120 :
    m9abb_05ba_odBoxOk 4
      ⟨1017, 1033, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_121 :
    m9abb_05ba_odBoxOk 4
      ⟨1033, 1065, 64, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_122 :
    m9abb_05ba_odBoxOk 4
      ⟨1065, 1097, 64, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_123 :
    m9abb_05ba_odBoxOk 4
      ⟨1097, 1129, 64, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_124 :
    m9abb_05ba_odBoxOk 4
      ⟨1129, 1161, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_125 :
    m9abb_05ba_odBoxOk 4
      ⟨1161, 1193, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_126 :
    m9abb_05ba_odBoxOk 4
      ⟨1193, 1225, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_127 :
    m9abb_05ba_odBoxOk 4
      ⟨1225, 1257, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_128 :
    m9abb_05ba_odBoxOk 4
      ⟨1257, 1289, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_129 :
    m9abb_05ba_odBoxOk 4
      ⟨1289, 1321, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_130 :
    m9abb_05ba_odBoxOk 4
      ⟨1321, 1353, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_131 :
    m9abb_05ba_odBoxOk 4
      ⟨1353, 1385, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_132 :
    m9abb_05ba_odBoxOk 4
      ⟨1385, 1417, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_133 :
    m9abb_05ba_odBoxOk 4
      ⟨1417, 1449, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_134 :
    m9abb_05ba_odBoxOk 4
      ⟨1449, 1513, 64, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_135 :
    m9abb_05ba_odBoxOk 4
      ⟨1513, 1577, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_136 :
    m9abb_05ba_odBoxOk 4
      ⟨1577, 1641, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_137 :
    m9abb_05ba_odBoxOk 4
      ⟨1641, 1705, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_138 :
    m9abb_05ba_odBoxOk 4
      ⟨1705, 1769, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_139 :
    m9abb_05ba_odBoxOk 4
      ⟨1769, 1833, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_140 :
    m9abb_05ba_odBoxOk 4
      ⟨1833, 1897, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_141 :
    m9abb_05ba_odBoxOk 4
      ⟨1897, 1961, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_142 :
    m9abb_05ba_odBoxOk 4
      ⟨1961, 2025, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_143 :
    m9abb_05ba_odBoxOk 4
      ⟨2025, 2089, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_144 :
    m9abb_05ba_odBoxOk 4
      ⟨2089, 2153, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_145 :
    m9abb_05ba_odBoxOk 4
      ⟨2153, 2217, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_146 :
    m9abb_05ba_odBoxOk 4
      ⟨2217, 2281, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_147 :
    m9abb_05ba_odBoxOk 4
      ⟨2281, 2409, 64, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_148 :
    m9abb_05ba_odBoxOk 4
      ⟨2409, 2537, 64, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_149 :
    m9abb_05ba_odBoxOk 4
      ⟨2537, 2665, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_150 :
    m9abb_05ba_odBoxOk 4
      ⟨2665, 2793, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_151 :
    m9abb_05ba_odBoxOk 4
      ⟨2793, 2921, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_152 :
    m9abb_05ba_odBoxOk 4
      ⟨2921, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05ba_pPos m9abb_05ba_pNeg m9abb_05ba_pPosCol m9abb_05ba_pNegCol
      16528 16544 44170 44195 32000 4
      48 1
      549 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05ba_pPos m9abb_05ba_pNeg m9abb_05ba_pPosCol m9abb_05ba_pNegCol
      16528 16544 44170 44195 32000 4
      48 1
      5 1 (m9abb_05ba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_59 <|
  hr
private theorem m9abb_05ba_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05ba_pPos m9abb_05ba_pNeg m9abb_05ba_pPosCol m9abb_05ba_pNegCol
      16528 16544 44170 44195 32000 4
      48 1
      1017 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05ba_pPos m9abb_05ba_pNeg m9abb_05ba_pPosCol m9abb_05ba_pNegCol
      16528 16544 44170 44195 32000 4
      48 1
      549 64 (m9abb_05ba_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_119 <|
  hr
private theorem m9abb_05ba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05ba_pPos m9abb_05ba_pNeg m9abb_05ba_pPosCol m9abb_05ba_pNegCol
      16528 16544 44170 44195 32000 4
      48 1
      1017 64 m9abb_05ba_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od4_152 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9abb_05ba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05ba_pPos m9abb_05ba_pNeg m9abb_05ba_pPosCol m9abb_05ba_pNegCol
      16528 16544 44170 44195 32000 4
      48 1
      5 1 m9abb_05ba_od4_boxes = true :=
  m9abb_05ba_od4_ok_s0 <|
  m9abb_05ba_od4_ok_s1 <|
  m9abb_05ba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
