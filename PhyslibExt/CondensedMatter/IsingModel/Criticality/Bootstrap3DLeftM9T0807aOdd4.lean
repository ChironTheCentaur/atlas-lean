/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0807aCore

/-!
# Mixed Odd Chunk 4 for `[0.516,0.5165]x[1.3995,1.4]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9t08_07a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_07a_od4_0 :
    m9t08_07a_odBoxOk 4
      ⟨80, 81, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_1 :
    m9t08_07a_odBoxOk 4
      ⟨81, 82, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_2 :
    m9t08_07a_odBoxOk 4
      ⟨82, 83, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_3 :
    m9t08_07a_odBoxOk 4
      ⟨83, 84, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_4 :
    m9t08_07a_odBoxOk 4
      ⟨84, 85, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_5 :
    m9t08_07a_odBoxOk 4
      ⟨85, 86, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_6 :
    m9t08_07a_odBoxOk 4
      ⟨86, 87, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_7 :
    m9t08_07a_odBoxOk 4
      ⟨87, 88, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_8 :
    m9t08_07a_odBoxOk 4
      ⟨176, 177, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_9 :
    m9t08_07a_odBoxOk 4
      ⟨177, 178, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_10 :
    m9t08_07a_odBoxOk 4
      ⟨178, 179, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_11 :
    m9t08_07a_odBoxOk 4
      ⟨179, 180, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_12 :
    m9t08_07a_odBoxOk 4
      ⟨180, 181, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_13 :
    m9t08_07a_odBoxOk 4
      ⟨181, 182, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_14 :
    m9t08_07a_odBoxOk 4
      ⟨182, 183, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_15 :
    m9t08_07a_odBoxOk 4
      ⟨183, 184, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_16 :
    m9t08_07a_odBoxOk 4
      ⟨184, 185, 32, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_17 :
    m9t08_07a_odBoxOk 4
      ⟨185, 186, 32, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_18 :
    m9t08_07a_odBoxOk 4
      ⟨186, 187, 32, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_19 :
    m9t08_07a_odBoxOk 4
      ⟨187, 188, 32, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_20 :
    m9t08_07a_odBoxOk 4
      ⟨188, 189, 32, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_21 :
    m9t08_07a_odBoxOk 4
      ⟨189, 190, 32, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_22 :
    m9t08_07a_odBoxOk 4
      ⟨190, 191, 32, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_23 :
    m9t08_07a_odBoxOk 4
      ⟨382, 383, 64, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_24 :
    m9t08_07a_odBoxOk 4
      ⟨383, 384, 64, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_25 :
    m9t08_07a_odBoxOk 4
      ⟨384, 385, 64, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_26 :
    m9t08_07a_odBoxOk 4
      ⟨385, 386, 64, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_27 :
    m9t08_07a_odBoxOk 4
      ⟨386, 387, 64, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_28 :
    m9t08_07a_odBoxOk 4
      ⟨387, 388, 64, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_29 :
    m9t08_07a_odBoxOk 4
      ⟨388, 389, 64, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_30 :
    m9t08_07a_odBoxOk 4
      ⟨389, 390, 64, 54, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_31 :
    m9t08_07a_odBoxOk 4
      ⟨780, 781, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_32 :
    m9t08_07a_odBoxOk 4
      ⟨781, 782, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_33 :
    m9t08_07a_odBoxOk 4
      ⟨782, 783, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_34 :
    m9t08_07a_odBoxOk 4
      ⟨783, 784, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_35 :
    m9t08_07a_odBoxOk 4
      ⟨784, 785, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_36 :
    m9t08_07a_odBoxOk 4
      ⟨785, 786, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_37 :
    m9t08_07a_odBoxOk 4
      ⟨393, 394, 64, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_38 :
    m9t08_07a_odBoxOk 4
      ⟨394, 395, 64, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_39 :
    m9t08_07a_odBoxOk 4
      ⟨395, 396, 64, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_40 :
    m9t08_07a_odBoxOk 4
      ⟨396, 397, 64, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_41 :
    m9t08_07a_odBoxOk 4
      ⟨397, 398, 64, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_42 :
    m9t08_07a_odBoxOk 4
      ⟨398, 399, 64, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_43 :
    m9t08_07a_odBoxOk 4
      ⟨399, 401, 64, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_44 :
    m9t08_07a_odBoxOk 4
      ⟨401, 403, 64, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_45 :
    m9t08_07a_odBoxOk 4
      ⟨403, 405, 64, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_46 :
    m9t08_07a_odBoxOk 4
      ⟨405, 407, 64, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_47 :
    m9t08_07a_odBoxOk 4
      ⟨407, 409, 64, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_48 :
    m9t08_07a_odBoxOk 4
      ⟨409, 411, 64, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_49 :
    m9t08_07a_odBoxOk 4
      ⟨411, 413, 64, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_50 :
    m9t08_07a_odBoxOk 4
      ⟨413, 415, 64, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_51 :
    m9t08_07a_odBoxOk 4
      ⟨415, 419, 64, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_52 :
    m9t08_07a_odBoxOk 4
      ⟨419, 423, 64, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_53 :
    m9t08_07a_odBoxOk 4
      ⟨423, 427, 64, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_54 :
    m9t08_07a_odBoxOk 4
      ⟨427, 431, 64, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_55 :
    m9t08_07a_odBoxOk 4
      ⟨431, 435, 64, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_56 :
    m9t08_07a_odBoxOk 4
      ⟨435, 439, 64, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_57 :
    m9t08_07a_odBoxOk 4
      ⟨439, 443, 64, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_58 :
    m9t08_07a_odBoxOk 4
      ⟨443, 447, 64, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_59 :
    m9t08_07a_odBoxOk 4
      ⟨447, 451, 64, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_60 :
    m9t08_07a_odBoxOk 4
      ⟨451, 455, 64, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_61 :
    m9t08_07a_odBoxOk 4
      ⟨455, 459, 64, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_62 :
    m9t08_07a_odBoxOk 4
      ⟨459, 463, 64, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_63 :
    m9t08_07a_odBoxOk 4
      ⟨463, 467, 64, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_64 :
    m9t08_07a_odBoxOk 4
      ⟨467, 471, 64, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_65 :
    m9t08_07a_odBoxOk 4
      ⟨471, 475, 64, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_66 :
    m9t08_07a_odBoxOk 4
      ⟨475, 479, 64, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_67 :
    m9t08_07a_odBoxOk 4
      ⟨479, 487, 64, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_68 :
    m9t08_07a_odBoxOk 4
      ⟨487, 495, 64, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_69 :
    m9t08_07a_odBoxOk 4
      ⟨495, 503, 64, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_70 :
    m9t08_07a_odBoxOk 4
      ⟨503, 511, 64, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_71 :
    m9t08_07a_odBoxOk 4
      ⟨511, 519, 64, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_72 :
    m9t08_07a_odBoxOk 4
      ⟨519, 527, 64, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_73 :
    m9t08_07a_odBoxOk 4
      ⟨527, 535, 64, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_74 :
    m9t08_07a_odBoxOk 4
      ⟨535, 543, 64, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_75 :
    m9t08_07a_odBoxOk 4
      ⟨543, 551, 64, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_76 :
    m9t08_07a_odBoxOk 4
      ⟨551, 559, 64, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_77 :
    m9t08_07a_odBoxOk 4
      ⟨559, 563, 64, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_78 :
    m9t08_07a_odBoxOk 4
      ⟨563, 567, 64, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_79 :
    m9t08_07a_odBoxOk 4
      ⟨567, 571, 64, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_80 :
    m9t08_07a_odBoxOk 4
      ⟨571, 575, 64, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_81 :
    m9t08_07a_odBoxOk 4
      ⟨575, 579, 64, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_82 :
    m9t08_07a_odBoxOk 4
      ⟨579, 583, 64, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_83 :
    m9t08_07a_odBoxOk 4
      ⟨583, 587, 64, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_84 :
    m9t08_07a_odBoxOk 4
      ⟨587, 591, 64, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_85 :
    m9t08_07a_odBoxOk 4
      ⟨591, 595, 64, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_86 :
    m9t08_07a_odBoxOk 4
      ⟨595, 599, 64, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_87 :
    m9t08_07a_odBoxOk 4
      ⟨599, 603, 64, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_88 :
    m9t08_07a_odBoxOk 4
      ⟨603, 607, 64, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_89 :
    m9t08_07a_odBoxOk 4
      ⟨607, 611, 64, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_90 :
    m9t08_07a_odBoxOk 4
      ⟨611, 615, 64, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_91 :
    m9t08_07a_odBoxOk 4
      ⟨615, 619, 64, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_92 :
    m9t08_07a_odBoxOk 4
      ⟨619, 623, 64, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_93 :
    m9t08_07a_odBoxOk 4
      ⟨623, 627, 64, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_94 :
    m9t08_07a_odBoxOk 4
      ⟨627, 629, 64, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_95 :
    m9t08_07a_odBoxOk 4
      ⟨629, 631, 64, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_96 :
    m9t08_07a_odBoxOk 4
      ⟨631, 633, 64, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_97 :
    m9t08_07a_odBoxOk 4
      ⟨633, 635, 64, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_98 :
    m9t08_07a_odBoxOk 4
      ⟨635, 637, 64, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_99 :
    m9t08_07a_odBoxOk 4
      ⟨637, 639, 64, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_100 :
    m9t08_07a_odBoxOk 4
      ⟨639, 641, 64, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_101 :
    m9t08_07a_odBoxOk 4
      ⟨641, 643, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_102 :
    m9t08_07a_odBoxOk 4
      ⟨643, 645, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_103 :
    m9t08_07a_odBoxOk 4
      ⟨645, 647, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_104 :
    m9t08_07a_odBoxOk 4
      ⟨647, 649, 64, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_105 :
    m9t08_07a_odBoxOk 4
      ⟨649, 651, 64, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_106 :
    m9t08_07a_odBoxOk 4
      ⟨651, 652, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_107 :
    m9t08_07a_odBoxOk 4
      ⟨652, 653, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_108 :
    m9t08_07a_odBoxOk 4
      ⟨653, 654, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_109 :
    m9t08_07a_odBoxOk 4
      ⟨654, 655, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_110 :
    m9t08_07a_odBoxOk 4
      ⟨655, 656, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_111 :
    m9t08_07a_odBoxOk 4
      ⟨656, 657, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_112 :
    m9t08_07a_odBoxOk 4
      ⟨657, 658, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_113 :
    m9t08_07a_odBoxOk 4
      ⟨329, 330, 32, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_114 :
    m9t08_07a_odBoxOk 4
      ⟨330, 331, 32, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_115 :
    m9t08_07a_odBoxOk 4
      ⟨331, 332, 32, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_116 :
    m9t08_07a_odBoxOk 4
      ⟨332, 333, 32, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_117 :
    m9t08_07a_odBoxOk 4
      ⟨333, 334, 32, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_118 :
    m9t08_07a_odBoxOk 4
      ⟨334, 335, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_119 :
    m9t08_07a_odBoxOk 4
      ⟨335, 336, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_120 :
    m9t08_07a_odBoxOk 4
      ⟨336, 337, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_121 :
    m9t08_07a_odBoxOk 4
      ⟨337, 338, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_122 :
    m9t08_07a_odBoxOk 4
      ⟨338, 339, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_123 :
    m9t08_07a_odBoxOk 4
      ⟨339, 341, 32, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_124 :
    m9t08_07a_odBoxOk 4
      ⟨341, 343, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_125 :
    m9t08_07a_odBoxOk 4
      ⟨343, 345, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_126 :
    m9t08_07a_odBoxOk 4
      ⟨345, 347, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_127 :
    m9t08_07a_odBoxOk 4
      ⟨347, 349, 32, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_128 :
    m9t08_07a_odBoxOk 4
      ⟨349, 351, 32, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_129 :
    m9t08_07a_odBoxOk 4
      ⟨351, 353, 32, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_130 :
    m9t08_07a_odBoxOk 4
      ⟨353, 355, 32, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_131 :
    m9t08_07a_odBoxOk 4
      ⟨355, 357, 32, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_132 :
    m9t08_07a_odBoxOk 4
      ⟨357, 359, 32, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_133 :
    m9t08_07a_odBoxOk 4
      ⟨359, 363, 32, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_134 :
    m9t08_07a_odBoxOk 4
      ⟨363, 367, 32, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_135 :
    m9t08_07a_odBoxOk 4
      ⟨367, 371, 32, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_136 :
    m9t08_07a_odBoxOk 4
      ⟨371, 375, 32, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_137 :
    m9t08_07a_odBoxOk 4
      ⟨375, 379, 32, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_138 :
    m9t08_07a_odBoxOk 4
      ⟨379, 383, 32, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_139 :
    m9t08_07a_odBoxOk 4
      ⟨383, 387, 32, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_140 :
    m9t08_07a_odBoxOk 4
      ⟨387, 391, 32, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_141 :
    m9t08_07a_odBoxOk 4
      ⟨391, 395, 32, 48, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_142 :
    m9t08_07a_odBoxOk 4
      ⟨395, 399, 32, 48, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_143 :
    m9t08_07a_odBoxOk 4
      ⟨399, 403, 32, 48, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_144 :
    m9t08_07a_odBoxOk 4
      ⟨403, 407, 32, 48, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_145 :
    m9t08_07a_odBoxOk 4
      ⟨407, 415, 32, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_146 :
    m9t08_07a_odBoxOk 4
      ⟨415, 423, 32, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_147 :
    m9t08_07a_odBoxOk 4
      ⟨423, 431, 32, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_148 :
    m9t08_07a_odBoxOk 4
      ⟨431, 439, 32, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_149 :
    m9t08_07a_odBoxOk 4
      ⟨439, 447, 32, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_150 :
    m9t08_07a_odBoxOk 4
      ⟨447, 455, 32, 47, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_151 :
    m9t08_07a_odBoxOk 4
      ⟨455, 463, 32, 46, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_152 :
    m9t08_07a_odBoxOk 4
      ⟨463, 471, 32, 46, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_153 :
    m9t08_07a_odBoxOk 4
      ⟨471, 479, 32, 46, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_154 :
    m9t08_07a_odBoxOk 4
      ⟨479, 487, 32, 46, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_155 :
    m9t08_07a_odBoxOk 4
      ⟨487, 495, 32, 45, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_156 :
    m9t08_07a_odBoxOk 4
      ⟨495, 503, 32, 45, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_157 :
    m9t08_07a_odBoxOk 4
      ⟨503, 511, 32, 45, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_158 :
    m9t08_07a_odBoxOk 4
      ⟨511, 519, 32, 45, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_159 :
    m9t08_07a_odBoxOk 4
      ⟨519, 535, 32, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_160 :
    m9t08_07a_odBoxOk 4
      ⟨535, 551, 32, 44, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_161 :
    m9t08_07a_odBoxOk 4
      ⟨551, 567, 32, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_162 :
    m9t08_07a_odBoxOk 4
      ⟨567, 583, 32, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_163 :
    m9t08_07a_odBoxOk 4
      ⟨583, 599, 32, 42, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_164 :
    m9t08_07a_odBoxOk 4
      ⟨599, 615, 32, 42, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_165 :
    m9t08_07a_odBoxOk 4
      ⟨615, 631, 32, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_166 :
    m9t08_07a_odBoxOk 4
      ⟨631, 647, 32, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_167 :
    m9t08_07a_odBoxOk 4
      ⟨647, 663, 32, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_168 :
    m9t08_07a_odBoxOk 4
      ⟨663, 679, 32, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_169 :
    m9t08_07a_odBoxOk 4
      ⟨679, 695, 32, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_170 :
    m9t08_07a_odBoxOk 4
      ⟨695, 711, 32, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_171 :
    m9t08_07a_odBoxOk 4
      ⟨711, 727, 32, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_172 :
    m9t08_07a_odBoxOk 4
      ⟨727, 743, 32, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_173 :
    m9t08_07a_odBoxOk 4
      ⟨743, 759, 32, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_174 :
    m9t08_07a_odBoxOk 4
      ⟨759, 775, 32, 37, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_175 :
    m9t08_07a_odBoxOk 4
      ⟨775, 807, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_176 :
    m9t08_07a_odBoxOk 4
      ⟨807, 839, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_177 :
    m9t08_07a_odBoxOk 4
      ⟨839, 871, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_178 :
    m9t08_07a_odBoxOk 4
      ⟨871, 903, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_179 :
    m9t08_07a_odBoxOk 4
      ⟨903, 935, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_180 :
    m9t08_07a_odBoxOk 4
      ⟨935, 967, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_181 :
    m9t08_07a_odBoxOk 4
      ⟨967, 999, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_182 :
    m9t08_07a_odBoxOk 4
      ⟨999, 1031, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_183 :
    m9t08_07a_odBoxOk 4
      ⟨1031, 1063, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_184 :
    m9t08_07a_odBoxOk 4
      ⟨1063, 1095, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_185 :
    m9t08_07a_odBoxOk 4
      ⟨1095, 1127, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_186 :
    m9t08_07a_odBoxOk 4
      ⟨1127, 1159, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_187 :
    m9t08_07a_odBoxOk 4
      ⟨1159, 1191, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_188 :
    m9t08_07a_odBoxOk 4
      ⟨1191, 1223, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_189 :
    m9t08_07a_odBoxOk 4
      ⟨1223, 1255, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_190 :
    m9t08_07a_odBoxOk 4
      ⟨1255, 1287, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_191 :
    m9t08_07a_odBoxOk 4
      ⟨1287, 1319, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_192 :
    m9t08_07a_odBoxOk 4
      ⟨1319, 1351, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_193 :
    m9t08_07a_odBoxOk 4
      ⟨1351, 1415, 32, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_194 :
    m9t08_07a_odBoxOk 4
      ⟨1415, 1479, 32, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_195 :
    m9t08_07a_odBoxOk 4
      ⟨1479, 1543, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_196 :
    m9t08_07a_odBoxOk 4
      ⟨1543, 1607, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_197 :
    m9t08_07a_odBoxOk 4
      ⟨1607, 1671, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_198 :
    m9t08_07a_odBoxOk 4
      ⟨1671, 1735, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_199 :
    m9t08_07a_odBoxOk 4
      ⟨1735, 1799, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_200 :
    m9t08_07a_odBoxOk 4
      ⟨3598, 3719, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_201 :
    m9t08_07a_odBoxOk 4
      ⟨3719, 3840, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07a_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07a_pPos m9t08_07a_pNeg m9t08_07a_pPosCol m9t08_07a_pNegCol
      1032 1033 2799 2800 2000 4
      60 1
      451 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07a_pPos m9t08_07a_pNeg m9t08_07a_pPosCol m9t08_07a_pNegCol
      1032 1033 2799 2800 2000 4
      60 1
      5 1 (m9t08_07a_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_59 <|
  hr
private theorem m9t08_07a_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07a_pPos m9t08_07a_pNeg m9t08_07a_pPosCol m9t08_07a_pNegCol
      1032 1033 2799 2800 2000 4
      60 1
      336 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07a_pPos m9t08_07a_pNeg m9t08_07a_pPosCol m9t08_07a_pNegCol
      1032 1033 2799 2800 2000 4
      60 1
      451 64 (m9t08_07a_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_119 <|
  hr
private theorem m9t08_07a_od4_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07a_pPos m9t08_07a_pNeg m9t08_07a_pPosCol m9t08_07a_pNegCol
      1032 1033 2799 2800 2000 4
      60 1
      935 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07a_pPos m9t08_07a_pNeg m9t08_07a_pPosCol m9t08_07a_pNegCol
      1032 1033 2799 2800 2000 4
      60 1
      336 32 (m9t08_07a_od4_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_179 <|
  hr
private theorem m9t08_07a_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07a_pPos m9t08_07a_pNeg m9t08_07a_pPosCol m9t08_07a_pNegCol
      1032 1033 2799 2800 2000 4
      60 1
      935 32 m9t08_07a_od4_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07a_od4_201 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t08_07a_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07a_pPos m9t08_07a_pNeg m9t08_07a_pPosCol m9t08_07a_pNegCol
      1032 1033 2799 2800 2000 4
      60 1
      5 1 m9t08_07a_od4_boxes = true :=
  m9t08_07a_od4_ok_s0 <|
  m9t08_07a_od4_ok_s1 <|
  m9t08_07a_od4_ok_s2 <|
  m9t08_07a_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
