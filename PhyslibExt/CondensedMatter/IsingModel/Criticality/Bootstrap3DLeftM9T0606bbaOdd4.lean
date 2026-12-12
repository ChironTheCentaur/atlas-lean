/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0606bbaCore

/-!
# Mixed Odd Chunk 4 for `[0.51675,0.517]x[1.395,1.39525]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9t06_06bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06_06bba_od4_0 :
    m9t06_06bba_odBoxOk 4
      ⟨160, 161, 32, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_1 :
    m9t06_06bba_odBoxOk 4
      ⟨161, 163, 32, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_2 :
    m9t06_06bba_odBoxOk 4
      ⟨163, 165, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_3 :
    m9t06_06bba_odBoxOk 4
      ⟨165, 167, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_4 :
    m9t06_06bba_odBoxOk 4
      ⟨167, 169, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_5 :
    m9t06_06bba_odBoxOk 4
      ⟨169, 171, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_6 :
    m9t06_06bba_odBoxOk 4
      ⟨171, 173, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_7 :
    m9t06_06bba_odBoxOk 4
      ⟨173, 175, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_8 :
    m9t06_06bba_odBoxOk 4
      ⟨175, 177, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_9 :
    m9t06_06bba_odBoxOk 4
      ⟨177, 179, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_10 :
    m9t06_06bba_odBoxOk 4
      ⟨179, 181, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_11 :
    m9t06_06bba_odBoxOk 4
      ⟨181, 183, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_12 :
    m9t06_06bba_odBoxOk 4
      ⟨183, 184, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_13 :
    m9t06_06bba_odBoxOk 4
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_14 :
    m9t06_06bba_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_15 :
    m9t06_06bba_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_16 :
    m9t06_06bba_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_17 :
    m9t06_06bba_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_18 :
    m9t06_06bba_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_19 :
    m9t06_06bba_odBoxOk 4
      ⟨190, 191, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_20 :
    m9t06_06bba_odBoxOk 4
      ⟨191, 192, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_21 :
    m9t06_06bba_odBoxOk 4
      ⟨192, 193, 32, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_22 :
    m9t06_06bba_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_23 :
    m9t06_06bba_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_24 :
    m9t06_06bba_odBoxOk 4
      ⟨388, 389, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_25 :
    m9t06_06bba_odBoxOk 4
      ⟨389, 390, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_26 :
    m9t06_06bba_odBoxOk 4
      ⟨780, 781, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_27 :
    m9t06_06bba_odBoxOk 4
      ⟨781, 782, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_28 :
    m9t06_06bba_odBoxOk 4
      ⟨782, 783, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_29 :
    m9t06_06bba_odBoxOk 4
      ⟨783, 784, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_30 :
    m9t06_06bba_odBoxOk 4
      ⟨784, 785, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_31 :
    m9t06_06bba_odBoxOk 4
      ⟨785, 786, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_32 :
    m9t06_06bba_odBoxOk 4
      ⟨393, 394, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_33 :
    m9t06_06bba_odBoxOk 4
      ⟨394, 395, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_34 :
    m9t06_06bba_odBoxOk 4
      ⟨395, 396, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_35 :
    m9t06_06bba_odBoxOk 4
      ⟨396, 397, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_36 :
    m9t06_06bba_odBoxOk 4
      ⟨397, 399, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_37 :
    m9t06_06bba_odBoxOk 4
      ⟨399, 401, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_38 :
    m9t06_06bba_odBoxOk 4
      ⟨401, 403, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_39 :
    m9t06_06bba_odBoxOk 4
      ⟨403, 405, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_40 :
    m9t06_06bba_odBoxOk 4
      ⟨405, 407, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_41 :
    m9t06_06bba_odBoxOk 4
      ⟨407, 409, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_42 :
    m9t06_06bba_odBoxOk 4
      ⟨409, 413, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_43 :
    m9t06_06bba_odBoxOk 4
      ⟨413, 417, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_44 :
    m9t06_06bba_odBoxOk 4
      ⟨417, 421, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_45 :
    m9t06_06bba_odBoxOk 4
      ⟨421, 425, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_46 :
    m9t06_06bba_odBoxOk 4
      ⟨425, 429, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_47 :
    m9t06_06bba_odBoxOk 4
      ⟨429, 433, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_48 :
    m9t06_06bba_odBoxOk 4
      ⟨433, 437, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_49 :
    m9t06_06bba_odBoxOk 4
      ⟨437, 441, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_50 :
    m9t06_06bba_odBoxOk 4
      ⟨441, 449, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_51 :
    m9t06_06bba_odBoxOk 4
      ⟨449, 457, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_52 :
    m9t06_06bba_odBoxOk 4
      ⟨457, 465, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_53 :
    m9t06_06bba_odBoxOk 4
      ⟨465, 473, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_54 :
    m9t06_06bba_odBoxOk 4
      ⟨473, 481, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_55 :
    m9t06_06bba_odBoxOk 4
      ⟨481, 489, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_56 :
    m9t06_06bba_odBoxOk 4
      ⟨489, 497, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_57 :
    m9t06_06bba_odBoxOk 4
      ⟨497, 505, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_58 :
    m9t06_06bba_odBoxOk 4
      ⟨505, 513, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_59 :
    m9t06_06bba_odBoxOk 4
      ⟨513, 521, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_60 :
    m9t06_06bba_odBoxOk 4
      ⟨521, 529, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_61 :
    m9t06_06bba_odBoxOk 4
      ⟨529, 537, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_62 :
    m9t06_06bba_odBoxOk 4
      ⟨537, 545, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_63 :
    m9t06_06bba_odBoxOk 4
      ⟨545, 553, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_64 :
    m9t06_06bba_odBoxOk 4
      ⟨553, 561, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_65 :
    m9t06_06bba_odBoxOk 4
      ⟨561, 569, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_66 :
    m9t06_06bba_odBoxOk 4
      ⟨569, 577, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_67 :
    m9t06_06bba_odBoxOk 4
      ⟨577, 585, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_68 :
    m9t06_06bba_odBoxOk 4
      ⟨585, 593, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_69 :
    m9t06_06bba_odBoxOk 4
      ⟨593, 601, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_70 :
    m9t06_06bba_odBoxOk 4
      ⟨601, 609, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_71 :
    m9t06_06bba_odBoxOk 4
      ⟨609, 617, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_72 :
    m9t06_06bba_odBoxOk 4
      ⟨617, 621, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_73 :
    m9t06_06bba_odBoxOk 4
      ⟨621, 625, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_74 :
    m9t06_06bba_odBoxOk 4
      ⟨625, 629, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_75 :
    m9t06_06bba_odBoxOk 4
      ⟨629, 633, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_76 :
    m9t06_06bba_odBoxOk 4
      ⟨633, 637, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_77 :
    m9t06_06bba_odBoxOk 4
      ⟨637, 641, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_78 :
    m9t06_06bba_odBoxOk 4
      ⟨641, 645, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_79 :
    m9t06_06bba_odBoxOk 4
      ⟨645, 649, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_80 :
    m9t06_06bba_odBoxOk 4
      ⟨649, 653, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_81 :
    m9t06_06bba_odBoxOk 4
      ⟨653, 657, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_82 :
    m9t06_06bba_odBoxOk 4
      ⟨657, 659, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_83 :
    m9t06_06bba_odBoxOk 4
      ⟨659, 661, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_84 :
    m9t06_06bba_odBoxOk 4
      ⟨661, 663, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_85 :
    m9t06_06bba_odBoxOk 4
      ⟨663, 665, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_86 :
    m9t06_06bba_odBoxOk 4
      ⟨665, 667, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_87 :
    m9t06_06bba_odBoxOk 4
      ⟨667, 669, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_88 :
    m9t06_06bba_odBoxOk 4
      ⟨669, 671, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_89 :
    m9t06_06bba_odBoxOk 4
      ⟨671, 673, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_90 :
    m9t06_06bba_odBoxOk 4
      ⟨673, 675, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_91 :
    m9t06_06bba_odBoxOk 4
      ⟨675, 677, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_92 :
    m9t06_06bba_odBoxOk 4
      ⟨677, 679, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_93 :
    m9t06_06bba_odBoxOk 4
      ⟨679, 681, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_94 :
    m9t06_06bba_odBoxOk 4
      ⟨681, 683, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_95 :
    m9t06_06bba_odBoxOk 4
      ⟨683, 685, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_96 :
    m9t06_06bba_odBoxOk 4
      ⟨685, 687, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_97 :
    m9t06_06bba_odBoxOk 4
      ⟨687, 689, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_98 :
    m9t06_06bba_odBoxOk 4
      ⟨689, 693, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_99 :
    m9t06_06bba_odBoxOk 4
      ⟨693, 697, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_100 :
    m9t06_06bba_odBoxOk 4
      ⟨697, 701, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_101 :
    m9t06_06bba_odBoxOk 4
      ⟨701, 705, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_102 :
    m9t06_06bba_odBoxOk 4
      ⟨705, 709, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_103 :
    m9t06_06bba_odBoxOk 4
      ⟨709, 713, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_104 :
    m9t06_06bba_odBoxOk 4
      ⟨713, 717, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_105 :
    m9t06_06bba_odBoxOk 4
      ⟨717, 721, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_106 :
    m9t06_06bba_odBoxOk 4
      ⟨721, 729, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_107 :
    m9t06_06bba_odBoxOk 4
      ⟨729, 737, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_108 :
    m9t06_06bba_odBoxOk 4
      ⟨737, 745, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_109 :
    m9t06_06bba_odBoxOk 4
      ⟨745, 753, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_110 :
    m9t06_06bba_odBoxOk 4
      ⟨753, 761, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_111 :
    m9t06_06bba_odBoxOk 4
      ⟨761, 769, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_112 :
    m9t06_06bba_odBoxOk 4
      ⟨769, 777, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_113 :
    m9t06_06bba_odBoxOk 4
      ⟨777, 785, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_114 :
    m9t06_06bba_odBoxOk 4
      ⟨785, 793, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_115 :
    m9t06_06bba_odBoxOk 4
      ⟨793, 801, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_116 :
    m9t06_06bba_odBoxOk 4
      ⟨801, 817, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_117 :
    m9t06_06bba_odBoxOk 4
      ⟨817, 833, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_118 :
    m9t06_06bba_odBoxOk 4
      ⟨833, 849, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_119 :
    m9t06_06bba_odBoxOk 4
      ⟨849, 865, 64, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_120 :
    m9t06_06bba_odBoxOk 4
      ⟨865, 881, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_121 :
    m9t06_06bba_odBoxOk 4
      ⟨881, 897, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_122 :
    m9t06_06bba_odBoxOk 4
      ⟨897, 913, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_123 :
    m9t06_06bba_odBoxOk 4
      ⟨913, 929, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_124 :
    m9t06_06bba_odBoxOk 4
      ⟨929, 945, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_125 :
    m9t06_06bba_odBoxOk 4
      ⟨945, 961, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_126 :
    m9t06_06bba_odBoxOk 4
      ⟨961, 977, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_127 :
    m9t06_06bba_odBoxOk 4
      ⟨977, 993, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_128 :
    m9t06_06bba_odBoxOk 4
      ⟨993, 1025, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_129 :
    m9t06_06bba_odBoxOk 4
      ⟨1025, 1057, 64, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_130 :
    m9t06_06bba_odBoxOk 4
      ⟨1057, 1089, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_131 :
    m9t06_06bba_odBoxOk 4
      ⟨1089, 1121, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_132 :
    m9t06_06bba_odBoxOk 4
      ⟨1121, 1153, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_133 :
    m9t06_06bba_odBoxOk 4
      ⟨1153, 1185, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_134 :
    m9t06_06bba_odBoxOk 4
      ⟨1185, 1217, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_135 :
    m9t06_06bba_odBoxOk 4
      ⟨1217, 1249, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_136 :
    m9t06_06bba_odBoxOk 4
      ⟨1249, 1281, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_137 :
    m9t06_06bba_odBoxOk 4
      ⟨1281, 1313, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_138 :
    m9t06_06bba_odBoxOk 4
      ⟨1313, 1345, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_139 :
    m9t06_06bba_odBoxOk 4
      ⟨1345, 1377, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_140 :
    m9t06_06bba_odBoxOk 4
      ⟨1377, 1409, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_141 :
    m9t06_06bba_odBoxOk 4
      ⟨1409, 1441, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_142 :
    m9t06_06bba_odBoxOk 4
      ⟨1441, 1473, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_143 :
    m9t06_06bba_odBoxOk 4
      ⟨1473, 1537, 64, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_144 :
    m9t06_06bba_odBoxOk 4
      ⟨1537, 1601, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_145 :
    m9t06_06bba_odBoxOk 4
      ⟨1601, 1665, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_146 :
    m9t06_06bba_odBoxOk 4
      ⟨1665, 1729, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_147 :
    m9t06_06bba_odBoxOk 4
      ⟨1729, 1793, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_148 :
    m9t06_06bba_odBoxOk 4
      ⟨1793, 1857, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_149 :
    m9t06_06bba_odBoxOk 4
      ⟨1857, 1921, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_150 :
    m9t06_06bba_odBoxOk 4
      ⟨1921, 1985, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_151 :
    m9t06_06bba_odBoxOk 4
      ⟨1985, 2049, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_152 :
    m9t06_06bba_odBoxOk 4
      ⟨2049, 2113, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_153 :
    m9t06_06bba_odBoxOk 4
      ⟨2113, 2177, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_154 :
    m9t06_06bba_odBoxOk 4
      ⟨2177, 2241, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_155 :
    m9t06_06bba_odBoxOk 4
      ⟨2241, 2305, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_156 :
    m9t06_06bba_odBoxOk 4
      ⟨2305, 2369, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_157 :
    m9t06_06bba_odBoxOk 4
      ⟨2369, 2433, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_158 :
    m9t06_06bba_odBoxOk 4
      ⟨2433, 2497, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_159 :
    m9t06_06bba_odBoxOk 4
      ⟨2497, 2561, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_160 :
    m9t06_06bba_odBoxOk 4
      ⟨2561, 2689, 64, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_161 :
    m9t06_06bba_odBoxOk 4
      ⟨2689, 2817, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_162 :
    m9t06_06bba_odBoxOk 4
      ⟨5634, 5889, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_163 :
    m9t06_06bba_odBoxOk 4
      ⟨5889, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_06bba_pPos m9t06_06bba_pNeg m9t06_06bba_pPosCol m9t06_06bba_pNegCol
      2067 2068 5580 5581 4000 4
      48 1
      521 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_06bba_pPos m9t06_06bba_pNeg m9t06_06bba_pPosCol m9t06_06bba_pNegCol
      2067 2068 5580 5581 4000 4
      48 1
      5 1 (m9t06_06bba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_59 <|
  hr
private theorem m9t06_06bba_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_06bba_pPos m9t06_06bba_pNeg m9t06_06bba_pPosCol m9t06_06bba_pNegCol
      2067 2068 5580 5581 4000 4
      48 1
      865 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_06bba_pPos m9t06_06bba_pNeg m9t06_06bba_pPosCol m9t06_06bba_pNegCol
      2067 2068 5580 5581 4000 4
      48 1
      521 64 (m9t06_06bba_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_119 <|
  hr
private theorem m9t06_06bba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_06bba_pPos m9t06_06bba_pNeg m9t06_06bba_pPosCol m9t06_06bba_pNegCol
      2067 2068 5580 5581 4000 4
      48 1
      865 64 m9t06_06bba_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od4_163 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t06_06bba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_06bba_pPos m9t06_06bba_pNeg m9t06_06bba_pPosCol m9t06_06bba_pNegCol
      2067 2068 5580 5581 4000 4
      48 1
      5 1 m9t06_06bba_od4_boxes = true :=
  m9t06_06bba_od4_ok_s0 <|
  m9t06_06bba_od4_ok_s1 <|
  m9t06_06bba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
