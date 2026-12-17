/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM7HiR2T600bbCore

/-!
# Mixed Odd Chunk 4 for `[0.514625,0.515]x[1.372625,1.37325]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m7hr2t6_00bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hr2t6_00bb_od4_0 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨80, 81, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_1 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨81, 83, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_2 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨83, 85, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_3 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨85, 87, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_4 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_5 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_6 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_7 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_8 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_9 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨92, 93, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_10 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_11 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_12 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_13 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_14 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_15 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_16 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_17 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_18 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_19 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨387, 388, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_20 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_21 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨389, 390, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_22 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨390, 391, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_23 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨391, 392, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_24 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨392, 393, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_25 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨393, 394, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_26 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨394, 395, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_27 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨395, 397, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_28 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨397, 399, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_29 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨399, 401, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_30 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨401, 403, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_31 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨403, 405, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_32 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨405, 407, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_33 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨407, 411, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_34 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨411, 415, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_35 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨415, 419, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_36 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨419, 423, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_37 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨423, 427, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_38 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨427, 431, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_39 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨431, 435, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_40 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨435, 439, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_41 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨439, 443, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_42 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨443, 451, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_43 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨451, 459, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_44 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨459, 467, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_45 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨467, 475, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_46 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨475, 483, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_47 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨483, 491, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_48 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨491, 499, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_49 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨499, 507, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_50 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨507, 515, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_51 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨515, 523, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_52 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨523, 531, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_53 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨531, 539, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_54 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨539, 547, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_55 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨547, 555, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_56 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨555, 563, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_57 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨563, 571, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_58 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨571, 579, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_59 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨579, 587, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_60 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨587, 595, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_61 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨595, 603, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_62 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨603, 611, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_63 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨611, 619, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_64 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨619, 627, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_65 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨627, 635, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_66 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨635, 643, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_67 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨643, 651, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_68 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨651, 659, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_69 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨659, 667, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_70 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨667, 675, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_71 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨675, 683, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_72 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨683, 691, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_73 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨691, 699, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_74 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨699, 707, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_75 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨707, 715, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_76 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨715, 723, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_77 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨723, 731, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_78 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨731, 739, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_79 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨739, 747, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_80 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨747, 755, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_81 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨755, 771, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_82 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨771, 787, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_83 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨787, 803, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_84 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨803, 819, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_85 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨819, 835, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_86 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨835, 851, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_87 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨851, 867, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_88 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨867, 883, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_89 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨883, 899, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_90 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨899, 915, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_91 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨915, 947, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_92 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨947, 979, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_93 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨979, 1011, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_94 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨1011, 1043, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_95 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨1043, 1075, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_96 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨1075, 1107, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_97 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨1107, 1139, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_98 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨1139, 1171, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_99 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨1171, 1203, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_100 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨1203, 1267, 64, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_101 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨1267, 1331, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_102 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨1331, 1395, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_103 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨1395, 1459, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_104 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨1459, 1523, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_105 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨1523, 1587, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_106 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨1587, 1651, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_107 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨1651, 1715, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_108 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨1715, 1779, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_109 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨1779, 1907, 64, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_110 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨1907, 2035, 64, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_111 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨2035, 2163, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_112 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨2163, 2291, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_113 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨2291, 2419, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_114 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨2419, 2547, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_115 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨2547, 2675, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_116 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨2675, 2803, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_117 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨2803, 2931, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_118 :
    m7hr2t6_00bb_odBoxOk 4
      ⟨2931, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t6_00bb_pPos m7hr2t6_00bb_pNeg m7hr2t6_00bb_pPosCol m7hr2t6_00bb_pNegCol
      4117 4120 10981 10986 8000 4
      48 1
      587 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t6_00bb_pPos m7hr2t6_00bb_pNeg m7hr2t6_00bb_pPosCol m7hr2t6_00bb_pNegCol
      4117 4120 10981 10986 8000 4
      48 1
      5 1 (m7hr2t6_00bb_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_59 <|
  hr
private theorem m7hr2t6_00bb_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t6_00bb_pPos m7hr2t6_00bb_pNeg m7hr2t6_00bb_pPosCol m7hr2t6_00bb_pNegCol
      4117 4120 10981 10986 8000 4
      48 1
      587 64 m7hr2t6_00bb_od4_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od4_118 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hr2t6_00bb_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t6_00bb_pPos m7hr2t6_00bb_pNeg m7hr2t6_00bb_pPosCol m7hr2t6_00bb_pNegCol
      4117 4120 10981 10986 8000 4
      48 1
      5 1 m7hr2t6_00bb_od4_boxes = true :=
  m7hr2t6_00bb_od4_ok_s0 <|
  m7hr2t6_00bb_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
