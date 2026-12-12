/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S2T0700aCore

/-!
# Mixed Odd Chunk 1 for `[0.5177,0.51805]x[1.3955,1.396]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `b6s2t7_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s2t7_00a_od1_0 :
    b6s2t7_00a_odBoxOk 1
      ⟨128, 129, 64, 46, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_1 :
    b6s2t7_00a_odBoxOk 1
      ⟨129, 131, 64, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_2 :
    b6s2t7_00a_odBoxOk 1
      ⟨131, 135, 64, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_3 :
    b6s2t7_00a_odBoxOk 1
      ⟨135, 143, 64, 46, 11, 4, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_4 :
    b6s2t7_00a_odBoxOk 1
      ⟨143, 151, 64, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_5 :
    b6s2t7_00a_odBoxOk 1
      ⟨151, 159, 64, 46, 9, 3, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_6 :
    b6s2t7_00a_odBoxOk 1
      ⟨159, 167, 64, 46, 9, 3, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_7 :
    b6s2t7_00a_odBoxOk 1
      ⟨167, 175, 64, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_8 :
    b6s2t7_00a_odBoxOk 1
      ⟨175, 183, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_9 :
    b6s2t7_00a_odBoxOk 1
      ⟨183, 191, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_10 :
    b6s2t7_00a_odBoxOk 1
      ⟨191, 199, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_11 :
    b6s2t7_00a_odBoxOk 1
      ⟨199, 207, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_12 :
    b6s2t7_00a_odBoxOk 1
      ⟨207, 215, 64, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_13 :
    b6s2t7_00a_odBoxOk 1
      ⟨215, 223, 64, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_14 :
    b6s2t7_00a_odBoxOk 1
      ⟨223, 231, 64, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_15 :
    b6s2t7_00a_odBoxOk 1
      ⟨231, 239, 64, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_16 :
    b6s2t7_00a_odBoxOk 1
      ⟨239, 247, 64, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_17 :
    b6s2t7_00a_odBoxOk 1
      ⟨247, 255, 64, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_18 :
    b6s2t7_00a_odBoxOk 1
      ⟨255, 263, 64, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_19 :
    b6s2t7_00a_odBoxOk 1
      ⟨263, 271, 64, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_20 :
    b6s2t7_00a_odBoxOk 1
      ⟨271, 279, 64, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_21 :
    b6s2t7_00a_odBoxOk 1
      ⟨279, 287, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_22 :
    b6s2t7_00a_odBoxOk 1
      ⟨287, 295, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_23 :
    b6s2t7_00a_odBoxOk 1
      ⟨295, 303, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_24 :
    b6s2t7_00a_odBoxOk 1
      ⟨303, 311, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_25 :
    b6s2t7_00a_odBoxOk 1
      ⟨311, 319, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_26 :
    b6s2t7_00a_odBoxOk 1
      ⟨319, 327, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_27 :
    b6s2t7_00a_odBoxOk 1
      ⟨327, 335, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_28 :
    b6s2t7_00a_odBoxOk 1
      ⟨335, 343, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_29 :
    b6s2t7_00a_odBoxOk 1
      ⟨343, 351, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_30 :
    b6s2t7_00a_odBoxOk 1
      ⟨351, 359, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_31 :
    b6s2t7_00a_odBoxOk 1
      ⟨359, 367, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_32 :
    b6s2t7_00a_odBoxOk 1
      ⟨367, 375, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_33 :
    b6s2t7_00a_odBoxOk 1
      ⟨375, 383, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_34 :
    b6s2t7_00a_odBoxOk 1
      ⟨383, 391, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_35 :
    b6s2t7_00a_odBoxOk 1
      ⟨391, 399, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_36 :
    b6s2t7_00a_odBoxOk 1
      ⟨399, 407, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_37 :
    b6s2t7_00a_odBoxOk 1
      ⟨407, 415, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_38 :
    b6s2t7_00a_odBoxOk 1
      ⟨415, 423, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_39 :
    b6s2t7_00a_odBoxOk 1
      ⟨423, 431, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_40 :
    b6s2t7_00a_odBoxOk 1
      ⟨431, 439, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_41 :
    b6s2t7_00a_odBoxOk 1
      ⟨439, 447, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_42 :
    b6s2t7_00a_odBoxOk 1
      ⟨447, 455, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_43 :
    b6s2t7_00a_odBoxOk 1
      ⟨455, 463, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_44 :
    b6s2t7_00a_odBoxOk 1
      ⟨463, 471, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_45 :
    b6s2t7_00a_odBoxOk 1
      ⟨471, 479, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_46 :
    b6s2t7_00a_odBoxOk 1
      ⟨479, 487, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_47 :
    b6s2t7_00a_odBoxOk 1
      ⟨487, 495, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_48 :
    b6s2t7_00a_odBoxOk 1
      ⟨495, 503, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_49 :
    b6s2t7_00a_odBoxOk 1
      ⟨503, 511, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_50 :
    b6s2t7_00a_odBoxOk 1
      ⟨511, 519, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_51 :
    b6s2t7_00a_odBoxOk 1
      ⟨519, 527, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_52 :
    b6s2t7_00a_odBoxOk 1
      ⟨527, 535, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_53 :
    b6s2t7_00a_odBoxOk 1
      ⟨535, 539, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_54 :
    b6s2t7_00a_odBoxOk 1
      ⟨539, 543, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_55 :
    b6s2t7_00a_odBoxOk 1
      ⟨543, 547, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_56 :
    b6s2t7_00a_odBoxOk 1
      ⟨547, 551, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_57 :
    b6s2t7_00a_odBoxOk 1
      ⟨551, 555, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_58 :
    b6s2t7_00a_odBoxOk 1
      ⟨555, 559, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_59 :
    b6s2t7_00a_odBoxOk 1
      ⟨559, 563, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_60 :
    b6s2t7_00a_odBoxOk 1
      ⟨563, 567, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_61 :
    b6s2t7_00a_odBoxOk 1
      ⟨567, 571, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_62 :
    b6s2t7_00a_odBoxOk 1
      ⟨571, 575, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_63 :
    b6s2t7_00a_odBoxOk 1
      ⟨575, 579, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_64 :
    b6s2t7_00a_odBoxOk 1
      ⟨579, 583, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_65 :
    b6s2t7_00a_odBoxOk 1
      ⟨583, 587, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_66 :
    b6s2t7_00a_odBoxOk 1
      ⟨587, 591, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_67 :
    b6s2t7_00a_odBoxOk 1
      ⟨591, 595, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_68 :
    b6s2t7_00a_odBoxOk 1
      ⟨595, 599, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_69 :
    b6s2t7_00a_odBoxOk 1
      ⟨599, 603, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_70 :
    b6s2t7_00a_odBoxOk 1
      ⟨603, 607, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_71 :
    b6s2t7_00a_odBoxOk 1
      ⟨607, 611, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_72 :
    b6s2t7_00a_odBoxOk 1
      ⟨611, 615, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_73 :
    b6s2t7_00a_odBoxOk 1
      ⟨615, 619, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_74 :
    b6s2t7_00a_odBoxOk 1
      ⟨619, 623, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_75 :
    b6s2t7_00a_odBoxOk 1
      ⟨623, 627, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_76 :
    b6s2t7_00a_odBoxOk 1
      ⟨627, 635, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_77 :
    b6s2t7_00a_odBoxOk 1
      ⟨635, 643, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_78 :
    b6s2t7_00a_odBoxOk 1
      ⟨643, 651, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_79 :
    b6s2t7_00a_odBoxOk 1
      ⟨651, 659, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_80 :
    b6s2t7_00a_odBoxOk 1
      ⟨659, 667, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_81 :
    b6s2t7_00a_odBoxOk 1
      ⟨667, 675, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_82 :
    b6s2t7_00a_odBoxOk 1
      ⟨675, 683, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_83 :
    b6s2t7_00a_odBoxOk 1
      ⟨683, 691, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_84 :
    b6s2t7_00a_odBoxOk 1
      ⟨691, 699, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_85 :
    b6s2t7_00a_odBoxOk 1
      ⟨699, 707, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_86 :
    b6s2t7_00a_odBoxOk 1
      ⟨707, 715, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_87 :
    b6s2t7_00a_odBoxOk 1
      ⟨715, 723, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_88 :
    b6s2t7_00a_odBoxOk 1
      ⟨723, 739, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_89 :
    b6s2t7_00a_odBoxOk 1
      ⟨739, 755, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_90 :
    b6s2t7_00a_odBoxOk 1
      ⟨755, 771, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_91 :
    b6s2t7_00a_odBoxOk 1
      ⟨771, 787, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_92 :
    b6s2t7_00a_odBoxOk 1
      ⟨787, 803, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_93 :
    b6s2t7_00a_odBoxOk 1
      ⟨803, 819, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_94 :
    b6s2t7_00a_odBoxOk 1
      ⟨819, 835, 64, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_95 :
    b6s2t7_00a_odBoxOk 1
      ⟨835, 851, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_96 :
    b6s2t7_00a_odBoxOk 1
      ⟨851, 867, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_97 :
    b6s2t7_00a_odBoxOk 1
      ⟨867, 883, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_98 :
    b6s2t7_00a_odBoxOk 1
      ⟨883, 899, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_99 :
    b6s2t7_00a_odBoxOk 1
      ⟨899, 915, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_100 :
    b6s2t7_00a_odBoxOk 1
      ⟨915, 947, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_101 :
    b6s2t7_00a_odBoxOk 1
      ⟨947, 979, 64, 34, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_102 :
    b6s2t7_00a_odBoxOk 1
      ⟨979, 1011, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_103 :
    b6s2t7_00a_odBoxOk 1
      ⟨1011, 1043, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_104 :
    b6s2t7_00a_odBoxOk 1
      ⟨1043, 1075, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_105 :
    b6s2t7_00a_odBoxOk 1
      ⟨1075, 1107, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_106 :
    b6s2t7_00a_odBoxOk 1
      ⟨1107, 1139, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_107 :
    b6s2t7_00a_odBoxOk 1
      ⟨1139, 1171, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_108 :
    b6s2t7_00a_odBoxOk 1
      ⟨1171, 1203, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_109 :
    b6s2t7_00a_odBoxOk 1
      ⟨1203, 1235, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_110 :
    b6s2t7_00a_odBoxOk 1
      ⟨1235, 1267, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_111 :
    b6s2t7_00a_odBoxOk 1
      ⟨1267, 1299, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_112 :
    b6s2t7_00a_odBoxOk 1
      ⟨1299, 1363, 64, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_113 :
    b6s2t7_00a_odBoxOk 1
      ⟨1363, 1427, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_114 :
    b6s2t7_00a_odBoxOk 1
      ⟨1427, 1491, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_115 :
    b6s2t7_00a_odBoxOk 1
      ⟨1491, 1555, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_116 :
    b6s2t7_00a_odBoxOk 1
      ⟨1555, 1619, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_117 :
    b6s2t7_00a_odBoxOk 1
      ⟨1619, 1683, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_118 :
    b6s2t7_00a_odBoxOk 1
      ⟨1683, 1747, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_119 :
    b6s2t7_00a_odBoxOk 1
      ⟨1747, 1811, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_120 :
    b6s2t7_00a_odBoxOk 1
      ⟨1811, 1875, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_121 :
    b6s2t7_00a_odBoxOk 1
      ⟨1875, 1939, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_122 :
    b6s2t7_00a_odBoxOk 1
      ⟨1939, 2003, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_123 :
    b6s2t7_00a_odBoxOk 1
      ⟨2003, 2067, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_124 :
    b6s2t7_00a_odBoxOk 1
      ⟨2067, 2131, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_125 :
    b6s2t7_00a_odBoxOk 1
      ⟨2131, 2259, 64, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_126 :
    b6s2t7_00a_odBoxOk 1
      ⟨2259, 2387, 64, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_127 :
    b6s2t7_00a_odBoxOk 1
      ⟨2387, 2515, 64, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_128 :
    b6s2t7_00a_odBoxOk 1
      ⟨2515, 2643, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_129 :
    b6s2t7_00a_odBoxOk 1
      ⟨2643, 2771, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_130 :
    b6s2t7_00a_odBoxOk 1
      ⟨2771, 2899, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_131 :
    b6s2t7_00a_odBoxOk 1
      ⟨2899, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00a_pPos b6s2t7_00a_pNeg b6s2t7_00a_pPosCol b6s2t7_00a_pNegCol
      10354 10361 27910 27920 20000 1
      48 1
      563 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00a_pPos b6s2t7_00a_pNeg b6s2t7_00a_pPosCol b6s2t7_00a_pNegCol
      10354 10361 27910 27920 20000 1
      48 1
      2 1 (b6s2t7_00a_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_59 <|
  hr
private theorem b6s2t7_00a_od1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00a_pPos b6s2t7_00a_pNeg b6s2t7_00a_pPosCol b6s2t7_00a_pNegCol
      10354 10361 27910 27920 20000 1
      48 1
      1811 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00a_pPos b6s2t7_00a_pNeg b6s2t7_00a_pPosCol b6s2t7_00a_pNegCol
      10354 10361 27910 27920 20000 1
      48 1
      563 64 (b6s2t7_00a_od1_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_119 <|
  hr
private theorem b6s2t7_00a_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00a_pPos b6s2t7_00a_pNeg b6s2t7_00a_pPosCol b6s2t7_00a_pNegCol
      10354 10361 27910 27920 20000 1
      48 1
      1811 64 b6s2t7_00a_od1_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od1_131 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6s2t7_00a_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00a_pPos b6s2t7_00a_pNeg b6s2t7_00a_pPosCol b6s2t7_00a_pNegCol
      10354 10361 27910 27920 20000 1
      48 1
      2 1 b6s2t7_00a_od1_boxes = true :=
  b6s2t7_00a_od1_ok_s0 <|
  b6s2t7_00a_od1_ok_s1 <|
  b6s2t7_00a_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
