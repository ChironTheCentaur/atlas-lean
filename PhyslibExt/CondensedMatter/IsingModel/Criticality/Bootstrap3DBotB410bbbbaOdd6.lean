/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbbbaCore

/-!
# Mixed Odd Chunk 6 for `[0.51805,0.5184]x[1.37375,1.374375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b4_10bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_10bbbba_od6_0 :
    b4_10bbbba_odBoxOk 6
      ⟨112, 113, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_1 :
    b4_10bbbba_odBoxOk 6
      ⟨113, 114, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_2 :
    b4_10bbbba_odBoxOk 6
      ⟨114, 115, 16, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_3 :
    b4_10bbbba_odBoxOk 6
      ⟨230, 231, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_4 :
    b4_10bbbba_odBoxOk 6
      ⟨231, 232, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_5 :
    b4_10bbbba_odBoxOk 6
      ⟨232, 233, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_6 :
    b4_10bbbba_odBoxOk 6
      ⟨233, 234, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_7 :
    b4_10bbbba_odBoxOk 6
      ⟨234, 235, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_8 :
    b4_10bbbba_odBoxOk 6
      ⟨235, 236, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_9 :
    b4_10bbbba_odBoxOk 6
      ⟨236, 237, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_10 :
    b4_10bbbba_odBoxOk 6
      ⟨237, 238, 32, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_11 :
    b4_10bbbba_odBoxOk 6
      ⟨476, 477, 64, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_12 :
    b4_10bbbba_odBoxOk 6
      ⟨477, 478, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_13 :
    b4_10bbbba_odBoxOk 6
      ⟨478, 479, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_14 :
    b4_10bbbba_odBoxOk 6
      ⟨479, 480, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_15 :
    b4_10bbbba_odBoxOk 6
      ⟨480, 481, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_16 :
    b4_10bbbba_odBoxOk 6
      ⟨481, 482, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_17 :
    b4_10bbbba_odBoxOk 6
      ⟨964, 965, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_18 :
    b4_10bbbba_odBoxOk 6
      ⟨965, 966, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_19 :
    b4_10bbbba_odBoxOk 6
      ⟨966, 967, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_20 :
    b4_10bbbba_odBoxOk 6
      ⟨967, 968, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_21 :
    b4_10bbbba_odBoxOk 6
      ⟨968, 969, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_22 :
    b4_10bbbba_odBoxOk 6
      ⟨969, 970, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_23 :
    b4_10bbbba_odBoxOk 6
      ⟨970, 971, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_24 :
    b4_10bbbba_odBoxOk 6
      ⟨971, 972, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_25 :
    b4_10bbbba_odBoxOk 6
      ⟨972, 973, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_26 :
    b4_10bbbba_odBoxOk 6
      ⟨973, 974, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_27 :
    b4_10bbbba_odBoxOk 6
      ⟨974, 975, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_28 :
    b4_10bbbba_odBoxOk 6
      ⟨975, 976, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_29 :
    b4_10bbbba_odBoxOk 6
      ⟨488, 489, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_30 :
    b4_10bbbba_odBoxOk 6
      ⟨489, 490, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_31 :
    b4_10bbbba_odBoxOk 6
      ⟨490, 491, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_32 :
    b4_10bbbba_odBoxOk 6
      ⟨491, 492, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_33 :
    b4_10bbbba_odBoxOk 6
      ⟨492, 493, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_34 :
    b4_10bbbba_odBoxOk 6
      ⟨493, 494, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_35 :
    b4_10bbbba_odBoxOk 6
      ⟨494, 495, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_36 :
    b4_10bbbba_odBoxOk 6
      ⟨495, 497, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_37 :
    b4_10bbbba_odBoxOk 6
      ⟨497, 499, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_38 :
    b4_10bbbba_odBoxOk 6
      ⟨499, 501, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_39 :
    b4_10bbbba_odBoxOk 6
      ⟨501, 503, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_40 :
    b4_10bbbba_odBoxOk 6
      ⟨503, 505, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_41 :
    b4_10bbbba_odBoxOk 6
      ⟨505, 507, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_42 :
    b4_10bbbba_odBoxOk 6
      ⟨507, 509, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_43 :
    b4_10bbbba_odBoxOk 6
      ⟨509, 511, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_44 :
    b4_10bbbba_odBoxOk 6
      ⟨511, 513, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_45 :
    b4_10bbbba_odBoxOk 6
      ⟨513, 515, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_46 :
    b4_10bbbba_odBoxOk 6
      ⟨515, 519, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_47 :
    b4_10bbbba_odBoxOk 6
      ⟨519, 523, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_48 :
    b4_10bbbba_odBoxOk 6
      ⟨523, 527, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_49 :
    b4_10bbbba_odBoxOk 6
      ⟨527, 531, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_50 :
    b4_10bbbba_odBoxOk 6
      ⟨531, 535, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_51 :
    b4_10bbbba_odBoxOk 6
      ⟨535, 539, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_52 :
    b4_10bbbba_odBoxOk 6
      ⟨539, 543, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_53 :
    b4_10bbbba_odBoxOk 6
      ⟨543, 547, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_54 :
    b4_10bbbba_odBoxOk 6
      ⟨547, 551, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_55 :
    b4_10bbbba_odBoxOk 6
      ⟨551, 555, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_56 :
    b4_10bbbba_odBoxOk 6
      ⟨555, 559, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_57 :
    b4_10bbbba_odBoxOk 6
      ⟨559, 563, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_58 :
    b4_10bbbba_odBoxOk 6
      ⟨563, 567, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_59 :
    b4_10bbbba_odBoxOk 6
      ⟨567, 571, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_60 :
    b4_10bbbba_odBoxOk 6
      ⟨571, 575, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_61 :
    b4_10bbbba_odBoxOk 6
      ⟨575, 579, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_62 :
    b4_10bbbba_odBoxOk 6
      ⟨579, 583, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_63 :
    b4_10bbbba_odBoxOk 6
      ⟨583, 587, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_64 :
    b4_10bbbba_odBoxOk 6
      ⟨587, 595, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_65 :
    b4_10bbbba_odBoxOk 6
      ⟨595, 603, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_66 :
    b4_10bbbba_odBoxOk 6
      ⟨603, 611, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_67 :
    b4_10bbbba_odBoxOk 6
      ⟨611, 619, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_68 :
    b4_10bbbba_odBoxOk 6
      ⟨619, 627, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_69 :
    b4_10bbbba_odBoxOk 6
      ⟨627, 635, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_70 :
    b4_10bbbba_odBoxOk 6
      ⟨635, 643, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_71 :
    b4_10bbbba_odBoxOk 6
      ⟨643, 651, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_72 :
    b4_10bbbba_odBoxOk 6
      ⟨651, 659, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_73 :
    b4_10bbbba_odBoxOk 6
      ⟨659, 667, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_74 :
    b4_10bbbba_odBoxOk 6
      ⟨667, 675, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_75 :
    b4_10bbbba_odBoxOk 6
      ⟨675, 683, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_76 :
    b4_10bbbba_odBoxOk 6
      ⟨683, 691, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_77 :
    b4_10bbbba_odBoxOk 6
      ⟨691, 699, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_78 :
    b4_10bbbba_odBoxOk 6
      ⟨699, 707, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_79 :
    b4_10bbbba_odBoxOk 6
      ⟨707, 715, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_80 :
    b4_10bbbba_odBoxOk 6
      ⟨715, 723, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_81 :
    b4_10bbbba_odBoxOk 6
      ⟨723, 731, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_82 :
    b4_10bbbba_odBoxOk 6
      ⟨731, 739, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_83 :
    b4_10bbbba_odBoxOk 6
      ⟨739, 747, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_84 :
    b4_10bbbba_odBoxOk 6
      ⟨747, 755, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_85 :
    b4_10bbbba_odBoxOk 6
      ⟨755, 763, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_86 :
    b4_10bbbba_odBoxOk 6
      ⟨763, 771, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_87 :
    b4_10bbbba_odBoxOk 6
      ⟨771, 779, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_88 :
    b4_10bbbba_odBoxOk 6
      ⟨779, 787, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_89 :
    b4_10bbbba_odBoxOk 6
      ⟨787, 795, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_90 :
    b4_10bbbba_odBoxOk 6
      ⟨795, 803, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_91 :
    b4_10bbbba_odBoxOk 6
      ⟨803, 811, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_92 :
    b4_10bbbba_odBoxOk 6
      ⟨811, 819, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_93 :
    b4_10bbbba_odBoxOk 6
      ⟨819, 827, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_94 :
    b4_10bbbba_odBoxOk 6
      ⟨827, 835, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_95 :
    b4_10bbbba_odBoxOk 6
      ⟨835, 843, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_96 :
    b4_10bbbba_odBoxOk 6
      ⟨843, 851, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_97 :
    b4_10bbbba_odBoxOk 6
      ⟨851, 859, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_98 :
    b4_10bbbba_odBoxOk 6
      ⟨859, 867, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_99 :
    b4_10bbbba_odBoxOk 6
      ⟨867, 875, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_100 :
    b4_10bbbba_odBoxOk 6
      ⟨875, 891, 64, 35, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_101 :
    b4_10bbbba_odBoxOk 6
      ⟨891, 907, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_102 :
    b4_10bbbba_odBoxOk 6
      ⟨907, 923, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_103 :
    b4_10bbbba_odBoxOk 6
      ⟨923, 939, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_104 :
    b4_10bbbba_odBoxOk 6
      ⟨939, 955, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_105 :
    b4_10bbbba_odBoxOk 6
      ⟨955, 971, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_106 :
    b4_10bbbba_odBoxOk 6
      ⟨971, 987, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_107 :
    b4_10bbbba_odBoxOk 6
      ⟨987, 1003, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_108 :
    b4_10bbbba_odBoxOk 6
      ⟨1003, 1019, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_109 :
    b4_10bbbba_odBoxOk 6
      ⟨1019, 1035, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_110 :
    b4_10bbbba_odBoxOk 6
      ⟨1035, 1051, 64, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_111 :
    b4_10bbbba_odBoxOk 6
      ⟨1051, 1067, 64, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_112 :
    b4_10bbbba_odBoxOk 6
      ⟨1067, 1083, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_113 :
    b4_10bbbba_odBoxOk 6
      ⟨1083, 1099, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_114 :
    b4_10bbbba_odBoxOk 6
      ⟨1099, 1115, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_115 :
    b4_10bbbba_odBoxOk 6
      ⟨1115, 1131, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_116 :
    b4_10bbbba_odBoxOk 6
      ⟨1131, 1147, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_117 :
    b4_10bbbba_odBoxOk 6
      ⟨1147, 1179, 64, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_118 :
    b4_10bbbba_odBoxOk 6
      ⟨1179, 1211, 64, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_119 :
    b4_10bbbba_odBoxOk 6
      ⟨1211, 1243, 64, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_120 :
    b4_10bbbba_odBoxOk 6
      ⟨1243, 1275, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_121 :
    b4_10bbbba_odBoxOk 6
      ⟨1275, 1307, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_122 :
    b4_10bbbba_odBoxOk 6
      ⟨1307, 1339, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_123 :
    b4_10bbbba_odBoxOk 6
      ⟨1339, 1371, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_124 :
    b4_10bbbba_odBoxOk 6
      ⟨1371, 1403, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_125 :
    b4_10bbbba_odBoxOk 6
      ⟨1403, 1435, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_126 :
    b4_10bbbba_odBoxOk 6
      ⟨1435, 1467, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_127 :
    b4_10bbbba_odBoxOk 6
      ⟨1467, 1499, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_128 :
    b4_10bbbba_odBoxOk 6
      ⟨1499, 1531, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_129 :
    b4_10bbbba_odBoxOk 6
      ⟨1531, 1563, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_130 :
    b4_10bbbba_odBoxOk 6
      ⟨1563, 1595, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_131 :
    b4_10bbbba_odBoxOk 6
      ⟨1595, 1627, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_132 :
    b4_10bbbba_odBoxOk 6
      ⟨1627, 1691, 64, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_133 :
    b4_10bbbba_odBoxOk 6
      ⟨1691, 1755, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_134 :
    b4_10bbbba_odBoxOk 6
      ⟨1755, 1819, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_135 :
    b4_10bbbba_odBoxOk 6
      ⟨1819, 1883, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_136 :
    b4_10bbbba_odBoxOk 6
      ⟨1883, 1947, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_137 :
    b4_10bbbba_odBoxOk 6
      ⟨1947, 2011, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_138 :
    b4_10bbbba_odBoxOk 6
      ⟨2011, 2075, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_139 :
    b4_10bbbba_odBoxOk 6
      ⟨2075, 2139, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_140 :
    b4_10bbbba_odBoxOk 6
      ⟨2139, 2203, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_141 :
    b4_10bbbba_odBoxOk 6
      ⟨2203, 2267, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_142 :
    b4_10bbbba_odBoxOk 6
      ⟨2267, 2331, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_143 :
    b4_10bbbba_odBoxOk 6
      ⟨2331, 2395, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_144 :
    b4_10bbbba_odBoxOk 6
      ⟨2395, 2459, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_145 :
    b4_10bbbba_odBoxOk 6
      ⟨2459, 2523, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_146 :
    b4_10bbbba_odBoxOk 6
      ⟨2523, 2651, 64, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_147 :
    b4_10bbbba_odBoxOk 6
      ⟨2651, 2779, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_148 :
    b4_10bbbba_odBoxOk 6
      ⟨2779, 2907, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_149 :
    b4_10bbbba_odBoxOk 6
      ⟨5814, 5979, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_150 :
    b4_10bbbba_odBoxOk 6
      ⟨5979, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_pPos b4_10bbbba_pNeg b4_10bbbba_pPosCol b4_10bbbba_pNegCol
      20722 20736 54950 54975 40000 6
      48 1
      571 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_pPos b4_10bbbba_pNeg b4_10bbbba_pPosCol b4_10bbbba_pNegCol
      20722 20736 54950 54975 40000 6
      48 1
      7 1 (b4_10bbbba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_59 <|
  hr
private theorem b4_10bbbba_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_pPos b4_10bbbba_pNeg b4_10bbbba_pPosCol b4_10bbbba_pNegCol
      20722 20736 54950 54975 40000 6
      48 1
      1243 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_pPos b4_10bbbba_pNeg b4_10bbbba_pPosCol b4_10bbbba_pNegCol
      20722 20736 54950 54975 40000 6
      48 1
      571 64 (b4_10bbbba_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_119 <|
  hr
private theorem b4_10bbbba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_pPos b4_10bbbba_pNeg b4_10bbbba_pPosCol b4_10bbbba_pNegCol
      20722 20736 54950 54975 40000 6
      48 1
      1243 64 b4_10bbbba_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od6_150 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_10bbbba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_pPos b4_10bbbba_pNeg b4_10bbbba_pPosCol b4_10bbbba_pNegCol
      20722 20736 54950 54975 40000 6
      48 1
      7 1 b4_10bbbba_od6_boxes = true :=
  b4_10bbbba_od6_ok_s0 <|
  b4_10bbbba_od6_ok_s1 <|
  b4_10bbbba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
