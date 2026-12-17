/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C00bCore

/-!
# Mixed Odd Chunk 6 for `[0.517175,0.51735]x[1.3986,1.3988]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b6r4c_00b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4c_00b_od6_0 :
    b6r4c_00b_odBoxOk 6
      ⟨112, 113, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_1 :
    b6r4c_00b_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_2 :
    b6r4c_00b_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_3 :
    b6r4c_00b_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_4 :
    b6r4c_00b_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_5 :
    b6r4c_00b_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_6 :
    b6r4c_00b_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_7 :
    b6r4c_00b_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_8 :
    b6r4c_00b_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_9 :
    b6r4c_00b_odBoxOk 6
      ⟨121, 122, 16, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_10 :
    b6r4c_00b_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_11 :
    b6r4c_00b_odBoxOk 6
      ⟨245, 246, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_12 :
    b6r4c_00b_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_13 :
    b6r4c_00b_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_14 :
    b6r4c_00b_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_15 :
    b6r4c_00b_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_16 :
    b6r4c_00b_odBoxOk 6
      ⟨250, 251, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_17 :
    b6r4c_00b_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_18 :
    b6r4c_00b_odBoxOk 6
      ⟨503, 504, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_19 :
    b6r4c_00b_odBoxOk 6
      ⟨504, 505, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_20 :
    b6r4c_00b_odBoxOk 6
      ⟨505, 506, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_21 :
    b6r4c_00b_odBoxOk 6
      ⟨506, 507, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_22 :
    b6r4c_00b_odBoxOk 6
      ⟨1014, 1015, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_23 :
    b6r4c_00b_odBoxOk 6
      ⟨1015, 1016, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_24 :
    b6r4c_00b_odBoxOk 6
      ⟨1016, 1017, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_25 :
    b6r4c_00b_odBoxOk 6
      ⟨1017, 1018, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_26 :
    b6r4c_00b_odBoxOk 6
      ⟨1018, 1019, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_27 :
    b6r4c_00b_odBoxOk 6
      ⟨1019, 1020, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_28 :
    b6r4c_00b_odBoxOk 6
      ⟨1020, 1021, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_29 :
    b6r4c_00b_odBoxOk 6
      ⟨1021, 1022, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_30 :
    b6r4c_00b_odBoxOk 6
      ⟨511, 512, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_31 :
    b6r4c_00b_odBoxOk 6
      ⟨512, 513, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_32 :
    b6r4c_00b_odBoxOk 6
      ⟨513, 514, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_33 :
    b6r4c_00b_odBoxOk 6
      ⟨514, 515, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_34 :
    b6r4c_00b_odBoxOk 6
      ⟨515, 517, 64, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_35 :
    b6r4c_00b_odBoxOk 6
      ⟨517, 519, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_36 :
    b6r4c_00b_odBoxOk 6
      ⟨519, 521, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_37 :
    b6r4c_00b_odBoxOk 6
      ⟨521, 523, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_38 :
    b6r4c_00b_odBoxOk 6
      ⟨523, 525, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_39 :
    b6r4c_00b_odBoxOk 6
      ⟨525, 527, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_40 :
    b6r4c_00b_odBoxOk 6
      ⟨527, 529, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_41 :
    b6r4c_00b_odBoxOk 6
      ⟨529, 533, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_42 :
    b6r4c_00b_odBoxOk 6
      ⟨533, 537, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_43 :
    b6r4c_00b_odBoxOk 6
      ⟨537, 541, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_44 :
    b6r4c_00b_odBoxOk 6
      ⟨541, 545, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_45 :
    b6r4c_00b_odBoxOk 6
      ⟨545, 549, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_46 :
    b6r4c_00b_odBoxOk 6
      ⟨549, 553, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_47 :
    b6r4c_00b_odBoxOk 6
      ⟨553, 557, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_48 :
    b6r4c_00b_odBoxOk 6
      ⟨557, 561, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_49 :
    b6r4c_00b_odBoxOk 6
      ⟨561, 565, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_50 :
    b6r4c_00b_odBoxOk 6
      ⟨565, 569, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_51 :
    b6r4c_00b_odBoxOk 6
      ⟨569, 573, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_52 :
    b6r4c_00b_odBoxOk 6
      ⟨573, 577, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_53 :
    b6r4c_00b_odBoxOk 6
      ⟨577, 581, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_54 :
    b6r4c_00b_odBoxOk 6
      ⟨581, 589, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_55 :
    b6r4c_00b_odBoxOk 6
      ⟨589, 597, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_56 :
    b6r4c_00b_odBoxOk 6
      ⟨597, 605, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_57 :
    b6r4c_00b_odBoxOk 6
      ⟨605, 613, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_58 :
    b6r4c_00b_odBoxOk 6
      ⟨613, 621, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_59 :
    b6r4c_00b_odBoxOk 6
      ⟨621, 629, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_60 :
    b6r4c_00b_odBoxOk 6
      ⟨629, 637, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_61 :
    b6r4c_00b_odBoxOk 6
      ⟨637, 645, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_62 :
    b6r4c_00b_odBoxOk 6
      ⟨645, 653, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_63 :
    b6r4c_00b_odBoxOk 6
      ⟨653, 661, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_64 :
    b6r4c_00b_odBoxOk 6
      ⟨661, 669, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_65 :
    b6r4c_00b_odBoxOk 6
      ⟨669, 673, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_66 :
    b6r4c_00b_odBoxOk 6
      ⟨673, 677, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_67 :
    b6r4c_00b_odBoxOk 6
      ⟨677, 681, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_68 :
    b6r4c_00b_odBoxOk 6
      ⟨681, 685, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_69 :
    b6r4c_00b_odBoxOk 6
      ⟨685, 689, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_70 :
    b6r4c_00b_odBoxOk 6
      ⟨689, 693, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_71 :
    b6r4c_00b_odBoxOk 6
      ⟨693, 697, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_72 :
    b6r4c_00b_odBoxOk 6
      ⟨697, 701, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_73 :
    b6r4c_00b_odBoxOk 6
      ⟨701, 705, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_74 :
    b6r4c_00b_odBoxOk 6
      ⟨705, 709, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_75 :
    b6r4c_00b_odBoxOk 6
      ⟨709, 713, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_76 :
    b6r4c_00b_odBoxOk 6
      ⟨713, 717, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_77 :
    b6r4c_00b_odBoxOk 6
      ⟨717, 721, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_78 :
    b6r4c_00b_odBoxOk 6
      ⟨721, 725, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_79 :
    b6r4c_00b_odBoxOk 6
      ⟨725, 729, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_80 :
    b6r4c_00b_odBoxOk 6
      ⟨729, 731, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_81 :
    b6r4c_00b_odBoxOk 6
      ⟨731, 733, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_82 :
    b6r4c_00b_odBoxOk 6
      ⟨733, 735, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_83 :
    b6r4c_00b_odBoxOk 6
      ⟨735, 737, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_84 :
    b6r4c_00b_odBoxOk 6
      ⟨737, 739, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_85 :
    b6r4c_00b_odBoxOk 6
      ⟨739, 741, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_86 :
    b6r4c_00b_odBoxOk 6
      ⟨741, 743, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_87 :
    b6r4c_00b_odBoxOk 6
      ⟨743, 745, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_88 :
    b6r4c_00b_odBoxOk 6
      ⟨745, 747, 64, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_89 :
    b6r4c_00b_odBoxOk 6
      ⟨747, 748, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_90 :
    b6r4c_00b_odBoxOk 6
      ⟨748, 749, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_91 :
    b6r4c_00b_odBoxOk 6
      ⟨749, 750, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_92 :
    b6r4c_00b_odBoxOk 6
      ⟨750, 751, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_93 :
    b6r4c_00b_odBoxOk 6
      ⟨751, 752, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_94 :
    b6r4c_00b_odBoxOk 6
      ⟨752, 753, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_95 :
    b6r4c_00b_odBoxOk 6
      ⟨753, 754, 64, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_96 :
    b6r4c_00b_odBoxOk 6
      ⟨754, 755, 64, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_97 :
    b6r4c_00b_odBoxOk 6
      ⟨755, 756, 64, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_98 :
    b6r4c_00b_odBoxOk 6
      ⟨756, 757, 64, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_99 :
    b6r4c_00b_odBoxOk 6
      ⟨757, 758, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_100 :
    b6r4c_00b_odBoxOk 6
      ⟨758, 759, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_101 :
    b6r4c_00b_odBoxOk 6
      ⟨759, 760, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_102 :
    b6r4c_00b_odBoxOk 6
      ⟨760, 761, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_103 :
    b6r4c_00b_odBoxOk 6
      ⟨761, 762, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_104 :
    b6r4c_00b_odBoxOk 6
      ⟨381, 382, 32, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_105 :
    b6r4c_00b_odBoxOk 6
      ⟨382, 383, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_106 :
    b6r4c_00b_odBoxOk 6
      ⟨383, 384, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_107 :
    b6r4c_00b_odBoxOk 6
      ⟨384, 385, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_108 :
    b6r4c_00b_odBoxOk 6
      ⟨385, 386, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_109 :
    b6r4c_00b_odBoxOk 6
      ⟨386, 387, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_110 :
    b6r4c_00b_odBoxOk 6
      ⟨387, 388, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_111 :
    b6r4c_00b_odBoxOk 6
      ⟨388, 389, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_112 :
    b6r4c_00b_odBoxOk 6
      ⟨389, 391, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_113 :
    b6r4c_00b_odBoxOk 6
      ⟨391, 393, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_114 :
    b6r4c_00b_odBoxOk 6
      ⟨393, 395, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_115 :
    b6r4c_00b_odBoxOk 6
      ⟨395, 397, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_116 :
    b6r4c_00b_odBoxOk 6
      ⟨397, 399, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_117 :
    b6r4c_00b_odBoxOk 6
      ⟨399, 401, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_118 :
    b6r4c_00b_odBoxOk 6
      ⟨401, 403, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_119 :
    b6r4c_00b_odBoxOk 6
      ⟨403, 405, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_120 :
    b6r4c_00b_odBoxOk 6
      ⟨405, 407, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_121 :
    b6r4c_00b_odBoxOk 6
      ⟨407, 411, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_122 :
    b6r4c_00b_odBoxOk 6
      ⟨411, 415, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_123 :
    b6r4c_00b_odBoxOk 6
      ⟨415, 419, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_124 :
    b6r4c_00b_odBoxOk 6
      ⟨419, 423, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_125 :
    b6r4c_00b_odBoxOk 6
      ⟨423, 427, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_126 :
    b6r4c_00b_odBoxOk 6
      ⟨427, 431, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_127 :
    b6r4c_00b_odBoxOk 6
      ⟨431, 435, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_128 :
    b6r4c_00b_odBoxOk 6
      ⟨435, 439, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_129 :
    b6r4c_00b_odBoxOk 6
      ⟨439, 443, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_130 :
    b6r4c_00b_odBoxOk 6
      ⟨443, 447, 32, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_131 :
    b6r4c_00b_odBoxOk 6
      ⟨447, 451, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_132 :
    b6r4c_00b_odBoxOk 6
      ⟨451, 459, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_133 :
    b6r4c_00b_odBoxOk 6
      ⟨459, 467, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_134 :
    b6r4c_00b_odBoxOk 6
      ⟨467, 475, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_135 :
    b6r4c_00b_odBoxOk 6
      ⟨475, 483, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_136 :
    b6r4c_00b_odBoxOk 6
      ⟨483, 491, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_137 :
    b6r4c_00b_odBoxOk 6
      ⟨491, 499, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_138 :
    b6r4c_00b_odBoxOk 6
      ⟨499, 507, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_139 :
    b6r4c_00b_odBoxOk 6
      ⟨507, 515, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_140 :
    b6r4c_00b_odBoxOk 6
      ⟨515, 523, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_141 :
    b6r4c_00b_odBoxOk 6
      ⟨523, 531, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_142 :
    b6r4c_00b_odBoxOk 6
      ⟨531, 539, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_143 :
    b6r4c_00b_odBoxOk 6
      ⟨539, 547, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_144 :
    b6r4c_00b_odBoxOk 6
      ⟨547, 555, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_145 :
    b6r4c_00b_odBoxOk 6
      ⟨555, 571, 32, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_146 :
    b6r4c_00b_odBoxOk 6
      ⟨571, 587, 32, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_147 :
    b6r4c_00b_odBoxOk 6
      ⟨587, 603, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_148 :
    b6r4c_00b_odBoxOk 6
      ⟨603, 619, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_149 :
    b6r4c_00b_odBoxOk 6
      ⟨619, 635, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_150 :
    b6r4c_00b_odBoxOk 6
      ⟨635, 651, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_151 :
    b6r4c_00b_odBoxOk 6
      ⟨651, 667, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_152 :
    b6r4c_00b_odBoxOk 6
      ⟨667, 683, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_153 :
    b6r4c_00b_odBoxOk 6
      ⟨683, 699, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_154 :
    b6r4c_00b_odBoxOk 6
      ⟨699, 715, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_155 :
    b6r4c_00b_odBoxOk 6
      ⟨715, 731, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_156 :
    b6r4c_00b_odBoxOk 6
      ⟨731, 747, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_157 :
    b6r4c_00b_odBoxOk 6
      ⟨747, 763, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_158 :
    b6r4c_00b_odBoxOk 6
      ⟨763, 779, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_159 :
    b6r4c_00b_odBoxOk 6
      ⟨779, 795, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_160 :
    b6r4c_00b_odBoxOk 6
      ⟨795, 811, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_161 :
    b6r4c_00b_odBoxOk 6
      ⟨811, 843, 32, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_162 :
    b6r4c_00b_odBoxOk 6
      ⟨843, 875, 32, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_163 :
    b6r4c_00b_odBoxOk 6
      ⟨875, 907, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_164 :
    b6r4c_00b_odBoxOk 6
      ⟨907, 939, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_165 :
    b6r4c_00b_odBoxOk 6
      ⟨939, 971, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_166 :
    b6r4c_00b_odBoxOk 6
      ⟨971, 1003, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_167 :
    b6r4c_00b_odBoxOk 6
      ⟨1003, 1035, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_168 :
    b6r4c_00b_odBoxOk 6
      ⟨1035, 1067, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_169 :
    b6r4c_00b_odBoxOk 6
      ⟨1067, 1099, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_170 :
    b6r4c_00b_odBoxOk 6
      ⟨1099, 1131, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_171 :
    b6r4c_00b_odBoxOk 6
      ⟨1131, 1163, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_172 :
    b6r4c_00b_odBoxOk 6
      ⟨1163, 1195, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_173 :
    b6r4c_00b_odBoxOk 6
      ⟨1195, 1227, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_174 :
    b6r4c_00b_odBoxOk 6
      ⟨1227, 1259, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_175 :
    b6r4c_00b_odBoxOk 6
      ⟨1259, 1291, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_176 :
    b6r4c_00b_odBoxOk 6
      ⟨1291, 1323, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_177 :
    b6r4c_00b_odBoxOk 6
      ⟨1323, 1355, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_178 :
    b6r4c_00b_odBoxOk 6
      ⟨1355, 1419, 32, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_179 :
    b6r4c_00b_odBoxOk 6
      ⟨2838, 2955, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_180 :
    b6r4c_00b_odBoxOk 6
      ⟨2955, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_pPos b6r4c_00b_pNeg b6r4c_00b_pPosCol b6r4c_00b_pNegCol
      20687 20694 55944 55952 40000 6
      48 1
      629 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_pPos b6r4c_00b_pNeg b6r4c_00b_pPosCol b6r4c_00b_pNegCol
      20687 20694 55944 55952 40000 6
      48 1
      7 1 (b6r4c_00b_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_59 <|
  hr
private theorem b6r4c_00b_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_pPos b6r4c_00b_pNeg b6r4c_00b_pPosCol b6r4c_00b_pNegCol
      20687 20694 55944 55952 40000 6
      48 1
      405 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_pPos b6r4c_00b_pNeg b6r4c_00b_pPosCol b6r4c_00b_pNegCol
      20687 20694 55944 55952 40000 6
      48 1
      629 64 (b6r4c_00b_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_119 <|
  hr
private theorem b6r4c_00b_od6_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_pPos b6r4c_00b_pNeg b6r4c_00b_pPosCol b6r4c_00b_pNegCol
      20687 20694 55944 55952 40000 6
      48 1
      2955 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_pPos b6r4c_00b_pNeg b6r4c_00b_pPosCol b6r4c_00b_pNegCol
      20687 20694 55944 55952 40000 6
      48 1
      405 32 (b6r4c_00b_od6_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_179 <|
  hr
private theorem b6r4c_00b_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_pPos b6r4c_00b_pNeg b6r4c_00b_pPosCol b6r4c_00b_pNegCol
      20687 20694 55944 55952 40000 6
      48 1
      2955 64 b6r4c_00b_od6_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od6_180 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r4c_00b_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_pPos b6r4c_00b_pNeg b6r4c_00b_pPosCol b6r4c_00b_pNegCol
      20687 20694 55944 55952 40000 6
      48 1
      7 1 b6r4c_00b_od6_boxes = true :=
  b6r4c_00b_od6_ok_s0 <|
  b6r4c_00b_od6_ok_s1 <|
  b6r4c_00b_od6_ok_s2 <|
  b6r4c_00b_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
