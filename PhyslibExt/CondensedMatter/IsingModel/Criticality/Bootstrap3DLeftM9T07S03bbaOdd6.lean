/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07S03bbaCore

/-!
# Mixed Odd Chunk 6 for `[0.516875,0.517]x[1.39775,1.397875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9t07s_03bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07s_03bba_od6_0 :
    m9t07s_03bba_odBoxOk 6
      ⟨112, 113, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_1 :
    m9t07s_03bba_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_2 :
    m9t07s_03bba_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_3 :
    m9t07s_03bba_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_4 :
    m9t07s_03bba_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_5 :
    m9t07s_03bba_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_6 :
    m9t07s_03bba_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_7 :
    m9t07s_03bba_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_8 :
    m9t07s_03bba_odBoxOk 6
      ⟨120, 121, 16, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_9 :
    m9t07s_03bba_odBoxOk 6
      ⟨242, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_10 :
    m9t07s_03bba_odBoxOk 6
      ⟨243, 244, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_11 :
    m9t07s_03bba_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_12 :
    m9t07s_03bba_odBoxOk 6
      ⟨245, 246, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_13 :
    m9t07s_03bba_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_14 :
    m9t07s_03bba_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_15 :
    m9t07s_03bba_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_16 :
    m9t07s_03bba_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_17 :
    m9t07s_03bba_odBoxOk 6
      ⟨250, 251, 32, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_18 :
    m9t07s_03bba_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_19 :
    m9t07s_03bba_odBoxOk 6
      ⟨503, 504, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_20 :
    m9t07s_03bba_odBoxOk 6
      ⟨504, 505, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_21 :
    m9t07s_03bba_odBoxOk 6
      ⟨505, 506, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_22 :
    m9t07s_03bba_odBoxOk 6
      ⟨1012, 1013, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_23 :
    m9t07s_03bba_odBoxOk 6
      ⟨1013, 1014, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_24 :
    m9t07s_03bba_odBoxOk 6
      ⟨1014, 1015, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_25 :
    m9t07s_03bba_odBoxOk 6
      ⟨1015, 1016, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_26 :
    m9t07s_03bba_odBoxOk 6
      ⟨2032, 2033, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_27 :
    m9t07s_03bba_odBoxOk 6
      ⟨2033, 2034, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_28 :
    m9t07s_03bba_odBoxOk 6
      ⟨1017, 1018, 128, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_29 :
    m9t07s_03bba_odBoxOk 6
      ⟨1018, 1019, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_30 :
    m9t07s_03bba_odBoxOk 6
      ⟨1019, 1020, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_31 :
    m9t07s_03bba_odBoxOk 6
      ⟨1020, 1021, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_32 :
    m9t07s_03bba_odBoxOk 6
      ⟨1021, 1022, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_33 :
    m9t07s_03bba_odBoxOk 6
      ⟨511, 512, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_34 :
    m9t07s_03bba_odBoxOk 6
      ⟨512, 513, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_35 :
    m9t07s_03bba_odBoxOk 6
      ⟨513, 514, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_36 :
    m9t07s_03bba_odBoxOk 6
      ⟨514, 515, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_37 :
    m9t07s_03bba_odBoxOk 6
      ⟨515, 517, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_38 :
    m9t07s_03bba_odBoxOk 6
      ⟨517, 519, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_39 :
    m9t07s_03bba_odBoxOk 6
      ⟨519, 521, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_40 :
    m9t07s_03bba_odBoxOk 6
      ⟨521, 523, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_41 :
    m9t07s_03bba_odBoxOk 6
      ⟨523, 525, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_42 :
    m9t07s_03bba_odBoxOk 6
      ⟨525, 527, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_43 :
    m9t07s_03bba_odBoxOk 6
      ⟨527, 529, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_44 :
    m9t07s_03bba_odBoxOk 6
      ⟨529, 533, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_45 :
    m9t07s_03bba_odBoxOk 6
      ⟨533, 537, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_46 :
    m9t07s_03bba_odBoxOk 6
      ⟨537, 541, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_47 :
    m9t07s_03bba_odBoxOk 6
      ⟨541, 545, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_48 :
    m9t07s_03bba_odBoxOk 6
      ⟨545, 549, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_49 :
    m9t07s_03bba_odBoxOk 6
      ⟨549, 553, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_50 :
    m9t07s_03bba_odBoxOk 6
      ⟨553, 557, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_51 :
    m9t07s_03bba_odBoxOk 6
      ⟨557, 561, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_52 :
    m9t07s_03bba_odBoxOk 6
      ⟨561, 565, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_53 :
    m9t07s_03bba_odBoxOk 6
      ⟨565, 569, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_54 :
    m9t07s_03bba_odBoxOk 6
      ⟨569, 573, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_55 :
    m9t07s_03bba_odBoxOk 6
      ⟨573, 577, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_56 :
    m9t07s_03bba_odBoxOk 6
      ⟨577, 581, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_57 :
    m9t07s_03bba_odBoxOk 6
      ⟨581, 585, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_58 :
    m9t07s_03bba_odBoxOk 6
      ⟨585, 589, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_59 :
    m9t07s_03bba_odBoxOk 6
      ⟨589, 593, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_60 :
    m9t07s_03bba_odBoxOk 6
      ⟨593, 601, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_61 :
    m9t07s_03bba_odBoxOk 6
      ⟨601, 609, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_62 :
    m9t07s_03bba_odBoxOk 6
      ⟨609, 617, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_63 :
    m9t07s_03bba_odBoxOk 6
      ⟨617, 625, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_64 :
    m9t07s_03bba_odBoxOk 6
      ⟨625, 633, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_65 :
    m9t07s_03bba_odBoxOk 6
      ⟨633, 641, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_66 :
    m9t07s_03bba_odBoxOk 6
      ⟨641, 649, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_67 :
    m9t07s_03bba_odBoxOk 6
      ⟨649, 653, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_68 :
    m9t07s_03bba_odBoxOk 6
      ⟨653, 657, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_69 :
    m9t07s_03bba_odBoxOk 6
      ⟨657, 661, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_70 :
    m9t07s_03bba_odBoxOk 6
      ⟨661, 665, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_71 :
    m9t07s_03bba_odBoxOk 6
      ⟨665, 669, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_72 :
    m9t07s_03bba_odBoxOk 6
      ⟨669, 673, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_73 :
    m9t07s_03bba_odBoxOk 6
      ⟨673, 677, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_74 :
    m9t07s_03bba_odBoxOk 6
      ⟨677, 681, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_75 :
    m9t07s_03bba_odBoxOk 6
      ⟨681, 685, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_76 :
    m9t07s_03bba_odBoxOk 6
      ⟨685, 689, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_77 :
    m9t07s_03bba_odBoxOk 6
      ⟨689, 693, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_78 :
    m9t07s_03bba_odBoxOk 6
      ⟨693, 697, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_79 :
    m9t07s_03bba_odBoxOk 6
      ⟨697, 701, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_80 :
    m9t07s_03bba_odBoxOk 6
      ⟨701, 705, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_81 :
    m9t07s_03bba_odBoxOk 6
      ⟨705, 709, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_82 :
    m9t07s_03bba_odBoxOk 6
      ⟨709, 713, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_83 :
    m9t07s_03bba_odBoxOk 6
      ⟨713, 717, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_84 :
    m9t07s_03bba_odBoxOk 6
      ⟨717, 719, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_85 :
    m9t07s_03bba_odBoxOk 6
      ⟨719, 721, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_86 :
    m9t07s_03bba_odBoxOk 6
      ⟨721, 723, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_87 :
    m9t07s_03bba_odBoxOk 6
      ⟨723, 725, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_88 :
    m9t07s_03bba_odBoxOk 6
      ⟨725, 727, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_89 :
    m9t07s_03bba_odBoxOk 6
      ⟨727, 729, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_90 :
    m9t07s_03bba_odBoxOk 6
      ⟨729, 731, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_91 :
    m9t07s_03bba_odBoxOk 6
      ⟨731, 733, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_92 :
    m9t07s_03bba_odBoxOk 6
      ⟨733, 735, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_93 :
    m9t07s_03bba_odBoxOk 6
      ⟨735, 737, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_94 :
    m9t07s_03bba_odBoxOk 6
      ⟨737, 739, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_95 :
    m9t07s_03bba_odBoxOk 6
      ⟨739, 741, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_96 :
    m9t07s_03bba_odBoxOk 6
      ⟨741, 743, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_97 :
    m9t07s_03bba_odBoxOk 6
      ⟨743, 745, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_98 :
    m9t07s_03bba_odBoxOk 6
      ⟨745, 747, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_99 :
    m9t07s_03bba_odBoxOk 6
      ⟨747, 749, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_100 :
    m9t07s_03bba_odBoxOk 6
      ⟨749, 751, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_101 :
    m9t07s_03bba_odBoxOk 6
      ⟨751, 753, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_102 :
    m9t07s_03bba_odBoxOk 6
      ⟨753, 755, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_103 :
    m9t07s_03bba_odBoxOk 6
      ⟨755, 757, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_104 :
    m9t07s_03bba_odBoxOk 6
      ⟨757, 759, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_105 :
    m9t07s_03bba_odBoxOk 6
      ⟨759, 763, 64, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_106 :
    m9t07s_03bba_odBoxOk 6
      ⟨763, 767, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_107 :
    m9t07s_03bba_odBoxOk 6
      ⟨767, 771, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_108 :
    m9t07s_03bba_odBoxOk 6
      ⟨771, 775, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_109 :
    m9t07s_03bba_odBoxOk 6
      ⟨775, 779, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_110 :
    m9t07s_03bba_odBoxOk 6
      ⟨779, 783, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_111 :
    m9t07s_03bba_odBoxOk 6
      ⟨783, 787, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_112 :
    m9t07s_03bba_odBoxOk 6
      ⟨787, 791, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_113 :
    m9t07s_03bba_odBoxOk 6
      ⟨791, 795, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_114 :
    m9t07s_03bba_odBoxOk 6
      ⟨795, 799, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_115 :
    m9t07s_03bba_odBoxOk 6
      ⟨799, 807, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_116 :
    m9t07s_03bba_odBoxOk 6
      ⟨807, 815, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_117 :
    m9t07s_03bba_odBoxOk 6
      ⟨815, 823, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_118 :
    m9t07s_03bba_odBoxOk 6
      ⟨823, 831, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_119 :
    m9t07s_03bba_odBoxOk 6
      ⟨831, 839, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_120 :
    m9t07s_03bba_odBoxOk 6
      ⟨839, 847, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_121 :
    m9t07s_03bba_odBoxOk 6
      ⟨847, 855, 64, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_122 :
    m9t07s_03bba_odBoxOk 6
      ⟨855, 863, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_123 :
    m9t07s_03bba_odBoxOk 6
      ⟨863, 871, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_124 :
    m9t07s_03bba_odBoxOk 6
      ⟨871, 879, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_125 :
    m9t07s_03bba_odBoxOk 6
      ⟨879, 887, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_126 :
    m9t07s_03bba_odBoxOk 6
      ⟨887, 903, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_127 :
    m9t07s_03bba_odBoxOk 6
      ⟨903, 919, 64, 34, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_128 :
    m9t07s_03bba_odBoxOk 6
      ⟨919, 935, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_129 :
    m9t07s_03bba_odBoxOk 6
      ⟨935, 951, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_130 :
    m9t07s_03bba_odBoxOk 6
      ⟨951, 967, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_131 :
    m9t07s_03bba_odBoxOk 6
      ⟨967, 983, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_132 :
    m9t07s_03bba_odBoxOk 6
      ⟨983, 999, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_133 :
    m9t07s_03bba_odBoxOk 6
      ⟨999, 1015, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_134 :
    m9t07s_03bba_odBoxOk 6
      ⟨1015, 1031, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_135 :
    m9t07s_03bba_odBoxOk 6
      ⟨1031, 1047, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_136 :
    m9t07s_03bba_odBoxOk 6
      ⟨1047, 1063, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_137 :
    m9t07s_03bba_odBoxOk 6
      ⟨1063, 1079, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_138 :
    m9t07s_03bba_odBoxOk 6
      ⟨1079, 1111, 64, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_139 :
    m9t07s_03bba_odBoxOk 6
      ⟨1111, 1143, 64, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_140 :
    m9t07s_03bba_odBoxOk 6
      ⟨1143, 1175, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_141 :
    m9t07s_03bba_odBoxOk 6
      ⟨1175, 1207, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_142 :
    m9t07s_03bba_odBoxOk 6
      ⟨1207, 1239, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_143 :
    m9t07s_03bba_odBoxOk 6
      ⟨1239, 1271, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_144 :
    m9t07s_03bba_odBoxOk 6
      ⟨1271, 1303, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_145 :
    m9t07s_03bba_odBoxOk 6
      ⟨1303, 1335, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_146 :
    m9t07s_03bba_odBoxOk 6
      ⟨1335, 1367, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_147 :
    m9t07s_03bba_odBoxOk 6
      ⟨1367, 1399, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_148 :
    m9t07s_03bba_odBoxOk 6
      ⟨1399, 1431, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_149 :
    m9t07s_03bba_odBoxOk 6
      ⟨1431, 1463, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_150 :
    m9t07s_03bba_odBoxOk 6
      ⟨1463, 1495, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_151 :
    m9t07s_03bba_odBoxOk 6
      ⟨1495, 1527, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_152 :
    m9t07s_03bba_odBoxOk 6
      ⟨1527, 1591, 64, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_153 :
    m9t07s_03bba_odBoxOk 6
      ⟨1591, 1655, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_154 :
    m9t07s_03bba_odBoxOk 6
      ⟨1655, 1719, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_155 :
    m9t07s_03bba_odBoxOk 6
      ⟨1719, 1783, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_156 :
    m9t07s_03bba_odBoxOk 6
      ⟨1783, 1847, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_157 :
    m9t07s_03bba_odBoxOk 6
      ⟨1847, 1911, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_158 :
    m9t07s_03bba_odBoxOk 6
      ⟨1911, 1975, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_159 :
    m9t07s_03bba_odBoxOk 6
      ⟨1975, 2039, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_160 :
    m9t07s_03bba_odBoxOk 6
      ⟨2039, 2103, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_161 :
    m9t07s_03bba_odBoxOk 6
      ⟨2103, 2167, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_162 :
    m9t07s_03bba_odBoxOk 6
      ⟨2167, 2231, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_163 :
    m9t07s_03bba_odBoxOk 6
      ⟨2231, 2295, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_164 :
    m9t07s_03bba_odBoxOk 6
      ⟨2295, 2359, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_165 :
    m9t07s_03bba_odBoxOk 6
      ⟨2359, 2423, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_166 :
    m9t07s_03bba_odBoxOk 6
      ⟨2423, 2487, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_167 :
    m9t07s_03bba_odBoxOk 6
      ⟨2487, 2615, 64, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_168 :
    m9t07s_03bba_odBoxOk 6
      ⟨2615, 2743, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_169 :
    m9t07s_03bba_odBoxOk 6
      ⟨2743, 2871, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_170 :
    m9t07s_03bba_odBoxOk 6
      ⟨5742, 5943, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_171 :
    m9t07s_03bba_odBoxOk 6
      ⟨5943, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 6
      48 1
      593 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 6
      48 1
      7 1 (m9t07s_03bba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_59 <|
  hr
private theorem m9t07s_03bba_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 6
      48 1
      839 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 6
      48 1
      593 64 (m9t07s_03bba_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_119 <|
  hr
private theorem m9t07s_03bba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 6
      48 1
      839 64 m9t07s_03bba_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od6_171 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07s_03bba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 6
      48 1
      7 1 m9t07s_03bba_od6_boxes = true :=
  m9t07s_03bba_od6_ok_s0 <|
  m9t07s_03bba_od6_ok_s1 <|
  m9t07s_03bba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
