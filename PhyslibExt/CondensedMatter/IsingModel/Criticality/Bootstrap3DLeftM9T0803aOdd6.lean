/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0803aCore

/-!
# Mixed Odd Chunk 6 for `[0.515,0.5155]x[1.3995,1.4]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9t08_03a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_03a_od6_0 :
    m9t08_03a_odBoxOk 6
      ⟨112, 113, 16, 53, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_1 :
    m9t08_03a_odBoxOk 6
      ⟨113, 114, 16, 53, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_2 :
    m9t08_03a_odBoxOk 6
      ⟨114, 115, 16, 53, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_3 :
    m9t08_03a_odBoxOk 6
      ⟨115, 116, 16, 53, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_4 :
    m9t08_03a_odBoxOk 6
      ⟨116, 117, 16, 53, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_5 :
    m9t08_03a_odBoxOk 6
      ⟨117, 118, 16, 53, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_6 :
    m9t08_03a_odBoxOk 6
      ⟨118, 119, 16, 53, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_7 :
    m9t08_03a_odBoxOk 6
      ⟨119, 120, 16, 53, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_8 :
    m9t08_03a_odBoxOk 6
      ⟨240, 241, 32, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_9 :
    m9t08_03a_odBoxOk 6
      ⟨241, 242, 32, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_10 :
    m9t08_03a_odBoxOk 6
      ⟨242, 243, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_11 :
    m9t08_03a_odBoxOk 6
      ⟨243, 244, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_12 :
    m9t08_03a_odBoxOk 6
      ⟨244, 245, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_13 :
    m9t08_03a_odBoxOk 6
      ⟨245, 246, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_14 :
    m9t08_03a_odBoxOk 6
      ⟨246, 247, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_15 :
    m9t08_03a_odBoxOk 6
      ⟨247, 248, 32, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_16 :
    m9t08_03a_odBoxOk 6
      ⟨248, 249, 32, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_17 :
    m9t08_03a_odBoxOk 6
      ⟨249, 250, 32, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_18 :
    m9t08_03a_odBoxOk 6
      ⟨250, 251, 32, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_19 :
    m9t08_03a_odBoxOk 6
      ⟨502, 503, 64, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_20 :
    m9t08_03a_odBoxOk 6
      ⟨503, 504, 64, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_21 :
    m9t08_03a_odBoxOk 6
      ⟨504, 505, 64, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_22 :
    m9t08_03a_odBoxOk 6
      ⟨505, 506, 64, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_23 :
    m9t08_03a_odBoxOk 6
      ⟨506, 507, 64, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_24 :
    m9t08_03a_odBoxOk 6
      ⟨507, 508, 64, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_25 :
    m9t08_03a_odBoxOk 6
      ⟨1016, 1017, 128, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_26 :
    m9t08_03a_odBoxOk 6
      ⟨1017, 1018, 128, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_27 :
    m9t08_03a_odBoxOk 6
      ⟨1018, 1019, 128, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_28 :
    m9t08_03a_odBoxOk 6
      ⟨1019, 1020, 128, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_29 :
    m9t08_03a_odBoxOk 6
      ⟨1020, 1021, 128, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_30 :
    m9t08_03a_odBoxOk 6
      ⟨1021, 1022, 128, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_31 :
    m9t08_03a_odBoxOk 6
      ⟨511, 512, 64, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_32 :
    m9t08_03a_odBoxOk 6
      ⟨512, 513, 64, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_33 :
    m9t08_03a_odBoxOk 6
      ⟨513, 514, 64, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_34 :
    m9t08_03a_odBoxOk 6
      ⟨514, 515, 64, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_35 :
    m9t08_03a_odBoxOk 6
      ⟨515, 516, 64, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_36 :
    m9t08_03a_odBoxOk 6
      ⟨516, 517, 64, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_37 :
    m9t08_03a_odBoxOk 6
      ⟨517, 519, 64, 52, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_38 :
    m9t08_03a_odBoxOk 6
      ⟨519, 521, 64, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_39 :
    m9t08_03a_odBoxOk 6
      ⟨521, 523, 64, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_40 :
    m9t08_03a_odBoxOk 6
      ⟨523, 525, 64, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_41 :
    m9t08_03a_odBoxOk 6
      ⟨525, 527, 64, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_42 :
    m9t08_03a_odBoxOk 6
      ⟨527, 529, 64, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_43 :
    m9t08_03a_odBoxOk 6
      ⟨529, 531, 64, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_44 :
    m9t08_03a_odBoxOk 6
      ⟨531, 533, 64, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_45 :
    m9t08_03a_odBoxOk 6
      ⟨533, 537, 64, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_46 :
    m9t08_03a_odBoxOk 6
      ⟨537, 541, 64, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_47 :
    m9t08_03a_odBoxOk 6
      ⟨541, 545, 64, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_48 :
    m9t08_03a_odBoxOk 6
      ⟨545, 549, 64, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_49 :
    m9t08_03a_odBoxOk 6
      ⟨549, 553, 64, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_50 :
    m9t08_03a_odBoxOk 6
      ⟨553, 557, 64, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_51 :
    m9t08_03a_odBoxOk 6
      ⟨557, 561, 64, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_52 :
    m9t08_03a_odBoxOk 6
      ⟨561, 565, 64, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_53 :
    m9t08_03a_odBoxOk 6
      ⟨565, 569, 64, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_54 :
    m9t08_03a_odBoxOk 6
      ⟨569, 573, 64, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_55 :
    m9t08_03a_odBoxOk 6
      ⟨573, 577, 64, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_56 :
    m9t08_03a_odBoxOk 6
      ⟨577, 581, 64, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_57 :
    m9t08_03a_odBoxOk 6
      ⟨581, 585, 64, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_58 :
    m9t08_03a_odBoxOk 6
      ⟨585, 589, 64, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_59 :
    m9t08_03a_odBoxOk 6
      ⟨589, 593, 64, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_60 :
    m9t08_03a_odBoxOk 6
      ⟨593, 597, 64, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_61 :
    m9t08_03a_odBoxOk 6
      ⟨597, 601, 64, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_62 :
    m9t08_03a_odBoxOk 6
      ⟨601, 605, 64, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_63 :
    m9t08_03a_odBoxOk 6
      ⟨605, 609, 64, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_64 :
    m9t08_03a_odBoxOk 6
      ⟨609, 613, 64, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_65 :
    m9t08_03a_odBoxOk 6
      ⟨613, 617, 64, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_66 :
    m9t08_03a_odBoxOk 6
      ⟨617, 621, 64, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_67 :
    m9t08_03a_odBoxOk 6
      ⟨621, 625, 64, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_68 :
    m9t08_03a_odBoxOk 6
      ⟨625, 629, 64, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_69 :
    m9t08_03a_odBoxOk 6
      ⟨629, 633, 64, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_70 :
    m9t08_03a_odBoxOk 6
      ⟨633, 637, 64, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_71 :
    m9t08_03a_odBoxOk 6
      ⟨637, 641, 64, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_72 :
    m9t08_03a_odBoxOk 6
      ⟨641, 645, 64, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_73 :
    m9t08_03a_odBoxOk 6
      ⟨645, 649, 64, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_74 :
    m9t08_03a_odBoxOk 6
      ⟨649, 653, 64, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_75 :
    m9t08_03a_odBoxOk 6
      ⟨653, 657, 64, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_76 :
    m9t08_03a_odBoxOk 6
      ⟨657, 661, 64, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_77 :
    m9t08_03a_odBoxOk 6
      ⟨661, 665, 64, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_78 :
    m9t08_03a_odBoxOk 6
      ⟨665, 669, 64, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_79 :
    m9t08_03a_odBoxOk 6
      ⟨669, 673, 64, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_80 :
    m9t08_03a_odBoxOk 6
      ⟨673, 677, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_81 :
    m9t08_03a_odBoxOk 6
      ⟨677, 681, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_82 :
    m9t08_03a_odBoxOk 6
      ⟨681, 685, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_83 :
    m9t08_03a_odBoxOk 6
      ⟨685, 689, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_84 :
    m9t08_03a_odBoxOk 6
      ⟨689, 693, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_85 :
    m9t08_03a_odBoxOk 6
      ⟨693, 697, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_86 :
    m9t08_03a_odBoxOk 6
      ⟨697, 699, 64, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_87 :
    m9t08_03a_odBoxOk 6
      ⟨699, 701, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_88 :
    m9t08_03a_odBoxOk 6
      ⟨701, 703, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_89 :
    m9t08_03a_odBoxOk 6
      ⟨703, 705, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_90 :
    m9t08_03a_odBoxOk 6
      ⟨705, 707, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_91 :
    m9t08_03a_odBoxOk 6
      ⟨707, 709, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_92 :
    m9t08_03a_odBoxOk 6
      ⟨709, 711, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_93 :
    m9t08_03a_odBoxOk 6
      ⟨711, 713, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_94 :
    m9t08_03a_odBoxOk 6
      ⟨713, 715, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_95 :
    m9t08_03a_odBoxOk 6
      ⟨715, 717, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_96 :
    m9t08_03a_odBoxOk 6
      ⟨717, 719, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_97 :
    m9t08_03a_odBoxOk 6
      ⟨719, 721, 64, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_98 :
    m9t08_03a_odBoxOk 6
      ⟨721, 723, 64, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_99 :
    m9t08_03a_odBoxOk 6
      ⟨723, 725, 64, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_100 :
    m9t08_03a_odBoxOk 6
      ⟨725, 727, 64, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_101 :
    m9t08_03a_odBoxOk 6
      ⟨727, 729, 64, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_102 :
    m9t08_03a_odBoxOk 6
      ⟨729, 731, 64, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_103 :
    m9t08_03a_odBoxOk 6
      ⟨731, 733, 64, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_104 :
    m9t08_03a_odBoxOk 6
      ⟨733, 735, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_105 :
    m9t08_03a_odBoxOk 6
      ⟨735, 737, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_106 :
    m9t08_03a_odBoxOk 6
      ⟨737, 739, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_107 :
    m9t08_03a_odBoxOk 6
      ⟨739, 741, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_108 :
    m9t08_03a_odBoxOk 6
      ⟨741, 743, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_109 :
    m9t08_03a_odBoxOk 6
      ⟨743, 745, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_110 :
    m9t08_03a_odBoxOk 6
      ⟨745, 747, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_111 :
    m9t08_03a_odBoxOk 6
      ⟨747, 749, 64, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_112 :
    m9t08_03a_odBoxOk 6
      ⟨749, 753, 64, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_113 :
    m9t08_03a_odBoxOk 6
      ⟨753, 757, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_114 :
    m9t08_03a_odBoxOk 6
      ⟨757, 761, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_115 :
    m9t08_03a_odBoxOk 6
      ⟨761, 765, 64, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_116 :
    m9t08_03a_odBoxOk 6
      ⟨765, 769, 64, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_117 :
    m9t08_03a_odBoxOk 6
      ⟨769, 773, 64, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_118 :
    m9t08_03a_odBoxOk 6
      ⟨773, 777, 64, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_119 :
    m9t08_03a_odBoxOk 6
      ⟨777, 781, 64, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_120 :
    m9t08_03a_odBoxOk 6
      ⟨781, 785, 64, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_121 :
    m9t08_03a_odBoxOk 6
      ⟨785, 789, 64, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_122 :
    m9t08_03a_odBoxOk 6
      ⟨789, 797, 64, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_123 :
    m9t08_03a_odBoxOk 6
      ⟨797, 805, 64, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_124 :
    m9t08_03a_odBoxOk 6
      ⟨805, 813, 64, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_125 :
    m9t08_03a_odBoxOk 6
      ⟨813, 821, 64, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_126 :
    m9t08_03a_odBoxOk 6
      ⟨821, 829, 64, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_127 :
    m9t08_03a_odBoxOk 6
      ⟨829, 837, 64, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_128 :
    m9t08_03a_odBoxOk 6
      ⟨837, 845, 64, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_129 :
    m9t08_03a_odBoxOk 6
      ⟨845, 853, 64, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_130 :
    m9t08_03a_odBoxOk 6
      ⟨853, 861, 64, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_131 :
    m9t08_03a_odBoxOk 6
      ⟨861, 869, 64, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_132 :
    m9t08_03a_odBoxOk 6
      ⟨869, 877, 64, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_133 :
    m9t08_03a_odBoxOk 6
      ⟨877, 885, 64, 47, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_134 :
    m9t08_03a_odBoxOk 6
      ⟨885, 901, 64, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_135 :
    m9t08_03a_odBoxOk 6
      ⟨901, 917, 64, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_136 :
    m9t08_03a_odBoxOk 6
      ⟨917, 933, 64, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_137 :
    m9t08_03a_odBoxOk 6
      ⟨933, 949, 64, 46, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_138 :
    m9t08_03a_odBoxOk 6
      ⟨949, 965, 64, 46, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_139 :
    m9t08_03a_odBoxOk 6
      ⟨965, 981, 64, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_140 :
    m9t08_03a_odBoxOk 6
      ⟨981, 997, 64, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_141 :
    m9t08_03a_odBoxOk 6
      ⟨997, 1013, 64, 45, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_142 :
    m9t08_03a_odBoxOk 6
      ⟨1013, 1029, 64, 45, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_143 :
    m9t08_03a_odBoxOk 6
      ⟨1029, 1045, 64, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_144 :
    m9t08_03a_odBoxOk 6
      ⟨1045, 1061, 64, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_145 :
    m9t08_03a_odBoxOk 6
      ⟨1061, 1077, 64, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_146 :
    m9t08_03a_odBoxOk 6
      ⟨1077, 1093, 64, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_147 :
    m9t08_03a_odBoxOk 6
      ⟨1093, 1125, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_148 :
    m9t08_03a_odBoxOk 6
      ⟨1125, 1157, 64, 43, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_149 :
    m9t08_03a_odBoxOk 6
      ⟨1157, 1189, 64, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_150 :
    m9t08_03a_odBoxOk 6
      ⟨1189, 1221, 64, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_151 :
    m9t08_03a_odBoxOk 6
      ⟨1221, 1253, 64, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_152 :
    m9t08_03a_odBoxOk 6
      ⟨1253, 1285, 64, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_153 :
    m9t08_03a_odBoxOk 6
      ⟨1285, 1317, 64, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_154 :
    m9t08_03a_odBoxOk 6
      ⟨1317, 1349, 64, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_155 :
    m9t08_03a_odBoxOk 6
      ⟨1349, 1381, 64, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_156 :
    m9t08_03a_odBoxOk 6
      ⟨1381, 1413, 64, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_157 :
    m9t08_03a_odBoxOk 6
      ⟨1413, 1445, 64, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_158 :
    m9t08_03a_odBoxOk 6
      ⟨1445, 1477, 64, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_159 :
    m9t08_03a_odBoxOk 6
      ⟨1477, 1509, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_160 :
    m9t08_03a_odBoxOk 6
      ⟨1509, 1541, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_161 :
    m9t08_03a_odBoxOk 6
      ⟨1541, 1573, 64, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_162 :
    m9t08_03a_odBoxOk 6
      ⟨1573, 1637, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_163 :
    m9t08_03a_odBoxOk 6
      ⟨1637, 1701, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_164 :
    m9t08_03a_odBoxOk 6
      ⟨1701, 1765, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_165 :
    m9t08_03a_odBoxOk 6
      ⟨1765, 1829, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_166 :
    m9t08_03a_odBoxOk 6
      ⟨1829, 1893, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_167 :
    m9t08_03a_odBoxOk 6
      ⟨1893, 1957, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_168 :
    m9t08_03a_odBoxOk 6
      ⟨1957, 2021, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_169 :
    m9t08_03a_odBoxOk 6
      ⟨2021, 2085, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_170 :
    m9t08_03a_odBoxOk 6
      ⟨2085, 2149, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_171 :
    m9t08_03a_odBoxOk 6
      ⟨2149, 2213, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_172 :
    m9t08_03a_odBoxOk 6
      ⟨2213, 2277, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_173 :
    m9t08_03a_odBoxOk 6
      ⟨2277, 2341, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_174 :
    m9t08_03a_odBoxOk 6
      ⟨2341, 2405, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_175 :
    m9t08_03a_odBoxOk 6
      ⟨2405, 2469, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_176 :
    m9t08_03a_odBoxOk 6
      ⟨2469, 2533, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_177 :
    m9t08_03a_odBoxOk 6
      ⟨2533, 2597, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_178 :
    m9t08_03a_odBoxOk 6
      ⟨2597, 2661, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_179 :
    m9t08_03a_odBoxOk 6
      ⟨2661, 2725, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_180 :
    m9t08_03a_odBoxOk 6
      ⟨2725, 2853, 64, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_181 :
    m9t08_03a_odBoxOk 6
      ⟨2853, 2981, 64, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_182 :
    m9t08_03a_odBoxOk 6
      ⟨2981, 3109, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_183 :
    m9t08_03a_odBoxOk 6
      ⟨3109, 3237, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_184 :
    m9t08_03a_odBoxOk 6
      ⟨3237, 3365, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_185 :
    m9t08_03a_odBoxOk 6
      ⟨3365, 3493, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_186 :
    m9t08_03a_odBoxOk 6
      ⟨3493, 3621, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_187 :
    m9t08_03a_odBoxOk 6
      ⟨7242, 7461, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_188 :
    m9t08_03a_odBoxOk 6
      ⟨7461, 7680, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_pPos m9t08_03a_pNeg m9t08_03a_pPosCol m9t08_03a_pNegCol
      1030 1031 2799 2800 2000 6
      60 1
      593 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_pPos m9t08_03a_pNeg m9t08_03a_pPosCol m9t08_03a_pNegCol
      1030 1031 2799 2800 2000 6
      60 1
      7 1 (m9t08_03a_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_59 <|
  hr
private theorem m9t08_03a_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_pPos m9t08_03a_pNeg m9t08_03a_pPosCol m9t08_03a_pNegCol
      1030 1031 2799 2800 2000 6
      60 1
      781 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_pPos m9t08_03a_pNeg m9t08_03a_pPosCol m9t08_03a_pNegCol
      1030 1031 2799 2800 2000 6
      60 1
      593 64 (m9t08_03a_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_119 <|
  hr
private theorem m9t08_03a_od6_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_pPos m9t08_03a_pNeg m9t08_03a_pPosCol m9t08_03a_pNegCol
      1030 1031 2799 2800 2000 6
      60 1
      2725 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_pPos m9t08_03a_pNeg m9t08_03a_pPosCol m9t08_03a_pNegCol
      1030 1031 2799 2800 2000 6
      60 1
      781 64 (m9t08_03a_od6_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_179 <|
  hr
private theorem m9t08_03a_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_pPos m9t08_03a_pNeg m9t08_03a_pPosCol m9t08_03a_pNegCol
      1030 1031 2799 2800 2000 6
      60 1
      2725 64 m9t08_03a_od6_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od6_188 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t08_03a_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_pPos m9t08_03a_pNeg m9t08_03a_pPosCol m9t08_03a_pNegCol
      1030 1031 2799 2800 2000 6
      60 1
      7 1 m9t08_03a_od6_boxes = true :=
  m9t08_03a_od6_ok_s0 <|
  m9t08_03a_od6_ok_s1 <|
  m9t08_03a_od6_ok_s2 <|
  m9t08_03a_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
