/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi01bCore

/-!
# Mixed Even Chunk 1 for `[0.506,0.5065]x[1.26625,1.27]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `m4hi_01b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4hi_01b_ev2_0 :
    m4hi_01b_evBoxOk 2 ⟨192, 193, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_1 :
    m4hi_01b_evBoxOk 2 ⟨193, 195, 64, 19, 8, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_2 :
    m4hi_01b_evBoxOk 2 ⟨195, 197, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_3 :
    m4hi_01b_evBoxOk 2 ⟨197, 199, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_4 :
    m4hi_01b_evBoxOk 2 ⟨199, 201, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_5 :
    m4hi_01b_evBoxOk 2 ⟨201, 203, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_6 :
    m4hi_01b_evBoxOk 2 ⟨203, 205, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_7 :
    m4hi_01b_evBoxOk 2 ⟨205, 207, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_8 :
    m4hi_01b_evBoxOk 2 ⟨207, 209, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_9 :
    m4hi_01b_evBoxOk 2 ⟨209, 211, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_10 :
    m4hi_01b_evBoxOk 2 ⟨211, 213, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_11 :
    m4hi_01b_evBoxOk 2 ⟨213, 217, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_12 :
    m4hi_01b_evBoxOk 2 ⟨217, 221, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_13 :
    m4hi_01b_evBoxOk 2 ⟨221, 225, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_14 :
    m4hi_01b_evBoxOk 2 ⟨225, 229, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_15 :
    m4hi_01b_evBoxOk 2 ⟨229, 233, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_16 :
    m4hi_01b_evBoxOk 2 ⟨233, 237, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_17 :
    m4hi_01b_evBoxOk 2 ⟨237, 241, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_18 :
    m4hi_01b_evBoxOk 2 ⟨241, 245, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_19 :
    m4hi_01b_evBoxOk 2 ⟨245, 249, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_20 :
    m4hi_01b_evBoxOk 2 ⟨249, 251, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_21 :
    m4hi_01b_evBoxOk 2 ⟨251, 253, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_22 :
    m4hi_01b_evBoxOk 2 ⟨253, 255, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_23 :
    m4hi_01b_evBoxOk 2 ⟨255, 257, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_24 :
    m4hi_01b_evBoxOk 2 ⟨257, 259, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_25 :
    m4hi_01b_evBoxOk 2 ⟨259, 261, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_26 :
    m4hi_01b_evBoxOk 2 ⟨261, 263, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_27 :
    m4hi_01b_evBoxOk 2 ⟨263, 265, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_28 :
    m4hi_01b_evBoxOk 2 ⟨265, 267, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_29 :
    m4hi_01b_evBoxOk 2 ⟨267, 269, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_30 :
    m4hi_01b_evBoxOk 2 ⟨269, 271, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_31 :
    m4hi_01b_evBoxOk 2 ⟨271, 272, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_32 :
    m4hi_01b_evBoxOk 2 ⟨272, 273, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_33 :
    m4hi_01b_evBoxOk 2 ⟨273, 274, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_34 :
    m4hi_01b_evBoxOk 2 ⟨274, 275, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_35 :
    m4hi_01b_evBoxOk 2 ⟨275, 276, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_36 :
    m4hi_01b_evBoxOk 2 ⟨276, 277, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_37 :
    m4hi_01b_evBoxOk 2 ⟨277, 278, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_38 :
    m4hi_01b_evBoxOk 2 ⟨278, 279, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_39 :
    m4hi_01b_evBoxOk 2 ⟨279, 280, 64, 18, 7, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_40 :
    m4hi_01b_evBoxOk 2 ⟨280, 281, 64, 18, 7, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_41 :
    m4hi_01b_evBoxOk 2 ⟨562, 563, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_42 :
    m4hi_01b_evBoxOk 2 ⟨563, 564, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_43 :
    m4hi_01b_evBoxOk 2 ⟨564, 565, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_44 :
    m4hi_01b_evBoxOk 2 ⟨565, 566, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_45 :
    m4hi_01b_evBoxOk 2 ⟨566, 567, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_46 :
    m4hi_01b_evBoxOk 2 ⟨567, 568, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_47 :
    m4hi_01b_evBoxOk 2 ⟨568, 569, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_48 :
    m4hi_01b_evBoxOk 2 ⟨569, 570, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_49 :
    m4hi_01b_evBoxOk 2 ⟨570, 571, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_50 :
    m4hi_01b_evBoxOk 2 ⟨571, 572, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_51 :
    m4hi_01b_evBoxOk 2 ⟨572, 573, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_52 :
    m4hi_01b_evBoxOk 2 ⟨573, 575, 128, 18, 7, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_53 :
    m4hi_01b_evBoxOk 2 ⟨575, 577, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_54 :
    m4hi_01b_evBoxOk 2 ⟨577, 579, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_55 :
    m4hi_01b_evBoxOk 2 ⟨579, 581, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_56 :
    m4hi_01b_evBoxOk 2 ⟨581, 583, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_57 :
    m4hi_01b_evBoxOk 2 ⟨583, 585, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_58 :
    m4hi_01b_evBoxOk 2 ⟨585, 587, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_59 :
    m4hi_01b_evBoxOk 2 ⟨587, 589, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_60 :
    m4hi_01b_evBoxOk 2 ⟨589, 591, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_61 :
    m4hi_01b_evBoxOk 2 ⟨591, 593, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_62 :
    m4hi_01b_evBoxOk 2 ⟨593, 597, 128, 18, 7, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_63 :
    m4hi_01b_evBoxOk 2 ⟨597, 601, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_64 :
    m4hi_01b_evBoxOk 2 ⟨601, 605, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_65 :
    m4hi_01b_evBoxOk 2 ⟨605, 609, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_66 :
    m4hi_01b_evBoxOk 2 ⟨609, 613, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_67 :
    m4hi_01b_evBoxOk 2 ⟨613, 617, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_68 :
    m4hi_01b_evBoxOk 2 ⟨617, 621, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_69 :
    m4hi_01b_evBoxOk 2 ⟨621, 625, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_70 :
    m4hi_01b_evBoxOk 2 ⟨625, 629, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_71 :
    m4hi_01b_evBoxOk 2 ⟨629, 633, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_72 :
    m4hi_01b_evBoxOk 2 ⟨633, 637, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_73 :
    m4hi_01b_evBoxOk 2 ⟨637, 641, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_74 :
    m4hi_01b_evBoxOk 2 ⟨641, 645, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_75 :
    m4hi_01b_evBoxOk 2 ⟨645, 649, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_76 :
    m4hi_01b_evBoxOk 2 ⟨649, 653, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_77 :
    m4hi_01b_evBoxOk 2 ⟨653, 657, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_78 :
    m4hi_01b_evBoxOk 2 ⟨657, 661, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_79 :
    m4hi_01b_evBoxOk 2 ⟨661, 665, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_80 :
    m4hi_01b_evBoxOk 2 ⟨665, 673, 128, 18, 7, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_81 :
    m4hi_01b_evBoxOk 2 ⟨673, 681, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_82 :
    m4hi_01b_evBoxOk 2 ⟨681, 689, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_83 :
    m4hi_01b_evBoxOk 2 ⟨689, 697, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_84 :
    m4hi_01b_evBoxOk 2 ⟨697, 705, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_85 :
    m4hi_01b_evBoxOk 2 ⟨705, 713, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_86 :
    m4hi_01b_evBoxOk 2 ⟨713, 721, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_87 :
    m4hi_01b_evBoxOk 2 ⟨721, 729, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_88 :
    m4hi_01b_evBoxOk 2 ⟨729, 737, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_89 :
    m4hi_01b_evBoxOk 2 ⟨737, 745, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_90 :
    m4hi_01b_evBoxOk 2 ⟨745, 753, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_91 :
    m4hi_01b_evBoxOk 2 ⟨753, 761, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_92 :
    m4hi_01b_evBoxOk 2 ⟨761, 769, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_93 :
    m4hi_01b_evBoxOk 2 ⟨769, 777, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_94 :
    m4hi_01b_evBoxOk 2 ⟨777, 785, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_95 :
    m4hi_01b_evBoxOk 2 ⟨785, 793, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_96 :
    m4hi_01b_evBoxOk 2 ⟨793, 801, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_97 :
    m4hi_01b_evBoxOk 2 ⟨801, 809, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_98 :
    m4hi_01b_evBoxOk 2 ⟨809, 817, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_99 :
    m4hi_01b_evBoxOk 2 ⟨817, 825, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_100 :
    m4hi_01b_evBoxOk 2 ⟨825, 833, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_101 :
    m4hi_01b_evBoxOk 2 ⟨833, 841, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_102 :
    m4hi_01b_evBoxOk 2 ⟨841, 849, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_103 :
    m4hi_01b_evBoxOk 2 ⟨849, 857, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_104 :
    m4hi_01b_evBoxOk 2 ⟨857, 865, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_105 :
    m4hi_01b_evBoxOk 2 ⟨865, 873, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_106 :
    m4hi_01b_evBoxOk 2 ⟨873, 881, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_107 :
    m4hi_01b_evBoxOk 2 ⟨881, 889, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_108 :
    m4hi_01b_evBoxOk 2 ⟨889, 897, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_109 :
    m4hi_01b_evBoxOk 2 ⟨897, 905, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_110 :
    m4hi_01b_evBoxOk 2 ⟨905, 913, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_111 :
    m4hi_01b_evBoxOk 2 ⟨913, 921, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_112 :
    m4hi_01b_evBoxOk 2 ⟨921, 929, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_113 :
    m4hi_01b_evBoxOk 2 ⟨929, 937, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_114 :
    m4hi_01b_evBoxOk 2 ⟨937, 945, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_115 :
    m4hi_01b_evBoxOk 2 ⟨945, 953, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_116 :
    m4hi_01b_evBoxOk 2 ⟨953, 961, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_117 :
    m4hi_01b_evBoxOk 2 ⟨961, 969, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_118 :
    m4hi_01b_evBoxOk 2 ⟨969, 977, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_119 :
    m4hi_01b_evBoxOk 2 ⟨977, 985, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_120 :
    m4hi_01b_evBoxOk 2 ⟨985, 993, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_121 :
    m4hi_01b_evBoxOk 2 ⟨993, 1001, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_122 :
    m4hi_01b_evBoxOk 2 ⟨1001, 1017, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_123 :
    m4hi_01b_evBoxOk 2 ⟨1017, 1033, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_124 :
    m4hi_01b_evBoxOk 2 ⟨1033, 1049, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_125 :
    m4hi_01b_evBoxOk 2 ⟨1049, 1065, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_126 :
    m4hi_01b_evBoxOk 2 ⟨1065, 1081, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_127 :
    m4hi_01b_evBoxOk 2 ⟨1081, 1097, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_128 :
    m4hi_01b_evBoxOk 2 ⟨1097, 1113, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_129 :
    m4hi_01b_evBoxOk 2 ⟨1113, 1129, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_130 :
    m4hi_01b_evBoxOk 2 ⟨1129, 1145, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_131 :
    m4hi_01b_evBoxOk 2 ⟨1145, 1161, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_132 :
    m4hi_01b_evBoxOk 2 ⟨1161, 1177, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_133 :
    m4hi_01b_evBoxOk 2 ⟨1177, 1193, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_134 :
    m4hi_01b_evBoxOk 2 ⟨1193, 1209, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_135 :
    m4hi_01b_evBoxOk 2 ⟨1209, 1225, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_136 :
    m4hi_01b_evBoxOk 2 ⟨1225, 1241, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_137 :
    m4hi_01b_evBoxOk 2 ⟨1241, 1273, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_138 :
    m4hi_01b_evBoxOk 2 ⟨1273, 1305, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_139 :
    m4hi_01b_evBoxOk 2 ⟨1305, 1337, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_140 :
    m4hi_01b_evBoxOk 2 ⟨1337, 1369, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_141 :
    m4hi_01b_evBoxOk 2 ⟨1369, 1401, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_142 :
    m4hi_01b_evBoxOk 2 ⟨1401, 1433, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_143 :
    m4hi_01b_evBoxOk 2 ⟨1433, 1465, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_144 :
    m4hi_01b_evBoxOk 2 ⟨1465, 1497, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_145 :
    m4hi_01b_evBoxOk 2 ⟨1497, 1529, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_146 :
    m4hi_01b_evBoxOk 2 ⟨1529, 1561, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_147 :
    m4hi_01b_evBoxOk 2 ⟨1561, 1593, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_148 :
    m4hi_01b_evBoxOk 2 ⟨1593, 1625, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_149 :
    m4hi_01b_evBoxOk 2 ⟨1625, 1657, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_150 :
    m4hi_01b_evBoxOk 2 ⟨1657, 1689, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_151 :
    m4hi_01b_evBoxOk 2 ⟨1689, 1753, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_152 :
    m4hi_01b_evBoxOk 2 ⟨1753, 1817, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_153 :
    m4hi_01b_evBoxOk 2 ⟨1817, 1881, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_154 :
    m4hi_01b_evBoxOk 2 ⟨1881, 1945, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_155 :
    m4hi_01b_evBoxOk 2 ⟨1945, 2009, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_156 :
    m4hi_01b_evBoxOk 2 ⟨2009, 2073, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_157 :
    m4hi_01b_evBoxOk 2 ⟨2073, 2137, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_158 :
    m4hi_01b_evBoxOk 2 ⟨2137, 2201, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_159 :
    m4hi_01b_evBoxOk 2 ⟨2201, 2265, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_160 :
    m4hi_01b_evBoxOk 2 ⟨2265, 2329, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_161 :
    m4hi_01b_evBoxOk 2 ⟨2329, 2393, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_162 :
    m4hi_01b_evBoxOk 2 ⟨2393, 2457, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_163 :
    m4hi_01b_evBoxOk 2 ⟨2457, 2521, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_164 :
    m4hi_01b_evBoxOk 2 ⟨2521, 2585, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_165 :
    m4hi_01b_evBoxOk 2 ⟨2585, 2649, 128, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_166 :
    m4hi_01b_evBoxOk 2 ⟨2649, 2713, 128, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_167 :
    m4hi_01b_evBoxOk 2 ⟨2713, 2841, 128, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_168 :
    m4hi_01b_evBoxOk 2 ⟨2841, 2969, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_169 :
    m4hi_01b_evBoxOk 2 ⟨2969, 3097, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_170 :
    m4hi_01b_evBoxOk 2 ⟨3097, 3225, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_171 :
    m4hi_01b_evBoxOk 2 ⟨3225, 3353, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_172 :
    m4hi_01b_evBoxOk 2 ⟨3353, 3481, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_173 :
    m4hi_01b_evBoxOk 2 ⟨3481, 3609, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_174 :
    m4hi_01b_evBoxOk 2 ⟨3609, 3737, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_175 :
    m4hi_01b_evBoxOk 2 ⟨3737, 3865, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_176 :
    m4hi_01b_evBoxOk 2 ⟨3865, 3993, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_177 :
    m4hi_01b_evBoxOk 2 ⟨3993, 4121, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_178 :
    m4hi_01b_evBoxOk 2 ⟨4121, 4249, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_179 :
    m4hi_01b_evBoxOk 2 ⟨4249, 4377, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_180 :
    m4hi_01b_evBoxOk 2 ⟨4377, 4505, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_181 :
    m4hi_01b_evBoxOk 2 ⟨4505, 4633, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_182 :
    m4hi_01b_evBoxOk 2 ⟨4633, 4761, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_183 :
    m4hi_01b_evBoxOk 2 ⟨4761, 4889, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_184 :
    m4hi_01b_evBoxOk 2 ⟨4889, 5120, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev2_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01b_m11 m4hi_01b_m12 m4hi_01b_m22
      m4hi_01b_m11Col m4hi_01b_m12Col m4hi_01b_m22Col
      m4hi_01b_hsI m4hi_01b_hσI m4hi_01b_heI
      2 40 1
      589 128 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01b_m11 m4hi_01b_m12 m4hi_01b_m22
      m4hi_01b_m11Col m4hi_01b_m12Col m4hi_01b_m22Col
      m4hi_01b_hsI m4hi_01b_hσI m4hi_01b_heI
      2 40 1
      3 1 (m4hi_01b_ev2_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_59 <|
  hr
private theorem m4hi_01b_ev2_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01b_m11 m4hi_01b_m12 m4hi_01b_m22
      m4hi_01b_m11Col m4hi_01b_m12Col m4hi_01b_m22Col
      m4hi_01b_hsI m4hi_01b_hσI m4hi_01b_heI
      2 40 1
      985 128 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01b_m11 m4hi_01b_m12 m4hi_01b_m22
      m4hi_01b_m11Col m4hi_01b_m12Col m4hi_01b_m22Col
      m4hi_01b_hsI m4hi_01b_hσI m4hi_01b_heI
      2 40 1
      589 128 (m4hi_01b_ev2_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_119 <|
  hr
private theorem m4hi_01b_ev2_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01b_m11 m4hi_01b_m12 m4hi_01b_m22
      m4hi_01b_m11Col m4hi_01b_m12Col m4hi_01b_m22Col
      m4hi_01b_hsI m4hi_01b_hσI m4hi_01b_heI
      2 40 1
      4377 128 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01b_m11 m4hi_01b_m12 m4hi_01b_m22
      m4hi_01b_m11Col m4hi_01b_m12Col m4hi_01b_m22Col
      m4hi_01b_hsI m4hi_01b_hσI m4hi_01b_heI
      2 40 1
      985 128 (m4hi_01b_ev2_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_179 <|
  hr
private theorem m4hi_01b_ev2_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01b_m11 m4hi_01b_m12 m4hi_01b_m22
      m4hi_01b_m11Col m4hi_01b_m12Col m4hi_01b_m22Col
      m4hi_01b_hsI m4hi_01b_hσI m4hi_01b_heI
      2 40 1
      4377 128 m4hi_01b_ev2_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev2_184 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m4hi_01b_ev2_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01b_m11 m4hi_01b_m12 m4hi_01b_m22
      m4hi_01b_m11Col m4hi_01b_m12Col m4hi_01b_m22Col
      m4hi_01b_hsI m4hi_01b_hσI m4hi_01b_heI
      2 40 1
      3 1 m4hi_01b_ev2_boxes = true :=
  m4hi_01b_ev2_ok_s0 <|
  m4hi_01b_ev2_ok_s1 <|
  m4hi_01b_ev2_ok_s2 <|
  m4hi_01b_ev2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
