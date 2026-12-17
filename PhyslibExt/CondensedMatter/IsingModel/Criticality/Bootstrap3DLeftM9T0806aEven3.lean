/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0806aCore

/-!
# Mixed Even Chunk 3 for `[0.516,0.5165]x[1.399,1.3995]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m9t08_06a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_06a_ev6_0 :
    m9t08_06a_evBoxOk 6 ⟨896, 897, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_1 :
    m9t08_06a_evBoxOk 6 ⟨897, 898, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_2 :
    m9t08_06a_evBoxOk 6 ⟨898, 899, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_3 :
    m9t08_06a_evBoxOk 6 ⟨899, 900, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_4 :
    m9t08_06a_evBoxOk 6 ⟨900, 901, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_5 :
    m9t08_06a_evBoxOk 6 ⟨901, 902, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_6 :
    m9t08_06a_evBoxOk 6 ⟨902, 903, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_7 :
    m9t08_06a_evBoxOk 6 ⟨903, 904, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_8 :
    m9t08_06a_evBoxOk 6 ⟨904, 905, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_9 :
    m9t08_06a_evBoxOk 6 ⟨905, 906, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_10 :
    m9t08_06a_evBoxOk 6 ⟨453, 454, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_11 :
    m9t08_06a_evBoxOk 6 ⟨454, 455, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_12 :
    m9t08_06a_evBoxOk 6 ⟨455, 456, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_13 :
    m9t08_06a_evBoxOk 6 ⟨456, 457, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_14 :
    m9t08_06a_evBoxOk 6 ⟨457, 458, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_15 :
    m9t08_06a_evBoxOk 6 ⟨458, 459, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_16 :
    m9t08_06a_evBoxOk 6 ⟨459, 460, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_17 :
    m9t08_06a_evBoxOk 6 ⟨460, 461, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_18 :
    m9t08_06a_evBoxOk 6 ⟨461, 462, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_19 :
    m9t08_06a_evBoxOk 6 ⟨462, 463, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_20 :
    m9t08_06a_evBoxOk 6 ⟨463, 464, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_21 :
    m9t08_06a_evBoxOk 6 ⟨464, 465, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_22 :
    m9t08_06a_evBoxOk 6 ⟨465, 466, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_23 :
    m9t08_06a_evBoxOk 6 ⟨233, 234, 32, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_24 :
    m9t08_06a_evBoxOk 6 ⟨234, 235, 32, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_25 :
    m9t08_06a_evBoxOk 6 ⟨235, 236, 32, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_26 :
    m9t08_06a_evBoxOk 6 ⟨236, 237, 32, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_27 :
    m9t08_06a_evBoxOk 6 ⟨237, 238, 32, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_28 :
    m9t08_06a_evBoxOk 6 ⟨238, 239, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_29 :
    m9t08_06a_evBoxOk 6 ⟨239, 240, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_30 :
    m9t08_06a_evBoxOk 6 ⟨240, 241, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_31 :
    m9t08_06a_evBoxOk 6 ⟨241, 242, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_32 :
    m9t08_06a_evBoxOk 6 ⟨242, 243, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_33 :
    m9t08_06a_evBoxOk 6 ⟨243, 244, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_34 :
    m9t08_06a_evBoxOk 6 ⟨244, 245, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_35 :
    m9t08_06a_evBoxOk 6 ⟨245, 246, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_36 :
    m9t08_06a_evBoxOk 6 ⟨246, 247, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_37 :
    m9t08_06a_evBoxOk 6 ⟨247, 248, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_38 :
    m9t08_06a_evBoxOk 6 ⟨248, 249, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_39 :
    m9t08_06a_evBoxOk 6 ⟨249, 250, 32, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_40 :
    m9t08_06a_evBoxOk 6 ⟨250, 251, 32, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_41 :
    m9t08_06a_evBoxOk 6 ⟨251, 252, 32, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_42 :
    m9t08_06a_evBoxOk 6 ⟨252, 253, 32, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_43 :
    m9t08_06a_evBoxOk 6 ⟨253, 254, 32, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_44 :
    m9t08_06a_evBoxOk 6 ⟨508, 509, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_45 :
    m9t08_06a_evBoxOk 6 ⟨509, 510, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_46 :
    m9t08_06a_evBoxOk 6 ⟨510, 511, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_47 :
    m9t08_06a_evBoxOk 6 ⟨511, 512, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_48 :
    m9t08_06a_evBoxOk 6 ⟨512, 513, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_49 :
    m9t08_06a_evBoxOk 6 ⟨513, 514, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_50 :
    m9t08_06a_evBoxOk 6 ⟨514, 515, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_51 :
    m9t08_06a_evBoxOk 6 ⟨515, 516, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_52 :
    m9t08_06a_evBoxOk 6 ⟨516, 517, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_53 :
    m9t08_06a_evBoxOk 6 ⟨517, 518, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_54 :
    m9t08_06a_evBoxOk 6 ⟨518, 519, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_55 :
    m9t08_06a_evBoxOk 6 ⟨519, 520, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_56 :
    m9t08_06a_evBoxOk 6 ⟨520, 521, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_57 :
    m9t08_06a_evBoxOk 6 ⟨521, 522, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_58 :
    m9t08_06a_evBoxOk 6 ⟨522, 523, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_59 :
    m9t08_06a_evBoxOk 6 ⟨523, 524, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_60 :
    m9t08_06a_evBoxOk 6 ⟨524, 525, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_61 :
    m9t08_06a_evBoxOk 6 ⟨525, 526, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_62 :
    m9t08_06a_evBoxOk 6 ⟨526, 527, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_63 :
    m9t08_06a_evBoxOk 6 ⟨527, 528, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_64 :
    m9t08_06a_evBoxOk 6 ⟨528, 529, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_65 :
    m9t08_06a_evBoxOk 6 ⟨529, 530, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_66 :
    m9t08_06a_evBoxOk 6 ⟨530, 531, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_67 :
    m9t08_06a_evBoxOk 6 ⟨531, 532, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_68 :
    m9t08_06a_evBoxOk 6 ⟨532, 533, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_69 :
    m9t08_06a_evBoxOk 6 ⟨533, 534, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_70 :
    m9t08_06a_evBoxOk 6 ⟨1068, 1069, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_71 :
    m9t08_06a_evBoxOk 6 ⟨1069, 1070, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_72 :
    m9t08_06a_evBoxOk 6 ⟨1070, 1071, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_73 :
    m9t08_06a_evBoxOk 6 ⟨1071, 1072, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_74 :
    m9t08_06a_evBoxOk 6 ⟨1072, 1073, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_75 :
    m9t08_06a_evBoxOk 6 ⟨1073, 1074, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_76 :
    m9t08_06a_evBoxOk 6 ⟨1074, 1075, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_77 :
    m9t08_06a_evBoxOk 6 ⟨1075, 1076, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_78 :
    m9t08_06a_evBoxOk 6 ⟨1076, 1077, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_79 :
    m9t08_06a_evBoxOk 6 ⟨1077, 1078, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_80 :
    m9t08_06a_evBoxOk 6 ⟨1078, 1079, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_81 :
    m9t08_06a_evBoxOk 6 ⟨1079, 1080, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_82 :
    m9t08_06a_evBoxOk 6 ⟨1080, 1081, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_83 :
    m9t08_06a_evBoxOk 6 ⟨1081, 1082, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_84 :
    m9t08_06a_evBoxOk 6 ⟨1082, 1083, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_85 :
    m9t08_06a_evBoxOk 6 ⟨1083, 1084, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_86 :
    m9t08_06a_evBoxOk 6 ⟨1084, 1085, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_87 :
    m9t08_06a_evBoxOk 6 ⟨1085, 1086, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_88 :
    m9t08_06a_evBoxOk 6 ⟨1086, 1087, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_89 :
    m9t08_06a_evBoxOk 6 ⟨1087, 1088, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_90 :
    m9t08_06a_evBoxOk 6 ⟨1088, 1089, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_91 :
    m9t08_06a_evBoxOk 6 ⟨1089, 1090, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_92 :
    m9t08_06a_evBoxOk 6 ⟨1090, 1091, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_93 :
    m9t08_06a_evBoxOk 6 ⟨1091, 1092, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_94 :
    m9t08_06a_evBoxOk 6 ⟨1092, 1093, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_95 :
    m9t08_06a_evBoxOk 6 ⟨1093, 1094, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_96 :
    m9t08_06a_evBoxOk 6 ⟨1094, 1095, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_97 :
    m9t08_06a_evBoxOk 6 ⟨1095, 1096, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_98 :
    m9t08_06a_evBoxOk 6 ⟨548, 549, 64, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_99 :
    m9t08_06a_evBoxOk 6 ⟨549, 550, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_100 :
    m9t08_06a_evBoxOk 6 ⟨550, 551, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_101 :
    m9t08_06a_evBoxOk 6 ⟨551, 552, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_102 :
    m9t08_06a_evBoxOk 6 ⟨552, 553, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_103 :
    m9t08_06a_evBoxOk 6 ⟨553, 554, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_104 :
    m9t08_06a_evBoxOk 6 ⟨554, 555, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_105 :
    m9t08_06a_evBoxOk 6 ⟨555, 556, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_106 :
    m9t08_06a_evBoxOk 6 ⟨556, 557, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_107 :
    m9t08_06a_evBoxOk 6 ⟨557, 558, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_108 :
    m9t08_06a_evBoxOk 6 ⟨558, 559, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_109 :
    m9t08_06a_evBoxOk 6 ⟨559, 560, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_110 :
    m9t08_06a_evBoxOk 6 ⟨560, 561, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_111 :
    m9t08_06a_evBoxOk 6 ⟨561, 562, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_112 :
    m9t08_06a_evBoxOk 6 ⟨562, 563, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_113 :
    m9t08_06a_evBoxOk 6 ⟨563, 564, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_114 :
    m9t08_06a_evBoxOk 6 ⟨564, 565, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_115 :
    m9t08_06a_evBoxOk 6 ⟨565, 566, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_116 :
    m9t08_06a_evBoxOk 6 ⟨566, 567, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_117 :
    m9t08_06a_evBoxOk 6 ⟨567, 568, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_118 :
    m9t08_06a_evBoxOk 6 ⟨284, 285, 32, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_119 :
    m9t08_06a_evBoxOk 6 ⟨285, 286, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_120 :
    m9t08_06a_evBoxOk 6 ⟨286, 287, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_121 :
    m9t08_06a_evBoxOk 6 ⟨287, 288, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_122 :
    m9t08_06a_evBoxOk 6 ⟨288, 289, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_123 :
    m9t08_06a_evBoxOk 6 ⟨289, 290, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_124 :
    m9t08_06a_evBoxOk 6 ⟨290, 291, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_125 :
    m9t08_06a_evBoxOk 6 ⟨291, 292, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_126 :
    m9t08_06a_evBoxOk 6 ⟨292, 293, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_127 :
    m9t08_06a_evBoxOk 6 ⟨293, 294, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_128 :
    m9t08_06a_evBoxOk 6 ⟨294, 295, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_129 :
    m9t08_06a_evBoxOk 6 ⟨295, 296, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_130 :
    m9t08_06a_evBoxOk 6 ⟨296, 297, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_131 :
    m9t08_06a_evBoxOk 6 ⟨297, 298, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_132 :
    m9t08_06a_evBoxOk 6 ⟨298, 299, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_133 :
    m9t08_06a_evBoxOk 6 ⟨299, 300, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_134 :
    m9t08_06a_evBoxOk 6 ⟨300, 301, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_135 :
    m9t08_06a_evBoxOk 6 ⟨301, 302, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_136 :
    m9t08_06a_evBoxOk 6 ⟨302, 303, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_137 :
    m9t08_06a_evBoxOk 6 ⟨303, 304, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_138 :
    m9t08_06a_evBoxOk 6 ⟨304, 305, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_139 :
    m9t08_06a_evBoxOk 6 ⟨305, 306, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_140 :
    m9t08_06a_evBoxOk 6 ⟨306, 307, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_141 :
    m9t08_06a_evBoxOk 6 ⟨307, 308, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_142 :
    m9t08_06a_evBoxOk 6 ⟨308, 309, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_143 :
    m9t08_06a_evBoxOk 6 ⟨309, 310, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_144 :
    m9t08_06a_evBoxOk 6 ⟨310, 311, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_145 :
    m9t08_06a_evBoxOk 6 ⟨311, 312, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_146 :
    m9t08_06a_evBoxOk 6 ⟨312, 313, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_147 :
    m9t08_06a_evBoxOk 6 ⟨313, 314, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_148 :
    m9t08_06a_evBoxOk 6 ⟨314, 315, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_149 :
    m9t08_06a_evBoxOk 6 ⟨315, 316, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_150 :
    m9t08_06a_evBoxOk 6 ⟨316, 317, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_151 :
    m9t08_06a_evBoxOk 6 ⟨317, 318, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_152 :
    m9t08_06a_evBoxOk 6 ⟨318, 319, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_153 :
    m9t08_06a_evBoxOk 6 ⟨319, 320, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_154 :
    m9t08_06a_evBoxOk 6 ⟨320, 321, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_155 :
    m9t08_06a_evBoxOk 6 ⟨321, 322, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_156 :
    m9t08_06a_evBoxOk 6 ⟨322, 323, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_157 :
    m9t08_06a_evBoxOk 6 ⟨323, 324, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_158 :
    m9t08_06a_evBoxOk 6 ⟨324, 325, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_159 :
    m9t08_06a_evBoxOk 6 ⟨325, 326, 32, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_160 :
    m9t08_06a_evBoxOk 6 ⟨326, 327, 32, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_161 :
    m9t08_06a_evBoxOk 6 ⟨327, 328, 32, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_162 :
    m9t08_06a_evBoxOk 6 ⟨656, 657, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_163 :
    m9t08_06a_evBoxOk 6 ⟨657, 658, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_164 :
    m9t08_06a_evBoxOk 6 ⟨658, 659, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_165 :
    m9t08_06a_evBoxOk 6 ⟨659, 660, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_166 :
    m9t08_06a_evBoxOk 6 ⟨660, 661, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_167 :
    m9t08_06a_evBoxOk 6 ⟨661, 662, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_168 :
    m9t08_06a_evBoxOk 6 ⟨662, 663, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_169 :
    m9t08_06a_evBoxOk 6 ⟨663, 664, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_170 :
    m9t08_06a_evBoxOk 6 ⟨664, 665, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_171 :
    m9t08_06a_evBoxOk 6 ⟨665, 666, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_172 :
    m9t08_06a_evBoxOk 6 ⟨666, 667, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_173 :
    m9t08_06a_evBoxOk 6 ⟨667, 668, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_174 :
    m9t08_06a_evBoxOk 6 ⟨668, 669, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_175 :
    m9t08_06a_evBoxOk 6 ⟨669, 670, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_176 :
    m9t08_06a_evBoxOk 6 ⟨670, 671, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_177 :
    m9t08_06a_evBoxOk 6 ⟨671, 672, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_178 :
    m9t08_06a_evBoxOk 6 ⟨672, 673, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_179 :
    m9t08_06a_evBoxOk 6 ⟨673, 674, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_180 :
    m9t08_06a_evBoxOk 6 ⟨674, 675, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_181 :
    m9t08_06a_evBoxOk 6 ⟨675, 676, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_182 :
    m9t08_06a_evBoxOk 6 ⟨676, 677, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_183 :
    m9t08_06a_evBoxOk 6 ⟨677, 678, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_184 :
    m9t08_06a_evBoxOk 6 ⟨678, 679, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_185 :
    m9t08_06a_evBoxOk 6 ⟨679, 680, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_186 :
    m9t08_06a_evBoxOk 6 ⟨680, 681, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_187 :
    m9t08_06a_evBoxOk 6 ⟨681, 682, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_188 :
    m9t08_06a_evBoxOk 6 ⟨682, 683, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_189 :
    m9t08_06a_evBoxOk 6 ⟨683, 684, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_190 :
    m9t08_06a_evBoxOk 6 ⟨684, 685, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_191 :
    m9t08_06a_evBoxOk 6 ⟨685, 686, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_192 :
    m9t08_06a_evBoxOk 6 ⟨686, 687, 64, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_193 :
    m9t08_06a_evBoxOk 6 ⟨687, 688, 64, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_194 :
    m9t08_06a_evBoxOk 6 ⟨688, 689, 64, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_195 :
    m9t08_06a_evBoxOk 6 ⟨1378, 1379, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_196 :
    m9t08_06a_evBoxOk 6 ⟨1379, 1380, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_197 :
    m9t08_06a_evBoxOk 6 ⟨1380, 1381, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_198 :
    m9t08_06a_evBoxOk 6 ⟨1381, 1382, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_199 :
    m9t08_06a_evBoxOk 6 ⟨1382, 1383, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_200 :
    m9t08_06a_evBoxOk 6 ⟨1383, 1384, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_201 :
    m9t08_06a_evBoxOk 6 ⟨1384, 1385, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_202 :
    m9t08_06a_evBoxOk 6 ⟨1385, 1387, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_203 :
    m9t08_06a_evBoxOk 6 ⟨1387, 1389, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_204 :
    m9t08_06a_evBoxOk 6 ⟨1389, 1391, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_205 :
    m9t08_06a_evBoxOk 6 ⟨1391, 1393, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_206 :
    m9t08_06a_evBoxOk 6 ⟨1393, 1395, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_207 :
    m9t08_06a_evBoxOk 6 ⟨1395, 1397, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_208 :
    m9t08_06a_evBoxOk 6 ⟨1397, 1399, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_209 :
    m9t08_06a_evBoxOk 6 ⟨1399, 1401, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_210 :
    m9t08_06a_evBoxOk 6 ⟨1401, 1403, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_211 :
    m9t08_06a_evBoxOk 6 ⟨1403, 1405, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_212 :
    m9t08_06a_evBoxOk 6 ⟨1405, 1407, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_213 :
    m9t08_06a_evBoxOk 6 ⟨1407, 1409, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_214 :
    m9t08_06a_evBoxOk 6 ⟨1409, 1411, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_215 :
    m9t08_06a_evBoxOk 6 ⟨1411, 1413, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_216 :
    m9t08_06a_evBoxOk 6 ⟨1413, 1415, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_217 :
    m9t08_06a_evBoxOk 6 ⟨1415, 1417, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_218 :
    m9t08_06a_evBoxOk 6 ⟨1417, 1419, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_219 :
    m9t08_06a_evBoxOk 6 ⟨1419, 1421, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_220 :
    m9t08_06a_evBoxOk 6 ⟨1421, 1423, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_221 :
    m9t08_06a_evBoxOk 6 ⟨1423, 1425, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_222 :
    m9t08_06a_evBoxOk 6 ⟨1425, 1427, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_223 :
    m9t08_06a_evBoxOk 6 ⟨1427, 1429, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_224 :
    m9t08_06a_evBoxOk 6 ⟨1429, 1431, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_225 :
    m9t08_06a_evBoxOk 6 ⟨1431, 1433, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_226 :
    m9t08_06a_evBoxOk 6 ⟨1433, 1435, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_227 :
    m9t08_06a_evBoxOk 6 ⟨1435, 1437, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_228 :
    m9t08_06a_evBoxOk 6 ⟨1437, 1439, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_229 :
    m9t08_06a_evBoxOk 6 ⟨1439, 1441, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_230 :
    m9t08_06a_evBoxOk 6 ⟨1441, 1443, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_231 :
    m9t08_06a_evBoxOk 6 ⟨1443, 1445, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_232 :
    m9t08_06a_evBoxOk 6 ⟨1445, 1447, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_233 :
    m9t08_06a_evBoxOk 6 ⟨1447, 1449, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_234 :
    m9t08_06a_evBoxOk 6 ⟨1449, 1453, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_235 :
    m9t08_06a_evBoxOk 6 ⟨1453, 1457, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_236 :
    m9t08_06a_evBoxOk 6 ⟨1457, 1461, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_237 :
    m9t08_06a_evBoxOk 6 ⟨1461, 1465, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_238 :
    m9t08_06a_evBoxOk 6 ⟨1465, 1469, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_239 :
    m9t08_06a_evBoxOk 6 ⟨1469, 1473, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_240 :
    m9t08_06a_evBoxOk 6 ⟨1473, 1477, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_241 :
    m9t08_06a_evBoxOk 6 ⟨1477, 1481, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_242 :
    m9t08_06a_evBoxOk 6 ⟨1481, 1485, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_243 :
    m9t08_06a_evBoxOk 6 ⟨1485, 1489, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_244 :
    m9t08_06a_evBoxOk 6 ⟨1489, 1493, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_245 :
    m9t08_06a_evBoxOk 6 ⟨1493, 1497, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_246 :
    m9t08_06a_evBoxOk 6 ⟨1497, 1501, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_247 :
    m9t08_06a_evBoxOk 6 ⟨1501, 1505, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_248 :
    m9t08_06a_evBoxOk 6 ⟨1505, 1509, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_249 :
    m9t08_06a_evBoxOk 6 ⟨1509, 1513, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_250 :
    m9t08_06a_evBoxOk 6 ⟨1513, 1517, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_251 :
    m9t08_06a_evBoxOk 6 ⟨1517, 1521, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_252 :
    m9t08_06a_evBoxOk 6 ⟨1521, 1525, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_253 :
    m9t08_06a_evBoxOk 6 ⟨1525, 1529, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_254 :
    m9t08_06a_evBoxOk 6 ⟨1529, 1533, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_255 :
    m9t08_06a_evBoxOk 6 ⟨1533, 1537, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_256 :
    m9t08_06a_evBoxOk 6 ⟨1537, 1541, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_257 :
    m9t08_06a_evBoxOk 6 ⟨1541, 1545, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_258 :
    m9t08_06a_evBoxOk 6 ⟨1545, 1549, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_259 :
    m9t08_06a_evBoxOk 6 ⟨1549, 1553, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_260 :
    m9t08_06a_evBoxOk 6 ⟨1553, 1557, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_261 :
    m9t08_06a_evBoxOk 6 ⟨1557, 1561, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_262 :
    m9t08_06a_evBoxOk 6 ⟨1561, 1565, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_263 :
    m9t08_06a_evBoxOk 6 ⟨1565, 1573, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_264 :
    m9t08_06a_evBoxOk 6 ⟨1573, 1581, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_265 :
    m9t08_06a_evBoxOk 6 ⟨1581, 1589, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_266 :
    m9t08_06a_evBoxOk 6 ⟨1589, 1597, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_267 :
    m9t08_06a_evBoxOk 6 ⟨1597, 1605, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_268 :
    m9t08_06a_evBoxOk 6 ⟨1605, 1613, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_269 :
    m9t08_06a_evBoxOk 6 ⟨1613, 1621, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_270 :
    m9t08_06a_evBoxOk 6 ⟨1621, 1629, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_271 :
    m9t08_06a_evBoxOk 6 ⟨1629, 1637, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_272 :
    m9t08_06a_evBoxOk 6 ⟨1637, 1645, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_273 :
    m9t08_06a_evBoxOk 6 ⟨1645, 1653, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_274 :
    m9t08_06a_evBoxOk 6 ⟨1653, 1661, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_275 :
    m9t08_06a_evBoxOk 6 ⟨1661, 1669, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_276 :
    m9t08_06a_evBoxOk 6 ⟨1669, 1677, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_277 :
    m9t08_06a_evBoxOk 6 ⟨1677, 1685, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_278 :
    m9t08_06a_evBoxOk 6 ⟨1685, 1693, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_279 :
    m9t08_06a_evBoxOk 6 ⟨1693, 1701, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_280 :
    m9t08_06a_evBoxOk 6 ⟨1701, 1709, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_281 :
    m9t08_06a_evBoxOk 6 ⟨1709, 1717, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_282 :
    m9t08_06a_evBoxOk 6 ⟨1717, 1725, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_283 :
    m9t08_06a_evBoxOk 6 ⟨1725, 1733, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_284 :
    m9t08_06a_evBoxOk 6 ⟨1733, 1741, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_285 :
    m9t08_06a_evBoxOk 6 ⟨1741, 1749, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_286 :
    m9t08_06a_evBoxOk 6 ⟨1749, 1765, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_287 :
    m9t08_06a_evBoxOk 6 ⟨1765, 1781, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_288 :
    m9t08_06a_evBoxOk 6 ⟨1781, 1797, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_289 :
    m9t08_06a_evBoxOk 6 ⟨1797, 1813, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_290 :
    m9t08_06a_evBoxOk 6 ⟨1813, 1829, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_291 :
    m9t08_06a_evBoxOk 6 ⟨1829, 1845, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_292 :
    m9t08_06a_evBoxOk 6 ⟨1845, 1861, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_293 :
    m9t08_06a_evBoxOk 6 ⟨1861, 1877, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_294 :
    m9t08_06a_evBoxOk 6 ⟨1877, 1893, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_295 :
    m9t08_06a_evBoxOk 6 ⟨1893, 1909, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_296 :
    m9t08_06a_evBoxOk 6 ⟨1909, 1925, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_297 :
    m9t08_06a_evBoxOk 6 ⟨1925, 1941, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_298 :
    m9t08_06a_evBoxOk 6 ⟨1941, 1957, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_299 :
    m9t08_06a_evBoxOk 6 ⟨1957, 1973, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_300 :
    m9t08_06a_evBoxOk 6 ⟨1973, 1989, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_301 :
    m9t08_06a_evBoxOk 6 ⟨1989, 2005, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_302 :
    m9t08_06a_evBoxOk 6 ⟨2005, 2021, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_303 :
    m9t08_06a_evBoxOk 6 ⟨2021, 2037, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_304 :
    m9t08_06a_evBoxOk 6 ⟨2037, 2069, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_305 :
    m9t08_06a_evBoxOk 6 ⟨2069, 2101, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_306 :
    m9t08_06a_evBoxOk 6 ⟨2101, 2133, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_307 :
    m9t08_06a_evBoxOk 6 ⟨2133, 2165, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_308 :
    m9t08_06a_evBoxOk 6 ⟨2165, 2197, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_309 :
    m9t08_06a_evBoxOk 6 ⟨2197, 2229, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_310 :
    m9t08_06a_evBoxOk 6 ⟨2229, 2261, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_311 :
    m9t08_06a_evBoxOk 6 ⟨2261, 2293, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_312 :
    m9t08_06a_evBoxOk 6 ⟨2293, 2325, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_313 :
    m9t08_06a_evBoxOk 6 ⟨2325, 2357, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_314 :
    m9t08_06a_evBoxOk 6 ⟨2357, 2389, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_315 :
    m9t08_06a_evBoxOk 6 ⟨2389, 2421, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_316 :
    m9t08_06a_evBoxOk 6 ⟨2421, 2453, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_317 :
    m9t08_06a_evBoxOk 6 ⟨2453, 2485, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_318 :
    m9t08_06a_evBoxOk 6 ⟨2485, 2517, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_319 :
    m9t08_06a_evBoxOk 6 ⟨2517, 2581, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_320 :
    m9t08_06a_evBoxOk 6 ⟨2581, 2645, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_321 :
    m9t08_06a_evBoxOk 6 ⟨2645, 2709, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_322 :
    m9t08_06a_evBoxOk 6 ⟨2709, 2773, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_323 :
    m9t08_06a_evBoxOk 6 ⟨2773, 2837, 128, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_324 :
    m9t08_06a_evBoxOk 6 ⟨2837, 2901, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_325 :
    m9t08_06a_evBoxOk 6 ⟨2901, 2965, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_326 :
    m9t08_06a_evBoxOk 6 ⟨2965, 3029, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_327 :
    m9t08_06a_evBoxOk 6 ⟨3029, 3093, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_328 :
    m9t08_06a_evBoxOk 6 ⟨3093, 3157, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_329 :
    m9t08_06a_evBoxOk 6 ⟨3157, 3221, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_330 :
    m9t08_06a_evBoxOk 6 ⟨3221, 3285, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_331 :
    m9t08_06a_evBoxOk 6 ⟨3285, 3349, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_332 :
    m9t08_06a_evBoxOk 6 ⟨3349, 3477, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_333 :
    m9t08_06a_evBoxOk 6 ⟨3477, 3605, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_334 :
    m9t08_06a_evBoxOk 6 ⟨3605, 3733, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_335 :
    m9t08_06a_evBoxOk 6 ⟨3733, 3861, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_336 :
    m9t08_06a_evBoxOk 6 ⟨3861, 3989, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_337 :
    m9t08_06a_evBoxOk 6 ⟨3989, 4117, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_338 :
    m9t08_06a_evBoxOk 6 ⟨4117, 4245, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_339 :
    m9t08_06a_evBoxOk 6 ⟨4245, 4373, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_340 :
    m9t08_06a_evBoxOk 6 ⟨4373, 4501, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_341 :
    m9t08_06a_evBoxOk 6 ⟨4501, 4629, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_342 :
    m9t08_06a_evBoxOk 6 ⟨4629, 4757, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_343 :
    m9t08_06a_evBoxOk 6 ⟨4757, 4885, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_344 :
    m9t08_06a_evBoxOk 6 ⟨4885, 5013, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_345 :
    m9t08_06a_evBoxOk 6 ⟨5013, 5141, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_346 :
    m9t08_06a_evBoxOk 6 ⟨5141, 5269, 128, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_347 :
    m9t08_06a_evBoxOk 6 ⟨5269, 5397, 128, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_348 :
    m9t08_06a_evBoxOk 6 ⟨5397, 5525, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_349 :
    m9t08_06a_evBoxOk 6 ⟨5525, 5781, 128, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_350 :
    m9t08_06a_evBoxOk 6 ⟨5781, 6037, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_351 :
    m9t08_06a_evBoxOk 6 ⟨6037, 6293, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_352 :
    m9t08_06a_evBoxOk 6 ⟨6293, 6549, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_353 :
    m9t08_06a_evBoxOk 6 ⟨6549, 6805, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_354 :
    m9t08_06a_evBoxOk 6 ⟨6805, 7061, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_355 :
    m9t08_06a_evBoxOk 6 ⟨7061, 7317, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_356 :
    m9t08_06a_evBoxOk 6 ⟨14634, 14997, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_357 :
    m9t08_06a_evBoxOk 6 ⟨14997, 15360, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06a_m11 m9t08_06a_m12 m9t08_06a_m22
      m9t08_06a_m11Col m9t08_06a_m12Col m9t08_06a_m22Col
      m9t08_06a_hsI m9t08_06a_hσI m9t08_06a_heI
      6 60 1
      524 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06a_m11 m9t08_06a_m12 m9t08_06a_m22
      m9t08_06a_m11Col m9t08_06a_m12Col m9t08_06a_m22Col
      m9t08_06a_hsI m9t08_06a_hσI m9t08_06a_heI
      6 60 1
      7 1 (m9t08_06a_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_59 <|
  hr
private theorem m9t08_06a_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06a_m11 m9t08_06a_m12 m9t08_06a_m22
      m9t08_06a_m11Col m9t08_06a_m12Col m9t08_06a_m22Col
      m9t08_06a_hsI m9t08_06a_hσI m9t08_06a_heI
      6 60 1
      286 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06a_m11 m9t08_06a_m12 m9t08_06a_m22
      m9t08_06a_m11Col m9t08_06a_m12Col m9t08_06a_m22Col
      m9t08_06a_hsI m9t08_06a_hσI m9t08_06a_heI
      6 60 1
      524 64 (m9t08_06a_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_119 <|
  hr
private theorem m9t08_06a_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06a_m11 m9t08_06a_m12 m9t08_06a_m22
      m9t08_06a_m11Col m9t08_06a_m12Col m9t08_06a_m22Col
      m9t08_06a_hsI m9t08_06a_hσI m9t08_06a_heI
      6 60 1
      674 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06a_m11 m9t08_06a_m12 m9t08_06a_m22
      m9t08_06a_m11Col m9t08_06a_m12Col m9t08_06a_m22Col
      m9t08_06a_hsI m9t08_06a_hσI m9t08_06a_heI
      6 60 1
      286 32 (m9t08_06a_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_179 <|
  hr
private theorem m9t08_06a_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06a_m11 m9t08_06a_m12 m9t08_06a_m22
      m9t08_06a_m11Col m9t08_06a_m12Col m9t08_06a_m22Col
      m9t08_06a_hsI m9t08_06a_hσI m9t08_06a_heI
      6 60 1
      1473 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06a_m11 m9t08_06a_m12 m9t08_06a_m22
      m9t08_06a_m11Col m9t08_06a_m12Col m9t08_06a_m22Col
      m9t08_06a_hsI m9t08_06a_hσI m9t08_06a_heI
      6 60 1
      674 64 (m9t08_06a_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_239 <|
  hr
private theorem m9t08_06a_ev6_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06a_m11 m9t08_06a_m12 m9t08_06a_m22
      m9t08_06a_m11Col m9t08_06a_m12Col m9t08_06a_m22Col
      m9t08_06a_hsI m9t08_06a_hσI m9t08_06a_heI
      6 60 1
      1973 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06a_m11 m9t08_06a_m12 m9t08_06a_m22
      m9t08_06a_m11Col m9t08_06a_m12Col m9t08_06a_m22Col
      m9t08_06a_hsI m9t08_06a_hσI m9t08_06a_heI
      6 60 1
      1473 128 (m9t08_06a_ev6_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_299 <|
  hr
private theorem m9t08_06a_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06a_m11 m9t08_06a_m12 m9t08_06a_m22
      m9t08_06a_m11Col m9t08_06a_m12Col m9t08_06a_m22Col
      m9t08_06a_hsI m9t08_06a_hσI m9t08_06a_heI
      6 60 1
      1973 128 m9t08_06a_ev6_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev6_357 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t08_06a_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06a_m11 m9t08_06a_m12 m9t08_06a_m22
      m9t08_06a_m11Col m9t08_06a_m12Col m9t08_06a_m22Col
      m9t08_06a_hsI m9t08_06a_hσI m9t08_06a_heI
      6 60 1
      7 1 m9t08_06a_ev6_boxes = true :=
  m9t08_06a_ev6_ok_s0 <|
  m9t08_06a_ev6_ok_s1 <|
  m9t08_06a_ev6_ok_s2 <|
  m9t08_06a_ev6_ok_s3 <|
  m9t08_06a_ev6_ok_s4 <|
  m9t08_06a_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
