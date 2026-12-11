/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T04U02Core

/-!
# Mixed Even Chunk 4 for `[0.5165,0.517]x[1.392,1.39225]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `m9t04u_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t04u_02_ev8_0 :
    m9t04u_02_evBoxOk 8 ⟨576, 577, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_1 :
    m9t04u_02_evBoxOk 8 ⟨1154, 1155, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_2 :
    m9t04u_02_evBoxOk 8 ⟨1155, 1156, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_3 :
    m9t04u_02_evBoxOk 8 ⟨1156, 1157, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_4 :
    m9t04u_02_evBoxOk 8 ⟨1157, 1158, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_5 :
    m9t04u_02_evBoxOk 8 ⟨1158, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_6 :
    m9t04u_02_evBoxOk 8 ⟨1159, 1160, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_7 :
    m9t04u_02_evBoxOk 8 ⟨1160, 1161, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_8 :
    m9t04u_02_evBoxOk 8 ⟨1161, 1162, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_9 :
    m9t04u_02_evBoxOk 8 ⟨1162, 1163, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_10 :
    m9t04u_02_evBoxOk 8 ⟨1163, 1164, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_11 :
    m9t04u_02_evBoxOk 8 ⟨1164, 1165, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_12 :
    m9t04u_02_evBoxOk 8 ⟨1165, 1166, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_13 :
    m9t04u_02_evBoxOk 8 ⟨583, 584, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_14 :
    m9t04u_02_evBoxOk 8 ⟨584, 585, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_15 :
    m9t04u_02_evBoxOk 8 ⟨585, 586, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_16 :
    m9t04u_02_evBoxOk 8 ⟨586, 587, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_17 :
    m9t04u_02_evBoxOk 8 ⟨587, 588, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_18 :
    m9t04u_02_evBoxOk 8 ⟨588, 589, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_19 :
    m9t04u_02_evBoxOk 8 ⟨589, 590, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_20 :
    m9t04u_02_evBoxOk 8 ⟨295, 296, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_21 :
    m9t04u_02_evBoxOk 8 ⟨296, 297, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_22 :
    m9t04u_02_evBoxOk 8 ⟨297, 298, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_23 :
    m9t04u_02_evBoxOk 8 ⟨298, 299, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_24 :
    m9t04u_02_evBoxOk 8 ⟨299, 300, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_25 :
    m9t04u_02_evBoxOk 8 ⟨300, 301, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_26 :
    m9t04u_02_evBoxOk 8 ⟨301, 302, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_27 :
    m9t04u_02_evBoxOk 8 ⟨302, 303, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_28 :
    m9t04u_02_evBoxOk 8 ⟨303, 304, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_29 :
    m9t04u_02_evBoxOk 8 ⟨304, 305, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_30 :
    m9t04u_02_evBoxOk 8 ⟨305, 306, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_31 :
    m9t04u_02_evBoxOk 8 ⟨306, 307, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_32 :
    m9t04u_02_evBoxOk 8 ⟨307, 308, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_33 :
    m9t04u_02_evBoxOk 8 ⟨308, 309, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_34 :
    m9t04u_02_evBoxOk 8 ⟨309, 310, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_35 :
    m9t04u_02_evBoxOk 8 ⟨310, 311, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_36 :
    m9t04u_02_evBoxOk 8 ⟨311, 312, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_37 :
    m9t04u_02_evBoxOk 8 ⟨312, 313, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_38 :
    m9t04u_02_evBoxOk 8 ⟨313, 314, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_39 :
    m9t04u_02_evBoxOk 8 ⟨314, 315, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_40 :
    m9t04u_02_evBoxOk 8 ⟨315, 316, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_41 :
    m9t04u_02_evBoxOk 8 ⟨316, 317, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_42 :
    m9t04u_02_evBoxOk 8 ⟨317, 318, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_43 :
    m9t04u_02_evBoxOk 8 ⟨318, 319, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_44 :
    m9t04u_02_evBoxOk 8 ⟨319, 320, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_45 :
    m9t04u_02_evBoxOk 8 ⟨320, 321, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_46 :
    m9t04u_02_evBoxOk 8 ⟨321, 322, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_47 :
    m9t04u_02_evBoxOk 8 ⟨322, 323, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_48 :
    m9t04u_02_evBoxOk 8 ⟨323, 324, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_49 :
    m9t04u_02_evBoxOk 8 ⟨324, 325, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_50 :
    m9t04u_02_evBoxOk 8 ⟨325, 326, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_51 :
    m9t04u_02_evBoxOk 8 ⟨326, 327, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_52 :
    m9t04u_02_evBoxOk 8 ⟨327, 328, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_53 :
    m9t04u_02_evBoxOk 8 ⟨328, 329, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_54 :
    m9t04u_02_evBoxOk 8 ⟨329, 330, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_55 :
    m9t04u_02_evBoxOk 8 ⟨330, 331, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_56 :
    m9t04u_02_evBoxOk 8 ⟨331, 332, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_57 :
    m9t04u_02_evBoxOk 8 ⟨332, 333, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_58 :
    m9t04u_02_evBoxOk 8 ⟨333, 334, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_59 :
    m9t04u_02_evBoxOk 8 ⟨334, 335, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_60 :
    m9t04u_02_evBoxOk 8 ⟨335, 336, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_61 :
    m9t04u_02_evBoxOk 8 ⟨336, 337, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_62 :
    m9t04u_02_evBoxOk 8 ⟨337, 338, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_63 :
    m9t04u_02_evBoxOk 8 ⟨676, 677, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_64 :
    m9t04u_02_evBoxOk 8 ⟨677, 678, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_65 :
    m9t04u_02_evBoxOk 8 ⟨678, 679, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_66 :
    m9t04u_02_evBoxOk 8 ⟨679, 680, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_67 :
    m9t04u_02_evBoxOk 8 ⟨680, 681, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_68 :
    m9t04u_02_evBoxOk 8 ⟨681, 682, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_69 :
    m9t04u_02_evBoxOk 8 ⟨682, 683, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_70 :
    m9t04u_02_evBoxOk 8 ⟨683, 684, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_71 :
    m9t04u_02_evBoxOk 8 ⟨684, 685, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_72 :
    m9t04u_02_evBoxOk 8 ⟨685, 686, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_73 :
    m9t04u_02_evBoxOk 8 ⟨686, 687, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_74 :
    m9t04u_02_evBoxOk 8 ⟨687, 688, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_75 :
    m9t04u_02_evBoxOk 8 ⟨688, 689, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_76 :
    m9t04u_02_evBoxOk 8 ⟨689, 690, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_77 :
    m9t04u_02_evBoxOk 8 ⟨690, 691, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_78 :
    m9t04u_02_evBoxOk 8 ⟨691, 692, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_79 :
    m9t04u_02_evBoxOk 8 ⟨692, 693, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_80 :
    m9t04u_02_evBoxOk 8 ⟨693, 694, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_81 :
    m9t04u_02_evBoxOk 8 ⟨694, 695, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_82 :
    m9t04u_02_evBoxOk 8 ⟨695, 696, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_83 :
    m9t04u_02_evBoxOk 8 ⟨696, 697, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_84 :
    m9t04u_02_evBoxOk 8 ⟨697, 698, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_85 :
    m9t04u_02_evBoxOk 8 ⟨698, 699, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_86 :
    m9t04u_02_evBoxOk 8 ⟨699, 700, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_87 :
    m9t04u_02_evBoxOk 8 ⟨700, 701, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_88 :
    m9t04u_02_evBoxOk 8 ⟨701, 702, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_89 :
    m9t04u_02_evBoxOk 8 ⟨702, 703, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_90 :
    m9t04u_02_evBoxOk 8 ⟨703, 704, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_91 :
    m9t04u_02_evBoxOk 8 ⟨704, 705, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_92 :
    m9t04u_02_evBoxOk 8 ⟨705, 706, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_93 :
    m9t04u_02_evBoxOk 8 ⟨353, 354, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_94 :
    m9t04u_02_evBoxOk 8 ⟨354, 355, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_95 :
    m9t04u_02_evBoxOk 8 ⟨355, 356, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_96 :
    m9t04u_02_evBoxOk 8 ⟨356, 357, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_97 :
    m9t04u_02_evBoxOk 8 ⟨357, 358, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_98 :
    m9t04u_02_evBoxOk 8 ⟨358, 359, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_99 :
    m9t04u_02_evBoxOk 8 ⟨359, 360, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_100 :
    m9t04u_02_evBoxOk 8 ⟨360, 361, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_101 :
    m9t04u_02_evBoxOk 8 ⟨361, 362, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_102 :
    m9t04u_02_evBoxOk 8 ⟨362, 363, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_103 :
    m9t04u_02_evBoxOk 8 ⟨363, 364, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_104 :
    m9t04u_02_evBoxOk 8 ⟨364, 365, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_105 :
    m9t04u_02_evBoxOk 8 ⟨365, 366, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_106 :
    m9t04u_02_evBoxOk 8 ⟨366, 367, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_107 :
    m9t04u_02_evBoxOk 8 ⟨367, 368, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_108 :
    m9t04u_02_evBoxOk 8 ⟨368, 369, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_109 :
    m9t04u_02_evBoxOk 8 ⟨369, 371, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_110 :
    m9t04u_02_evBoxOk 8 ⟨371, 373, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_111 :
    m9t04u_02_evBoxOk 8 ⟨373, 375, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_112 :
    m9t04u_02_evBoxOk 8 ⟨375, 377, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_113 :
    m9t04u_02_evBoxOk 8 ⟨377, 379, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_114 :
    m9t04u_02_evBoxOk 8 ⟨379, 381, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_115 :
    m9t04u_02_evBoxOk 8 ⟨381, 383, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_116 :
    m9t04u_02_evBoxOk 8 ⟨383, 385, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_117 :
    m9t04u_02_evBoxOk 8 ⟨385, 387, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_118 :
    m9t04u_02_evBoxOk 8 ⟨387, 389, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_119 :
    m9t04u_02_evBoxOk 8 ⟨389, 391, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_120 :
    m9t04u_02_evBoxOk 8 ⟨391, 393, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_121 :
    m9t04u_02_evBoxOk 8 ⟨393, 395, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_122 :
    m9t04u_02_evBoxOk 8 ⟨395, 397, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_123 :
    m9t04u_02_evBoxOk 8 ⟨397, 399, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_124 :
    m9t04u_02_evBoxOk 8 ⟨399, 401, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_125 :
    m9t04u_02_evBoxOk 8 ⟨401, 403, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_126 :
    m9t04u_02_evBoxOk 8 ⟨403, 405, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_127 :
    m9t04u_02_evBoxOk 8 ⟨405, 407, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_128 :
    m9t04u_02_evBoxOk 8 ⟨407, 409, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_129 :
    m9t04u_02_evBoxOk 8 ⟨409, 413, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_130 :
    m9t04u_02_evBoxOk 8 ⟨413, 417, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_131 :
    m9t04u_02_evBoxOk 8 ⟨417, 421, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_132 :
    m9t04u_02_evBoxOk 8 ⟨421, 425, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_133 :
    m9t04u_02_evBoxOk 8 ⟨425, 429, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_134 :
    m9t04u_02_evBoxOk 8 ⟨429, 433, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_135 :
    m9t04u_02_evBoxOk 8 ⟨433, 437, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_136 :
    m9t04u_02_evBoxOk 8 ⟨437, 441, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_137 :
    m9t04u_02_evBoxOk 8 ⟨441, 445, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_138 :
    m9t04u_02_evBoxOk 8 ⟨445, 449, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_139 :
    m9t04u_02_evBoxOk 8 ⟨449, 453, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_140 :
    m9t04u_02_evBoxOk 8 ⟨453, 457, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_141 :
    m9t04u_02_evBoxOk 8 ⟨457, 461, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_142 :
    m9t04u_02_evBoxOk 8 ⟨461, 465, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_143 :
    m9t04u_02_evBoxOk 8 ⟨465, 469, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_144 :
    m9t04u_02_evBoxOk 8 ⟨469, 473, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_145 :
    m9t04u_02_evBoxOk 8 ⟨473, 477, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_146 :
    m9t04u_02_evBoxOk 8 ⟨477, 481, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_147 :
    m9t04u_02_evBoxOk 8 ⟨481, 485, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_148 :
    m9t04u_02_evBoxOk 8 ⟨485, 489, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_149 :
    m9t04u_02_evBoxOk 8 ⟨489, 493, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_150 :
    m9t04u_02_evBoxOk 8 ⟨493, 497, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_151 :
    m9t04u_02_evBoxOk 8 ⟨497, 501, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_152 :
    m9t04u_02_evBoxOk 8 ⟨501, 505, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_153 :
    m9t04u_02_evBoxOk 8 ⟨505, 509, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_154 :
    m9t04u_02_evBoxOk 8 ⟨509, 513, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_155 :
    m9t04u_02_evBoxOk 8 ⟨513, 517, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_156 :
    m9t04u_02_evBoxOk 8 ⟨517, 521, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_157 :
    m9t04u_02_evBoxOk 8 ⟨521, 525, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_158 :
    m9t04u_02_evBoxOk 8 ⟨525, 529, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_159 :
    m9t04u_02_evBoxOk 8 ⟨529, 533, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_160 :
    m9t04u_02_evBoxOk 8 ⟨533, 537, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_161 :
    m9t04u_02_evBoxOk 8 ⟨537, 541, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_162 :
    m9t04u_02_evBoxOk 8 ⟨541, 549, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_163 :
    m9t04u_02_evBoxOk 8 ⟨549, 557, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_164 :
    m9t04u_02_evBoxOk 8 ⟨557, 565, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_165 :
    m9t04u_02_evBoxOk 8 ⟨565, 573, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_166 :
    m9t04u_02_evBoxOk 8 ⟨573, 581, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_167 :
    m9t04u_02_evBoxOk 8 ⟨581, 589, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_168 :
    m9t04u_02_evBoxOk 8 ⟨589, 597, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_169 :
    m9t04u_02_evBoxOk 8 ⟨597, 605, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_170 :
    m9t04u_02_evBoxOk 8 ⟨605, 613, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_171 :
    m9t04u_02_evBoxOk 8 ⟨613, 621, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_172 :
    m9t04u_02_evBoxOk 8 ⟨621, 629, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_173 :
    m9t04u_02_evBoxOk 8 ⟨629, 637, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_174 :
    m9t04u_02_evBoxOk 8 ⟨637, 645, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_175 :
    m9t04u_02_evBoxOk 8 ⟨645, 653, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_176 :
    m9t04u_02_evBoxOk 8 ⟨653, 661, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_177 :
    m9t04u_02_evBoxOk 8 ⟨661, 669, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_178 :
    m9t04u_02_evBoxOk 8 ⟨669, 677, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_179 :
    m9t04u_02_evBoxOk 8 ⟨677, 685, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_180 :
    m9t04u_02_evBoxOk 8 ⟨685, 693, 32, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_181 :
    m9t04u_02_evBoxOk 8 ⟨693, 701, 32, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_182 :
    m9t04u_02_evBoxOk 8 ⟨701, 709, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_183 :
    m9t04u_02_evBoxOk 8 ⟨709, 717, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_184 :
    m9t04u_02_evBoxOk 8 ⟨717, 725, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_185 :
    m9t04u_02_evBoxOk 8 ⟨725, 741, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_186 :
    m9t04u_02_evBoxOk 8 ⟨741, 757, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_187 :
    m9t04u_02_evBoxOk 8 ⟨757, 773, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_188 :
    m9t04u_02_evBoxOk 8 ⟨773, 789, 32, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_189 :
    m9t04u_02_evBoxOk 8 ⟨789, 805, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_190 :
    m9t04u_02_evBoxOk 8 ⟨805, 821, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_191 :
    m9t04u_02_evBoxOk 8 ⟨821, 837, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_192 :
    m9t04u_02_evBoxOk 8 ⟨837, 853, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_193 :
    m9t04u_02_evBoxOk 8 ⟨853, 869, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_194 :
    m9t04u_02_evBoxOk 8 ⟨869, 885, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_195 :
    m9t04u_02_evBoxOk 8 ⟨885, 901, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_196 :
    m9t04u_02_evBoxOk 8 ⟨901, 917, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_197 :
    m9t04u_02_evBoxOk 8 ⟨917, 933, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_198 :
    m9t04u_02_evBoxOk 8 ⟨933, 949, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_199 :
    m9t04u_02_evBoxOk 8 ⟨949, 965, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_200 :
    m9t04u_02_evBoxOk 8 ⟨965, 981, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_201 :
    m9t04u_02_evBoxOk 8 ⟨981, 997, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_202 :
    m9t04u_02_evBoxOk 8 ⟨997, 1013, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_203 :
    m9t04u_02_evBoxOk 8 ⟨1013, 1045, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_204 :
    m9t04u_02_evBoxOk 8 ⟨1045, 1077, 32, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_205 :
    m9t04u_02_evBoxOk 8 ⟨1077, 1109, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_206 :
    m9t04u_02_evBoxOk 8 ⟨1109, 1141, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_207 :
    m9t04u_02_evBoxOk 8 ⟨1141, 1173, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_208 :
    m9t04u_02_evBoxOk 8 ⟨1173, 1205, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_209 :
    m9t04u_02_evBoxOk 8 ⟨1205, 1237, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_210 :
    m9t04u_02_evBoxOk 8 ⟨1237, 1269, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_211 :
    m9t04u_02_evBoxOk 8 ⟨1269, 1301, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_212 :
    m9t04u_02_evBoxOk 8 ⟨1301, 1333, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_213 :
    m9t04u_02_evBoxOk 8 ⟨1333, 1365, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_214 :
    m9t04u_02_evBoxOk 8 ⟨1365, 1397, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_215 :
    m9t04u_02_evBoxOk 8 ⟨1397, 1429, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_216 :
    m9t04u_02_evBoxOk 8 ⟨1429, 1461, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_217 :
    m9t04u_02_evBoxOk 8 ⟨1461, 1493, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_218 :
    m9t04u_02_evBoxOk 8 ⟨1493, 1536, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev8_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04u_02_m11 m9t04u_02_m12 m9t04u_02_m22
      m9t04u_02_m11Col m9t04u_02_m12Col m9t04u_02_m22Col
      m9t04u_02_hsI m9t04u_02_hσI m9t04u_02_heI
      8 48 1
      335 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04u_02_m11 m9t04u_02_m12 m9t04u_02_m22
      m9t04u_02_m11Col m9t04u_02_m12Col m9t04u_02_m22Col
      m9t04u_02_hsI m9t04u_02_hσI m9t04u_02_heI
      8 48 1
      9 1 (m9t04u_02_ev8_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_59 <|
  hr
private theorem m9t04u_02_ev8_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04u_02_m11 m9t04u_02_m12 m9t04u_02_m22
      m9t04u_02_m11Col m9t04u_02_m12Col m9t04u_02_m22Col
      m9t04u_02_hsI m9t04u_02_hσI m9t04u_02_heI
      8 48 1
      391 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04u_02_m11 m9t04u_02_m12 m9t04u_02_m22
      m9t04u_02_m11Col m9t04u_02_m12Col m9t04u_02_m22Col
      m9t04u_02_hsI m9t04u_02_hσI m9t04u_02_heI
      8 48 1
      335 32 (m9t04u_02_ev8_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_119 <|
  hr
private theorem m9t04u_02_ev8_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04u_02_m11 m9t04u_02_m12 m9t04u_02_m22
      m9t04u_02_m11Col m9t04u_02_m12Col m9t04u_02_m22Col
      m9t04u_02_hsI m9t04u_02_hσI m9t04u_02_heI
      8 48 1
      685 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04u_02_m11 m9t04u_02_m12 m9t04u_02_m22
      m9t04u_02_m11Col m9t04u_02_m12Col m9t04u_02_m22Col
      m9t04u_02_hsI m9t04u_02_hσI m9t04u_02_heI
      8 48 1
      391 32 (m9t04u_02_ev8_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_179 <|
  hr
private theorem m9t04u_02_ev8_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04u_02_m11 m9t04u_02_m12 m9t04u_02_m22
      m9t04u_02_m11Col m9t04u_02_m12Col m9t04u_02_m22Col
      m9t04u_02_hsI m9t04u_02_hσI m9t04u_02_heI
      8 48 1
      685 32 m9t04u_02_ev8_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_ev8_218 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t04u_02_ev8_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04u_02_m11 m9t04u_02_m12 m9t04u_02_m22
      m9t04u_02_m11Col m9t04u_02_m12Col m9t04u_02_m22Col
      m9t04u_02_hsI m9t04u_02_hσI m9t04u_02_heI
      8 48 1
      9 1 m9t04u_02_ev8_boxes = true :=
  m9t04u_02_ev8_ok_s0 <|
  m9t04u_02_ev8_ok_s1 <|
  m9t04u_02_ev8_ok_s2 <|
  m9t04u_02_ev8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
