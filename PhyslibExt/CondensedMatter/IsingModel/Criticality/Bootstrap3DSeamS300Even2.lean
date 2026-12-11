/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Core

/-!
# Mixed Even Chunk 2 for `[0.515,0.5155]x[1.364688,1.36625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `sms3_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms3_00_ev4_0 :
    sms3_00_evBoxOk 4 ⟨640, 641, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_1 :
    sms3_00_evBoxOk 4 ⟨641, 643, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_2 :
    sms3_00_evBoxOk 4 ⟨643, 647, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_3 :
    sms3_00_evBoxOk 4 ⟨647, 651, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_4 :
    sms3_00_evBoxOk 4 ⟨651, 655, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_5 :
    sms3_00_evBoxOk 4 ⟨655, 659, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_6 :
    sms3_00_evBoxOk 4 ⟨659, 663, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_7 :
    sms3_00_evBoxOk 4 ⟨663, 667, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_8 :
    sms3_00_evBoxOk 4 ⟨667, 671, 128, 22, 8, 2⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_9 :
    sms3_00_evBoxOk 4 ⟨671, 673, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_10 :
    sms3_00_evBoxOk 4 ⟨673, 675, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_11 :
    sms3_00_evBoxOk 4 ⟨675, 677, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_12 :
    sms3_00_evBoxOk 4 ⟨677, 679, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_13 :
    sms3_00_evBoxOk 4 ⟨679, 681, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_14 :
    sms3_00_evBoxOk 4 ⟨681, 683, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_15 :
    sms3_00_evBoxOk 4 ⟨683, 685, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_16 :
    sms3_00_evBoxOk 4 ⟨685, 687, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_17 :
    sms3_00_evBoxOk 4 ⟨687, 689, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_18 :
    sms3_00_evBoxOk 4 ⟨689, 691, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_19 :
    sms3_00_evBoxOk 4 ⟨691, 692, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_20 :
    sms3_00_evBoxOk 4 ⟨692, 693, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_21 :
    sms3_00_evBoxOk 4 ⟨693, 694, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_22 :
    sms3_00_evBoxOk 4 ⟨694, 695, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_23 :
    sms3_00_evBoxOk 4 ⟨695, 696, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_24 :
    sms3_00_evBoxOk 4 ⟨348, 349, 64, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_25 :
    sms3_00_evBoxOk 4 ⟨349, 350, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_26 :
    sms3_00_evBoxOk 4 ⟨350, 351, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_27 :
    sms3_00_evBoxOk 4 ⟨351, 352, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_28 :
    sms3_00_evBoxOk 4 ⟨352, 353, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_29 :
    sms3_00_evBoxOk 4 ⟨353, 354, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_30 :
    sms3_00_evBoxOk 4 ⟨354, 355, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_31 :
    sms3_00_evBoxOk 4 ⟨355, 356, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_32 :
    sms3_00_evBoxOk 4 ⟨356, 357, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_33 :
    sms3_00_evBoxOk 4 ⟨357, 358, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_34 :
    sms3_00_evBoxOk 4 ⟨358, 359, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_35 :
    sms3_00_evBoxOk 4 ⟨359, 360, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_36 :
    sms3_00_evBoxOk 4 ⟨360, 361, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_37 :
    sms3_00_evBoxOk 4 ⟨361, 362, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_38 :
    sms3_00_evBoxOk 4 ⟨181, 182, 32, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_39 :
    sms3_00_evBoxOk 4 ⟨182, 183, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_40 :
    sms3_00_evBoxOk 4 ⟨183, 184, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_41 :
    sms3_00_evBoxOk 4 ⟨184, 185, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_42 :
    sms3_00_evBoxOk 4 ⟨185, 186, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_43 :
    sms3_00_evBoxOk 4 ⟨186, 187, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_44 :
    sms3_00_evBoxOk 4 ⟨187, 188, 32, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_45 :
    sms3_00_evBoxOk 4 ⟨188, 189, 32, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_46 :
    sms3_00_evBoxOk 4 ⟨189, 190, 32, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_47 :
    sms3_00_evBoxOk 4 ⟨190, 191, 32, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_48 :
    sms3_00_evBoxOk 4 ⟨191, 192, 32, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_49 :
    sms3_00_evBoxOk 4 ⟨192, 193, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_50 :
    sms3_00_evBoxOk 4 ⟨193, 194, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_51 :
    sms3_00_evBoxOk 4 ⟨194, 195, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_52 :
    sms3_00_evBoxOk 4 ⟨195, 196, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_53 :
    sms3_00_evBoxOk 4 ⟨196, 197, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_54 :
    sms3_00_evBoxOk 4 ⟨197, 198, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_55 :
    sms3_00_evBoxOk 4 ⟨198, 199, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_56 :
    sms3_00_evBoxOk 4 ⟨199, 200, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_57 :
    sms3_00_evBoxOk 4 ⟨200, 201, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_58 :
    sms3_00_evBoxOk 4 ⟨201, 202, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_59 :
    sms3_00_evBoxOk 4 ⟨202, 203, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_60 :
    sms3_00_evBoxOk 4 ⟨203, 204, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_61 :
    sms3_00_evBoxOk 4 ⟨204, 205, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_62 :
    sms3_00_evBoxOk 4 ⟨205, 206, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_63 :
    sms3_00_evBoxOk 4 ⟨206, 207, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_64 :
    sms3_00_evBoxOk 4 ⟨207, 208, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_65 :
    sms3_00_evBoxOk 4 ⟨208, 209, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_66 :
    sms3_00_evBoxOk 4 ⟨209, 210, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_67 :
    sms3_00_evBoxOk 4 ⟨210, 211, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_68 :
    sms3_00_evBoxOk 4 ⟨211, 212, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_69 :
    sms3_00_evBoxOk 4 ⟨212, 213, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_70 :
    sms3_00_evBoxOk 4 ⟨213, 214, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_71 :
    sms3_00_evBoxOk 4 ⟨214, 215, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_72 :
    sms3_00_evBoxOk 4 ⟨215, 216, 32, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_73 :
    sms3_00_evBoxOk 4 ⟨432, 433, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_74 :
    sms3_00_evBoxOk 4 ⟨433, 434, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_75 :
    sms3_00_evBoxOk 4 ⟨434, 435, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_76 :
    sms3_00_evBoxOk 4 ⟨435, 436, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_77 :
    sms3_00_evBoxOk 4 ⟨436, 437, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_78 :
    sms3_00_evBoxOk 4 ⟨437, 438, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_79 :
    sms3_00_evBoxOk 4 ⟨438, 439, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_80 :
    sms3_00_evBoxOk 4 ⟨439, 440, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_81 :
    sms3_00_evBoxOk 4 ⟨440, 441, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_82 :
    sms3_00_evBoxOk 4 ⟨441, 442, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_83 :
    sms3_00_evBoxOk 4 ⟨442, 443, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_84 :
    sms3_00_evBoxOk 4 ⟨443, 444, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_85 :
    sms3_00_evBoxOk 4 ⟨444, 445, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_86 :
    sms3_00_evBoxOk 4 ⟨445, 446, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_87 :
    sms3_00_evBoxOk 4 ⟨446, 447, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_88 :
    sms3_00_evBoxOk 4 ⟨447, 448, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_89 :
    sms3_00_evBoxOk 4 ⟨448, 449, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_90 :
    sms3_00_evBoxOk 4 ⟨449, 450, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_91 :
    sms3_00_evBoxOk 4 ⟨450, 451, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_92 :
    sms3_00_evBoxOk 4 ⟨451, 452, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_93 :
    sms3_00_evBoxOk 4 ⟨452, 453, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_94 :
    sms3_00_evBoxOk 4 ⟨453, 454, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_95 :
    sms3_00_evBoxOk 4 ⟨454, 455, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_96 :
    sms3_00_evBoxOk 4 ⟨455, 456, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_97 :
    sms3_00_evBoxOk 4 ⟨456, 457, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_98 :
    sms3_00_evBoxOk 4 ⟨457, 458, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_99 :
    sms3_00_evBoxOk 4 ⟨458, 459, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_100 :
    sms3_00_evBoxOk 4 ⟨459, 460, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_101 :
    sms3_00_evBoxOk 4 ⟨460, 461, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_102 :
    sms3_00_evBoxOk 4 ⟨461, 462, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_103 :
    sms3_00_evBoxOk 4 ⟨462, 463, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_104 :
    sms3_00_evBoxOk 4 ⟨463, 464, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_105 :
    sms3_00_evBoxOk 4 ⟨464, 465, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_106 :
    sms3_00_evBoxOk 4 ⟨465, 466, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_107 :
    sms3_00_evBoxOk 4 ⟨466, 467, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_108 :
    sms3_00_evBoxOk 4 ⟨467, 468, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_109 :
    sms3_00_evBoxOk 4 ⟨468, 469, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_110 :
    sms3_00_evBoxOk 4 ⟨469, 470, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_111 :
    sms3_00_evBoxOk 4 ⟨470, 471, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_112 :
    sms3_00_evBoxOk 4 ⟨471, 472, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_113 :
    sms3_00_evBoxOk 4 ⟨472, 473, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_114 :
    sms3_00_evBoxOk 4 ⟨473, 474, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_115 :
    sms3_00_evBoxOk 4 ⟨474, 475, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_116 :
    sms3_00_evBoxOk 4 ⟨475, 476, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_117 :
    sms3_00_evBoxOk 4 ⟨476, 477, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_118 :
    sms3_00_evBoxOk 4 ⟨477, 478, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_119 :
    sms3_00_evBoxOk 4 ⟨478, 479, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_120 :
    sms3_00_evBoxOk 4 ⟨479, 480, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_121 :
    sms3_00_evBoxOk 4 ⟨480, 481, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_122 :
    sms3_00_evBoxOk 4 ⟨481, 482, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_123 :
    sms3_00_evBoxOk 4 ⟨482, 483, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_124 :
    sms3_00_evBoxOk 4 ⟨483, 484, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_125 :
    sms3_00_evBoxOk 4 ⟨484, 485, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_126 :
    sms3_00_evBoxOk 4 ⟨485, 486, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_127 :
    sms3_00_evBoxOk 4 ⟨486, 487, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_128 :
    sms3_00_evBoxOk 4 ⟨487, 488, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_129 :
    sms3_00_evBoxOk 4 ⟨488, 489, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_130 :
    sms3_00_evBoxOk 4 ⟨489, 490, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_131 :
    sms3_00_evBoxOk 4 ⟨490, 491, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_132 :
    sms3_00_evBoxOk 4 ⟨491, 492, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_133 :
    sms3_00_evBoxOk 4 ⟨492, 493, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_134 :
    sms3_00_evBoxOk 4 ⟨493, 494, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_135 :
    sms3_00_evBoxOk 4 ⟨494, 495, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_136 :
    sms3_00_evBoxOk 4 ⟨495, 496, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_137 :
    sms3_00_evBoxOk 4 ⟨496, 497, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_138 :
    sms3_00_evBoxOk 4 ⟨497, 498, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_139 :
    sms3_00_evBoxOk 4 ⟨498, 499, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_140 :
    sms3_00_evBoxOk 4 ⟨499, 500, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_141 :
    sms3_00_evBoxOk 4 ⟨500, 501, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_142 :
    sms3_00_evBoxOk 4 ⟨501, 502, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_143 :
    sms3_00_evBoxOk 4 ⟨502, 503, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_144 :
    sms3_00_evBoxOk 4 ⟨503, 504, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_145 :
    sms3_00_evBoxOk 4 ⟨504, 505, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_146 :
    sms3_00_evBoxOk 4 ⟨505, 506, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_147 :
    sms3_00_evBoxOk 4 ⟨506, 507, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_148 :
    sms3_00_evBoxOk 4 ⟨507, 508, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_149 :
    sms3_00_evBoxOk 4 ⟨508, 509, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_150 :
    sms3_00_evBoxOk 4 ⟨509, 510, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_151 :
    sms3_00_evBoxOk 4 ⟨510, 511, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_152 :
    sms3_00_evBoxOk 4 ⟨511, 512, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_153 :
    sms3_00_evBoxOk 4 ⟨512, 513, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_154 :
    sms3_00_evBoxOk 4 ⟨513, 514, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_155 :
    sms3_00_evBoxOk 4 ⟨514, 515, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_156 :
    sms3_00_evBoxOk 4 ⟨515, 516, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_157 :
    sms3_00_evBoxOk 4 ⟨516, 517, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_158 :
    sms3_00_evBoxOk 4 ⟨517, 518, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_159 :
    sms3_00_evBoxOk 4 ⟨518, 519, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_160 :
    sms3_00_evBoxOk 4 ⟨519, 520, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_161 :
    sms3_00_evBoxOk 4 ⟨520, 521, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_162 :
    sms3_00_evBoxOk 4 ⟨521, 522, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_163 :
    sms3_00_evBoxOk 4 ⟨522, 523, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_164 :
    sms3_00_evBoxOk 4 ⟨523, 524, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_165 :
    sms3_00_evBoxOk 4 ⟨524, 525, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_166 :
    sms3_00_evBoxOk 4 ⟨525, 526, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_167 :
    sms3_00_evBoxOk 4 ⟨526, 527, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_168 :
    sms3_00_evBoxOk 4 ⟨527, 528, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_169 :
    sms3_00_evBoxOk 4 ⟨528, 529, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_170 :
    sms3_00_evBoxOk 4 ⟨529, 530, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_171 :
    sms3_00_evBoxOk 4 ⟨530, 531, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_172 :
    sms3_00_evBoxOk 4 ⟨531, 532, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_173 :
    sms3_00_evBoxOk 4 ⟨532, 533, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_174 :
    sms3_00_evBoxOk 4 ⟨533, 534, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_175 :
    sms3_00_evBoxOk 4 ⟨534, 535, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_176 :
    sms3_00_evBoxOk 4 ⟨535, 536, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_177 :
    sms3_00_evBoxOk 4 ⟨536, 537, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_178 :
    sms3_00_evBoxOk 4 ⟨537, 538, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_179 :
    sms3_00_evBoxOk 4 ⟨538, 539, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_180 :
    sms3_00_evBoxOk 4 ⟨539, 540, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_181 :
    sms3_00_evBoxOk 4 ⟨540, 541, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_182 :
    sms3_00_evBoxOk 4 ⟨541, 542, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_183 :
    sms3_00_evBoxOk 4 ⟨542, 543, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_184 :
    sms3_00_evBoxOk 4 ⟨543, 544, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_185 :
    sms3_00_evBoxOk 4 ⟨544, 545, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_186 :
    sms3_00_evBoxOk 4 ⟨545, 546, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_187 :
    sms3_00_evBoxOk 4 ⟨546, 547, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_188 :
    sms3_00_evBoxOk 4 ⟨547, 548, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_189 :
    sms3_00_evBoxOk 4 ⟨548, 549, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_190 :
    sms3_00_evBoxOk 4 ⟨549, 550, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_191 :
    sms3_00_evBoxOk 4 ⟨550, 551, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_192 :
    sms3_00_evBoxOk 4 ⟨551, 552, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_193 :
    sms3_00_evBoxOk 4 ⟨552, 553, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_194 :
    sms3_00_evBoxOk 4 ⟨553, 554, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_195 :
    sms3_00_evBoxOk 4 ⟨554, 555, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_196 :
    sms3_00_evBoxOk 4 ⟨555, 556, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_197 :
    sms3_00_evBoxOk 4 ⟨556, 557, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_198 :
    sms3_00_evBoxOk 4 ⟨557, 558, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_199 :
    sms3_00_evBoxOk 4 ⟨558, 559, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_200 :
    sms3_00_evBoxOk 4 ⟨559, 560, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_201 :
    sms3_00_evBoxOk 4 ⟨560, 561, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_202 :
    sms3_00_evBoxOk 4 ⟨561, 562, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_203 :
    sms3_00_evBoxOk 4 ⟨562, 563, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_204 :
    sms3_00_evBoxOk 4 ⟨563, 564, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_205 :
    sms3_00_evBoxOk 4 ⟨564, 565, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_206 :
    sms3_00_evBoxOk 4 ⟨565, 566, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_207 :
    sms3_00_evBoxOk 4 ⟨566, 567, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_208 :
    sms3_00_evBoxOk 4 ⟨567, 568, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_209 :
    sms3_00_evBoxOk 4 ⟨568, 569, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_210 :
    sms3_00_evBoxOk 4 ⟨569, 570, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_211 :
    sms3_00_evBoxOk 4 ⟨570, 571, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_212 :
    sms3_00_evBoxOk 4 ⟨571, 572, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_213 :
    sms3_00_evBoxOk 4 ⟨572, 573, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_214 :
    sms3_00_evBoxOk 4 ⟨573, 574, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_215 :
    sms3_00_evBoxOk 4 ⟨574, 575, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_216 :
    sms3_00_evBoxOk 4 ⟨575, 576, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_217 :
    sms3_00_evBoxOk 4 ⟨576, 577, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_218 :
    sms3_00_evBoxOk 4 ⟨577, 578, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_219 :
    sms3_00_evBoxOk 4 ⟨578, 579, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_220 :
    sms3_00_evBoxOk 4 ⟨579, 580, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_221 :
    sms3_00_evBoxOk 4 ⟨580, 581, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_222 :
    sms3_00_evBoxOk 4 ⟨581, 582, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_223 :
    sms3_00_evBoxOk 4 ⟨582, 583, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_224 :
    sms3_00_evBoxOk 4 ⟨583, 584, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_225 :
    sms3_00_evBoxOk 4 ⟨584, 585, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_226 :
    sms3_00_evBoxOk 4 ⟨585, 586, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_227 :
    sms3_00_evBoxOk 4 ⟨586, 587, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_228 :
    sms3_00_evBoxOk 4 ⟨587, 588, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_229 :
    sms3_00_evBoxOk 4 ⟨588, 589, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_230 :
    sms3_00_evBoxOk 4 ⟨589, 590, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_231 :
    sms3_00_evBoxOk 4 ⟨590, 591, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_232 :
    sms3_00_evBoxOk 4 ⟨591, 592, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_233 :
    sms3_00_evBoxOk 4 ⟨592, 593, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_234 :
    sms3_00_evBoxOk 4 ⟨593, 594, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_235 :
    sms3_00_evBoxOk 4 ⟨594, 595, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_236 :
    sms3_00_evBoxOk 4 ⟨595, 596, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_237 :
    sms3_00_evBoxOk 4 ⟨596, 597, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_238 :
    sms3_00_evBoxOk 4 ⟨597, 598, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_239 :
    sms3_00_evBoxOk 4 ⟨598, 599, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_240 :
    sms3_00_evBoxOk 4 ⟨599, 600, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_241 :
    sms3_00_evBoxOk 4 ⟨600, 601, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_242 :
    sms3_00_evBoxOk 4 ⟨601, 602, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_243 :
    sms3_00_evBoxOk 4 ⟨602, 603, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_244 :
    sms3_00_evBoxOk 4 ⟨603, 604, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_245 :
    sms3_00_evBoxOk 4 ⟨604, 605, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_246 :
    sms3_00_evBoxOk 4 ⟨605, 606, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_247 :
    sms3_00_evBoxOk 4 ⟨606, 607, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_248 :
    sms3_00_evBoxOk 4 ⟨607, 608, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_249 :
    sms3_00_evBoxOk 4 ⟨608, 609, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_250 :
    sms3_00_evBoxOk 4 ⟨609, 610, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_251 :
    sms3_00_evBoxOk 4 ⟨610, 611, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_252 :
    sms3_00_evBoxOk 4 ⟨611, 612, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_253 :
    sms3_00_evBoxOk 4 ⟨612, 613, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_254 :
    sms3_00_evBoxOk 4 ⟨613, 614, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_255 :
    sms3_00_evBoxOk 4 ⟨614, 615, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_256 :
    sms3_00_evBoxOk 4 ⟨615, 616, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_257 :
    sms3_00_evBoxOk 4 ⟨616, 617, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_258 :
    sms3_00_evBoxOk 4 ⟨617, 618, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_259 :
    sms3_00_evBoxOk 4 ⟨618, 619, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_260 :
    sms3_00_evBoxOk 4 ⟨619, 620, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_261 :
    sms3_00_evBoxOk 4 ⟨620, 621, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_262 :
    sms3_00_evBoxOk 4 ⟨621, 622, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_263 :
    sms3_00_evBoxOk 4 ⟨622, 623, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_264 :
    sms3_00_evBoxOk 4 ⟨623, 624, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_265 :
    sms3_00_evBoxOk 4 ⟨624, 625, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_266 :
    sms3_00_evBoxOk 4 ⟨625, 626, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_267 :
    sms3_00_evBoxOk 4 ⟨626, 627, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_268 :
    sms3_00_evBoxOk 4 ⟨627, 628, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_269 :
    sms3_00_evBoxOk 4 ⟨628, 629, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_270 :
    sms3_00_evBoxOk 4 ⟨629, 630, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_271 :
    sms3_00_evBoxOk 4 ⟨630, 631, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_272 :
    sms3_00_evBoxOk 4 ⟨631, 632, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_273 :
    sms3_00_evBoxOk 4 ⟨632, 633, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_274 :
    sms3_00_evBoxOk 4 ⟨633, 634, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_275 :
    sms3_00_evBoxOk 4 ⟨634, 635, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_276 :
    sms3_00_evBoxOk 4 ⟨635, 636, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_277 :
    sms3_00_evBoxOk 4 ⟨636, 637, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_278 :
    sms3_00_evBoxOk 4 ⟨637, 638, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_279 :
    sms3_00_evBoxOk 4 ⟨638, 639, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_280 :
    sms3_00_evBoxOk 4 ⟨639, 640, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_281 :
    sms3_00_evBoxOk 4 ⟨640, 641, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_282 :
    sms3_00_evBoxOk 4 ⟨641, 642, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_283 :
    sms3_00_evBoxOk 4 ⟨642, 643, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_284 :
    sms3_00_evBoxOk 4 ⟨643, 644, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_285 :
    sms3_00_evBoxOk 4 ⟨644, 645, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_286 :
    sms3_00_evBoxOk 4 ⟨645, 646, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_287 :
    sms3_00_evBoxOk 4 ⟨646, 647, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_288 :
    sms3_00_evBoxOk 4 ⟨647, 648, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_289 :
    sms3_00_evBoxOk 4 ⟨648, 649, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_290 :
    sms3_00_evBoxOk 4 ⟨649, 650, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_291 :
    sms3_00_evBoxOk 4 ⟨650, 651, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_292 :
    sms3_00_evBoxOk 4 ⟨651, 652, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_293 :
    sms3_00_evBoxOk 4 ⟨652, 653, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_294 :
    sms3_00_evBoxOk 4 ⟨653, 654, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_295 :
    sms3_00_evBoxOk 4 ⟨654, 655, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_296 :
    sms3_00_evBoxOk 4 ⟨655, 656, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_297 :
    sms3_00_evBoxOk 4 ⟨656, 657, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_298 :
    sms3_00_evBoxOk 4 ⟨657, 658, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_299 :
    sms3_00_evBoxOk 4 ⟨658, 659, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_300 :
    sms3_00_evBoxOk 4 ⟨659, 660, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_301 :
    sms3_00_evBoxOk 4 ⟨660, 661, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_302 :
    sms3_00_evBoxOk 4 ⟨661, 662, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_303 :
    sms3_00_evBoxOk 4 ⟨662, 663, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_304 :
    sms3_00_evBoxOk 4 ⟨663, 664, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_305 :
    sms3_00_evBoxOk 4 ⟨664, 665, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_306 :
    sms3_00_evBoxOk 4 ⟨665, 666, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_307 :
    sms3_00_evBoxOk 4 ⟨666, 667, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_308 :
    sms3_00_evBoxOk 4 ⟨667, 668, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_309 :
    sms3_00_evBoxOk 4 ⟨668, 669, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_310 :
    sms3_00_evBoxOk 4 ⟨669, 670, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_311 :
    sms3_00_evBoxOk 4 ⟨670, 671, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_312 :
    sms3_00_evBoxOk 4 ⟨671, 672, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_313 :
    sms3_00_evBoxOk 4 ⟨672, 673, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_314 :
    sms3_00_evBoxOk 4 ⟨673, 674, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_315 :
    sms3_00_evBoxOk 4 ⟨337, 338, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_316 :
    sms3_00_evBoxOk 4 ⟨338, 339, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_317 :
    sms3_00_evBoxOk 4 ⟨339, 340, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_318 :
    sms3_00_evBoxOk 4 ⟨340, 341, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_319 :
    sms3_00_evBoxOk 4 ⟨341, 342, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_320 :
    sms3_00_evBoxOk 4 ⟨342, 343, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_321 :
    sms3_00_evBoxOk 4 ⟨343, 344, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_322 :
    sms3_00_evBoxOk 4 ⟨344, 345, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_323 :
    sms3_00_evBoxOk 4 ⟨345, 346, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_324 :
    sms3_00_evBoxOk 4 ⟨346, 347, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_325 :
    sms3_00_evBoxOk 4 ⟨347, 348, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_326 :
    sms3_00_evBoxOk 4 ⟨348, 349, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_327 :
    sms3_00_evBoxOk 4 ⟨349, 350, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_328 :
    sms3_00_evBoxOk 4 ⟨350, 351, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_329 :
    sms3_00_evBoxOk 4 ⟨351, 352, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_330 :
    sms3_00_evBoxOk 4 ⟨352, 353, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_331 :
    sms3_00_evBoxOk 4 ⟨353, 354, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_332 :
    sms3_00_evBoxOk 4 ⟨354, 355, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_333 :
    sms3_00_evBoxOk 4 ⟨355, 356, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_334 :
    sms3_00_evBoxOk 4 ⟨356, 357, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_335 :
    sms3_00_evBoxOk 4 ⟨357, 358, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_336 :
    sms3_00_evBoxOk 4 ⟨358, 359, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_337 :
    sms3_00_evBoxOk 4 ⟨359, 360, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_338 :
    sms3_00_evBoxOk 4 ⟨360, 361, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_339 :
    sms3_00_evBoxOk 4 ⟨361, 363, 32, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_340 :
    sms3_00_evBoxOk 4 ⟨363, 365, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_341 :
    sms3_00_evBoxOk 4 ⟨365, 367, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_342 :
    sms3_00_evBoxOk 4 ⟨367, 369, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_343 :
    sms3_00_evBoxOk 4 ⟨369, 371, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_344 :
    sms3_00_evBoxOk 4 ⟨371, 373, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_345 :
    sms3_00_evBoxOk 4 ⟨373, 375, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_346 :
    sms3_00_evBoxOk 4 ⟨375, 377, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_347 :
    sms3_00_evBoxOk 4 ⟨377, 379, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_348 :
    sms3_00_evBoxOk 4 ⟨379, 381, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_349 :
    sms3_00_evBoxOk 4 ⟨381, 383, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_350 :
    sms3_00_evBoxOk 4 ⟨383, 385, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_351 :
    sms3_00_evBoxOk 4 ⟨385, 387, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_352 :
    sms3_00_evBoxOk 4 ⟨387, 389, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_353 :
    sms3_00_evBoxOk 4 ⟨389, 391, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_354 :
    sms3_00_evBoxOk 4 ⟨391, 393, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_355 :
    sms3_00_evBoxOk 4 ⟨393, 395, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_356 :
    sms3_00_evBoxOk 4 ⟨395, 397, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_357 :
    sms3_00_evBoxOk 4 ⟨397, 399, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_358 :
    sms3_00_evBoxOk 4 ⟨399, 401, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_359 :
    sms3_00_evBoxOk 4 ⟨401, 403, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_360 :
    sms3_00_evBoxOk 4 ⟨403, 405, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_361 :
    sms3_00_evBoxOk 4 ⟨405, 409, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_362 :
    sms3_00_evBoxOk 4 ⟨409, 413, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_363 :
    sms3_00_evBoxOk 4 ⟨413, 417, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_364 :
    sms3_00_evBoxOk 4 ⟨417, 421, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_365 :
    sms3_00_evBoxOk 4 ⟨421, 425, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_366 :
    sms3_00_evBoxOk 4 ⟨425, 429, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_367 :
    sms3_00_evBoxOk 4 ⟨429, 433, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_368 :
    sms3_00_evBoxOk 4 ⟨433, 437, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_369 :
    sms3_00_evBoxOk 4 ⟨437, 441, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_370 :
    sms3_00_evBoxOk 4 ⟨441, 445, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_371 :
    sms3_00_evBoxOk 4 ⟨445, 449, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_372 :
    sms3_00_evBoxOk 4 ⟨449, 453, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_373 :
    sms3_00_evBoxOk 4 ⟨453, 457, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_374 :
    sms3_00_evBoxOk 4 ⟨457, 461, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_375 :
    sms3_00_evBoxOk 4 ⟨461, 465, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_376 :
    sms3_00_evBoxOk 4 ⟨465, 469, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_377 :
    sms3_00_evBoxOk 4 ⟨469, 473, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_378 :
    sms3_00_evBoxOk 4 ⟨473, 477, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_379 :
    sms3_00_evBoxOk 4 ⟨477, 481, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_380 :
    sms3_00_evBoxOk 4 ⟨481, 485, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_381 :
    sms3_00_evBoxOk 4 ⟨485, 493, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_382 :
    sms3_00_evBoxOk 4 ⟨493, 501, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_383 :
    sms3_00_evBoxOk 4 ⟨501, 509, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_384 :
    sms3_00_evBoxOk 4 ⟨509, 517, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_385 :
    sms3_00_evBoxOk 4 ⟨517, 525, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_386 :
    sms3_00_evBoxOk 4 ⟨525, 533, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_387 :
    sms3_00_evBoxOk 4 ⟨533, 541, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_388 :
    sms3_00_evBoxOk 4 ⟨541, 549, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_389 :
    sms3_00_evBoxOk 4 ⟨549, 557, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_390 :
    sms3_00_evBoxOk 4 ⟨557, 565, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_391 :
    sms3_00_evBoxOk 4 ⟨565, 573, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_392 :
    sms3_00_evBoxOk 4 ⟨573, 581, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_393 :
    sms3_00_evBoxOk 4 ⟨581, 589, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_394 :
    sms3_00_evBoxOk 4 ⟨589, 597, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_395 :
    sms3_00_evBoxOk 4 ⟨597, 605, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_396 :
    sms3_00_evBoxOk 4 ⟨605, 613, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_397 :
    sms3_00_evBoxOk 4 ⟨613, 621, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_398 :
    sms3_00_evBoxOk 4 ⟨621, 629, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_399 :
    sms3_00_evBoxOk 4 ⟨629, 637, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_400 :
    sms3_00_evBoxOk 4 ⟨637, 645, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_401 :
    sms3_00_evBoxOk 4 ⟨645, 661, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_402 :
    sms3_00_evBoxOk 4 ⟨661, 677, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_403 :
    sms3_00_evBoxOk 4 ⟨677, 693, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_404 :
    sms3_00_evBoxOk 4 ⟨693, 709, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_405 :
    sms3_00_evBoxOk 4 ⟨709, 725, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_406 :
    sms3_00_evBoxOk 4 ⟨725, 741, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_407 :
    sms3_00_evBoxOk 4 ⟨741, 757, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_408 :
    sms3_00_evBoxOk 4 ⟨757, 773, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_409 :
    sms3_00_evBoxOk 4 ⟨773, 789, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_410 :
    sms3_00_evBoxOk 4 ⟨789, 805, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_411 :
    sms3_00_evBoxOk 4 ⟨805, 821, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_412 :
    sms3_00_evBoxOk 4 ⟨821, 837, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_413 :
    sms3_00_evBoxOk 4 ⟨837, 853, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_414 :
    sms3_00_evBoxOk 4 ⟨853, 869, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_415 :
    sms3_00_evBoxOk 4 ⟨869, 885, 32, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_416 :
    sms3_00_evBoxOk 4 ⟨885, 901, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_417 :
    sms3_00_evBoxOk 4 ⟨901, 917, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_418 :
    sms3_00_evBoxOk 4 ⟨917, 933, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_419 :
    sms3_00_evBoxOk 4 ⟨933, 949, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_420 :
    sms3_00_evBoxOk 4 ⟨949, 965, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_421 :
    sms3_00_evBoxOk 4 ⟨965, 997, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_422 :
    sms3_00_evBoxOk 4 ⟨997, 1029, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_423 :
    sms3_00_evBoxOk 4 ⟨1029, 1061, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_424 :
    sms3_00_evBoxOk 4 ⟨1061, 1093, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_425 :
    sms3_00_evBoxOk 4 ⟨1093, 1125, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_426 :
    sms3_00_evBoxOk 4 ⟨1125, 1157, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_427 :
    sms3_00_evBoxOk 4 ⟨1157, 1189, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_428 :
    sms3_00_evBoxOk 4 ⟨1189, 1221, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_429 :
    sms3_00_evBoxOk 4 ⟨1221, 1253, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_430 :
    sms3_00_evBoxOk 4 ⟨1253, 1285, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_431 :
    sms3_00_evBoxOk 4 ⟨1285, 1317, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_432 :
    sms3_00_evBoxOk 4 ⟨1317, 1349, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_433 :
    sms3_00_evBoxOk 4 ⟨1349, 1381, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_434 :
    sms3_00_evBoxOk 4 ⟨1381, 1413, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_435 :
    sms3_00_evBoxOk 4 ⟨1413, 1445, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_436 :
    sms3_00_evBoxOk 4 ⟨1445, 1477, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_437 :
    sms3_00_evBoxOk 4 ⟨2954, 3013, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_438 :
    sms3_00_evBoxOk 4 ⟨3013, 3072, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      4 48 1
      203 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      4 48 1
      5 1 (sms3_00_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_59 <|
  hr
private theorem sms3_00_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      4 48 1
      479 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      4 48 1
      203 32 (sms3_00_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_119 <|
  hr
private theorem sms3_00_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      4 48 1
      539 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      4 48 1
      479 64 (sms3_00_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_179 <|
  hr
private theorem sms3_00_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      4 48 1
      599 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      4 48 1
      539 64 (sms3_00_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_239 <|
  hr
private theorem sms3_00_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      4 48 1
      659 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      4 48 1
      599 64 (sms3_00_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_299 <|
  hr
private theorem sms3_00_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      4 48 1
      403 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      4 48 1
      659 64 (sms3_00_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_359 <|
  hr
private theorem sms3_00_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      4 48 1
      949 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      4 48 1
      403 32 (sms3_00_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_419 <|
  hr
private theorem sms3_00_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      4 48 1
      949 32 sms3_00_ev4_boxes_c7 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev4_438 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem sms3_00_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      4 48 1
      5 1 sms3_00_ev4_boxes = true :=
  sms3_00_ev4_ok_s0 <|
  sms3_00_ev4_ok_s1 <|
  sms3_00_ev4_ok_s2 <|
  sms3_00_ev4_ok_s3 <|
  sms3_00_ev4_ok_s4 <|
  sms3_00_ev4_ok_s5 <|
  sms3_00_ev4_ok_s6 <|
  sms3_00_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
