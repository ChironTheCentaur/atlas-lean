/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1103Core

/-!
# Mixed Even Chunk 2 for `[0.515,0.516]x[1.4055,1.406]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m9t11_03` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t11_03_ev4_0 :
    m9t11_03_evBoxOk 4 ⟨320, 321, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_1 :
    m9t11_03_evBoxOk 4 ⟨321, 323, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_2 :
    m9t11_03_evBoxOk 4 ⟨323, 325, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_3 :
    m9t11_03_evBoxOk 4 ⟨325, 327, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_4 :
    m9t11_03_evBoxOk 4 ⟨327, 329, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_5 :
    m9t11_03_evBoxOk 4 ⟨329, 331, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_6 :
    m9t11_03_evBoxOk 4 ⟨331, 332, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_7 :
    m9t11_03_evBoxOk 4 ⟨332, 333, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_8 :
    m9t11_03_evBoxOk 4 ⟨333, 334, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_9 :
    m9t11_03_evBoxOk 4 ⟨334, 335, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_10 :
    m9t11_03_evBoxOk 4 ⟨335, 336, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_11 :
    m9t11_03_evBoxOk 4 ⟨336, 337, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_12 :
    m9t11_03_evBoxOk 4 ⟨337, 338, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_13 :
    m9t11_03_evBoxOk 4 ⟨338, 339, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_14 :
    m9t11_03_evBoxOk 4 ⟨339, 340, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_15 :
    m9t11_03_evBoxOk 4 ⟨340, 341, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_16 :
    m9t11_03_evBoxOk 4 ⟨341, 342, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_17 :
    m9t11_03_evBoxOk 4 ⟨342, 343, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_18 :
    m9t11_03_evBoxOk 4 ⟨343, 344, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_19 :
    m9t11_03_evBoxOk 4 ⟨344, 345, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_20 :
    m9t11_03_evBoxOk 4 ⟨345, 346, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_21 :
    m9t11_03_evBoxOk 4 ⟨346, 347, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_22 :
    m9t11_03_evBoxOk 4 ⟨347, 348, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_23 :
    m9t11_03_evBoxOk 4 ⟨348, 349, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_24 :
    m9t11_03_evBoxOk 4 ⟨349, 350, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_25 :
    m9t11_03_evBoxOk 4 ⟨175, 176, 32, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_26 :
    m9t11_03_evBoxOk 4 ⟨176, 177, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_27 :
    m9t11_03_evBoxOk 4 ⟨177, 178, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_28 :
    m9t11_03_evBoxOk 4 ⟨178, 179, 32, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_29 :
    m9t11_03_evBoxOk 4 ⟨179, 180, 32, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_30 :
    m9t11_03_evBoxOk 4 ⟨180, 181, 32, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_31 :
    m9t11_03_evBoxOk 4 ⟨181, 182, 32, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_32 :
    m9t11_03_evBoxOk 4 ⟨182, 183, 32, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_33 :
    m9t11_03_evBoxOk 4 ⟨183, 184, 32, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_34 :
    m9t11_03_evBoxOk 4 ⟨184, 185, 32, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_35 :
    m9t11_03_evBoxOk 4 ⟨185, 186, 32, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_36 :
    m9t11_03_evBoxOk 4 ⟨186, 187, 32, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_37 :
    m9t11_03_evBoxOk 4 ⟨187, 188, 32, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_38 :
    m9t11_03_evBoxOk 4 ⟨188, 189, 32, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_39 :
    m9t11_03_evBoxOk 4 ⟨189, 190, 32, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_40 :
    m9t11_03_evBoxOk 4 ⟨190, 191, 32, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_41 :
    m9t11_03_evBoxOk 4 ⟨191, 192, 32, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_42 :
    m9t11_03_evBoxOk 4 ⟨192, 193, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_43 :
    m9t11_03_evBoxOk 4 ⟨193, 194, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_44 :
    m9t11_03_evBoxOk 4 ⟨194, 195, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_45 :
    m9t11_03_evBoxOk 4 ⟨195, 196, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_46 :
    m9t11_03_evBoxOk 4 ⟨196, 197, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_47 :
    m9t11_03_evBoxOk 4 ⟨197, 198, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_48 :
    m9t11_03_evBoxOk 4 ⟨198, 199, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_49 :
    m9t11_03_evBoxOk 4 ⟨199, 200, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_50 :
    m9t11_03_evBoxOk 4 ⟨200, 201, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_51 :
    m9t11_03_evBoxOk 4 ⟨201, 202, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_52 :
    m9t11_03_evBoxOk 4 ⟨202, 203, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_53 :
    m9t11_03_evBoxOk 4 ⟨203, 204, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_54 :
    m9t11_03_evBoxOk 4 ⟨204, 205, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_55 :
    m9t11_03_evBoxOk 4 ⟨205, 206, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_56 :
    m9t11_03_evBoxOk 4 ⟨206, 207, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_57 :
    m9t11_03_evBoxOk 4 ⟨207, 208, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_58 :
    m9t11_03_evBoxOk 4 ⟨208, 209, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_59 :
    m9t11_03_evBoxOk 4 ⟨209, 210, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_60 :
    m9t11_03_evBoxOk 4 ⟨210, 211, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_61 :
    m9t11_03_evBoxOk 4 ⟨211, 212, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_62 :
    m9t11_03_evBoxOk 4 ⟨212, 213, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_63 :
    m9t11_03_evBoxOk 4 ⟨213, 214, 32, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_64 :
    m9t11_03_evBoxOk 4 ⟨428, 429, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_65 :
    m9t11_03_evBoxOk 4 ⟨429, 430, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_66 :
    m9t11_03_evBoxOk 4 ⟨430, 431, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_67 :
    m9t11_03_evBoxOk 4 ⟨431, 432, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_68 :
    m9t11_03_evBoxOk 4 ⟨432, 433, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_69 :
    m9t11_03_evBoxOk 4 ⟨433, 434, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_70 :
    m9t11_03_evBoxOk 4 ⟨434, 435, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_71 :
    m9t11_03_evBoxOk 4 ⟨435, 436, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_72 :
    m9t11_03_evBoxOk 4 ⟨436, 437, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_73 :
    m9t11_03_evBoxOk 4 ⟨437, 438, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_74 :
    m9t11_03_evBoxOk 4 ⟨438, 439, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_75 :
    m9t11_03_evBoxOk 4 ⟨439, 440, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_76 :
    m9t11_03_evBoxOk 4 ⟨440, 441, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_77 :
    m9t11_03_evBoxOk 4 ⟨441, 442, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_78 :
    m9t11_03_evBoxOk 4 ⟨442, 443, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_79 :
    m9t11_03_evBoxOk 4 ⟨443, 444, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_80 :
    m9t11_03_evBoxOk 4 ⟨444, 445, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_81 :
    m9t11_03_evBoxOk 4 ⟨445, 446, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_82 :
    m9t11_03_evBoxOk 4 ⟨446, 447, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_83 :
    m9t11_03_evBoxOk 4 ⟨447, 448, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_84 :
    m9t11_03_evBoxOk 4 ⟨896, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_85 :
    m9t11_03_evBoxOk 4 ⟨897, 898, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_86 :
    m9t11_03_evBoxOk 4 ⟨898, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_87 :
    m9t11_03_evBoxOk 4 ⟨899, 900, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_88 :
    m9t11_03_evBoxOk 4 ⟨900, 901, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_89 :
    m9t11_03_evBoxOk 4 ⟨901, 902, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_90 :
    m9t11_03_evBoxOk 4 ⟨902, 903, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_91 :
    m9t11_03_evBoxOk 4 ⟨903, 904, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_92 :
    m9t11_03_evBoxOk 4 ⟨904, 905, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_93 :
    m9t11_03_evBoxOk 4 ⟨905, 906, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_94 :
    m9t11_03_evBoxOk 4 ⟨906, 907, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_95 :
    m9t11_03_evBoxOk 4 ⟨907, 908, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_96 :
    m9t11_03_evBoxOk 4 ⟨908, 909, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_97 :
    m9t11_03_evBoxOk 4 ⟨909, 910, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_98 :
    m9t11_03_evBoxOk 4 ⟨910, 911, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_99 :
    m9t11_03_evBoxOk 4 ⟨911, 912, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_100 :
    m9t11_03_evBoxOk 4 ⟨912, 913, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_101 :
    m9t11_03_evBoxOk 4 ⟨913, 914, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_102 :
    m9t11_03_evBoxOk 4 ⟨914, 915, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_103 :
    m9t11_03_evBoxOk 4 ⟨915, 916, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_104 :
    m9t11_03_evBoxOk 4 ⟨916, 917, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_105 :
    m9t11_03_evBoxOk 4 ⟨917, 918, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_106 :
    m9t11_03_evBoxOk 4 ⟨918, 919, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_107 :
    m9t11_03_evBoxOk 4 ⟨919, 920, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_108 :
    m9t11_03_evBoxOk 4 ⟨920, 921, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_109 :
    m9t11_03_evBoxOk 4 ⟨921, 922, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_110 :
    m9t11_03_evBoxOk 4 ⟨922, 923, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_111 :
    m9t11_03_evBoxOk 4 ⟨923, 924, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_112 :
    m9t11_03_evBoxOk 4 ⟨924, 925, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_113 :
    m9t11_03_evBoxOk 4 ⟨925, 926, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_114 :
    m9t11_03_evBoxOk 4 ⟨463, 464, 64, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_115 :
    m9t11_03_evBoxOk 4 ⟨464, 465, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_116 :
    m9t11_03_evBoxOk 4 ⟨465, 466, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_117 :
    m9t11_03_evBoxOk 4 ⟨466, 467, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_118 :
    m9t11_03_evBoxOk 4 ⟨467, 468, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_119 :
    m9t11_03_evBoxOk 4 ⟨468, 469, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_120 :
    m9t11_03_evBoxOk 4 ⟨469, 470, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_121 :
    m9t11_03_evBoxOk 4 ⟨470, 471, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_122 :
    m9t11_03_evBoxOk 4 ⟨471, 472, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_123 :
    m9t11_03_evBoxOk 4 ⟨472, 473, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_124 :
    m9t11_03_evBoxOk 4 ⟨473, 474, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_125 :
    m9t11_03_evBoxOk 4 ⟨474, 475, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_126 :
    m9t11_03_evBoxOk 4 ⟨475, 476, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_127 :
    m9t11_03_evBoxOk 4 ⟨476, 477, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_128 :
    m9t11_03_evBoxOk 4 ⟨477, 478, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_129 :
    m9t11_03_evBoxOk 4 ⟨478, 479, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_130 :
    m9t11_03_evBoxOk 4 ⟨479, 480, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_131 :
    m9t11_03_evBoxOk 4 ⟨480, 481, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_132 :
    m9t11_03_evBoxOk 4 ⟨481, 482, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_133 :
    m9t11_03_evBoxOk 4 ⟨482, 483, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_134 :
    m9t11_03_evBoxOk 4 ⟨483, 484, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_135 :
    m9t11_03_evBoxOk 4 ⟨484, 485, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_136 :
    m9t11_03_evBoxOk 4 ⟨485, 486, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_137 :
    m9t11_03_evBoxOk 4 ⟨486, 487, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_138 :
    m9t11_03_evBoxOk 4 ⟨487, 488, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_139 :
    m9t11_03_evBoxOk 4 ⟨488, 489, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_140 :
    m9t11_03_evBoxOk 4 ⟨489, 490, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_141 :
    m9t11_03_evBoxOk 4 ⟨490, 491, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_142 :
    m9t11_03_evBoxOk 4 ⟨491, 492, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_143 :
    m9t11_03_evBoxOk 4 ⟨492, 493, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_144 :
    m9t11_03_evBoxOk 4 ⟨493, 494, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_145 :
    m9t11_03_evBoxOk 4 ⟨494, 495, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_146 :
    m9t11_03_evBoxOk 4 ⟨495, 496, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_147 :
    m9t11_03_evBoxOk 4 ⟨496, 497, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_148 :
    m9t11_03_evBoxOk 4 ⟨497, 498, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_149 :
    m9t11_03_evBoxOk 4 ⟨498, 499, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_150 :
    m9t11_03_evBoxOk 4 ⟨499, 500, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_151 :
    m9t11_03_evBoxOk 4 ⟨500, 501, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_152 :
    m9t11_03_evBoxOk 4 ⟨501, 502, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_153 :
    m9t11_03_evBoxOk 4 ⟨502, 503, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_154 :
    m9t11_03_evBoxOk 4 ⟨503, 504, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_155 :
    m9t11_03_evBoxOk 4 ⟨504, 505, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_156 :
    m9t11_03_evBoxOk 4 ⟨505, 506, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_157 :
    m9t11_03_evBoxOk 4 ⟨506, 507, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_158 :
    m9t11_03_evBoxOk 4 ⟨507, 508, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_159 :
    m9t11_03_evBoxOk 4 ⟨508, 509, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_160 :
    m9t11_03_evBoxOk 4 ⟨509, 510, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_161 :
    m9t11_03_evBoxOk 4 ⟨510, 511, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_162 :
    m9t11_03_evBoxOk 4 ⟨511, 512, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_163 :
    m9t11_03_evBoxOk 4 ⟨512, 513, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_164 :
    m9t11_03_evBoxOk 4 ⟨513, 514, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_165 :
    m9t11_03_evBoxOk 4 ⟨514, 515, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_166 :
    m9t11_03_evBoxOk 4 ⟨515, 516, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_167 :
    m9t11_03_evBoxOk 4 ⟨516, 517, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_168 :
    m9t11_03_evBoxOk 4 ⟨517, 518, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_169 :
    m9t11_03_evBoxOk 4 ⟨518, 519, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_170 :
    m9t11_03_evBoxOk 4 ⟨519, 520, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_171 :
    m9t11_03_evBoxOk 4 ⟨520, 521, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_172 :
    m9t11_03_evBoxOk 4 ⟨521, 522, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_173 :
    m9t11_03_evBoxOk 4 ⟨522, 523, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_174 :
    m9t11_03_evBoxOk 4 ⟨523, 524, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_175 :
    m9t11_03_evBoxOk 4 ⟨524, 525, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_176 :
    m9t11_03_evBoxOk 4 ⟨525, 526, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_177 :
    m9t11_03_evBoxOk 4 ⟨263, 264, 32, 20, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_178 :
    m9t11_03_evBoxOk 4 ⟨264, 265, 32, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_179 :
    m9t11_03_evBoxOk 4 ⟨265, 266, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_180 :
    m9t11_03_evBoxOk 4 ⟨266, 267, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_181 :
    m9t11_03_evBoxOk 4 ⟨267, 268, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_182 :
    m9t11_03_evBoxOk 4 ⟨268, 269, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_183 :
    m9t11_03_evBoxOk 4 ⟨269, 270, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_184 :
    m9t11_03_evBoxOk 4 ⟨270, 271, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_185 :
    m9t11_03_evBoxOk 4 ⟨271, 272, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_186 :
    m9t11_03_evBoxOk 4 ⟨272, 273, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_187 :
    m9t11_03_evBoxOk 4 ⟨273, 274, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_188 :
    m9t11_03_evBoxOk 4 ⟨274, 275, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_189 :
    m9t11_03_evBoxOk 4 ⟨275, 276, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_190 :
    m9t11_03_evBoxOk 4 ⟨276, 277, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_191 :
    m9t11_03_evBoxOk 4 ⟨277, 278, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_192 :
    m9t11_03_evBoxOk 4 ⟨278, 279, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_193 :
    m9t11_03_evBoxOk 4 ⟨279, 280, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_194 :
    m9t11_03_evBoxOk 4 ⟨280, 281, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_195 :
    m9t11_03_evBoxOk 4 ⟨281, 282, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_196 :
    m9t11_03_evBoxOk 4 ⟨282, 283, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_197 :
    m9t11_03_evBoxOk 4 ⟨283, 284, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_198 :
    m9t11_03_evBoxOk 4 ⟨284, 285, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_199 :
    m9t11_03_evBoxOk 4 ⟨285, 286, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_200 :
    m9t11_03_evBoxOk 4 ⟨286, 287, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_201 :
    m9t11_03_evBoxOk 4 ⟨287, 288, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_202 :
    m9t11_03_evBoxOk 4 ⟨288, 289, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_203 :
    m9t11_03_evBoxOk 4 ⟨289, 290, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_204 :
    m9t11_03_evBoxOk 4 ⟨290, 291, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_205 :
    m9t11_03_evBoxOk 4 ⟨291, 292, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_206 :
    m9t11_03_evBoxOk 4 ⟨292, 293, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_207 :
    m9t11_03_evBoxOk 4 ⟨293, 294, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_208 :
    m9t11_03_evBoxOk 4 ⟨294, 295, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_209 :
    m9t11_03_evBoxOk 4 ⟨295, 296, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_210 :
    m9t11_03_evBoxOk 4 ⟨296, 297, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_211 :
    m9t11_03_evBoxOk 4 ⟨297, 298, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_212 :
    m9t11_03_evBoxOk 4 ⟨298, 299, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_213 :
    m9t11_03_evBoxOk 4 ⟨299, 300, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_214 :
    m9t11_03_evBoxOk 4 ⟨300, 301, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_215 :
    m9t11_03_evBoxOk 4 ⟨301, 302, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_216 :
    m9t11_03_evBoxOk 4 ⟨302, 303, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_217 :
    m9t11_03_evBoxOk 4 ⟨303, 304, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_218 :
    m9t11_03_evBoxOk 4 ⟨304, 305, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_219 :
    m9t11_03_evBoxOk 4 ⟨305, 306, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_220 :
    m9t11_03_evBoxOk 4 ⟨306, 307, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_221 :
    m9t11_03_evBoxOk 4 ⟨307, 308, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_222 :
    m9t11_03_evBoxOk 4 ⟨308, 309, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_223 :
    m9t11_03_evBoxOk 4 ⟨309, 310, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_224 :
    m9t11_03_evBoxOk 4 ⟨310, 311, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_225 :
    m9t11_03_evBoxOk 4 ⟨311, 312, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_226 :
    m9t11_03_evBoxOk 4 ⟨312, 313, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_227 :
    m9t11_03_evBoxOk 4 ⟨313, 314, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_228 :
    m9t11_03_evBoxOk 4 ⟨314, 315, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_229 :
    m9t11_03_evBoxOk 4 ⟨315, 316, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_230 :
    m9t11_03_evBoxOk 4 ⟨316, 317, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_231 :
    m9t11_03_evBoxOk 4 ⟨317, 318, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_232 :
    m9t11_03_evBoxOk 4 ⟨318, 319, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_233 :
    m9t11_03_evBoxOk 4 ⟨319, 320, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_234 :
    m9t11_03_evBoxOk 4 ⟨320, 321, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_235 :
    m9t11_03_evBoxOk 4 ⟨321, 322, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_236 :
    m9t11_03_evBoxOk 4 ⟨322, 323, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_237 :
    m9t11_03_evBoxOk 4 ⟨323, 324, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_238 :
    m9t11_03_evBoxOk 4 ⟨324, 325, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_239 :
    m9t11_03_evBoxOk 4 ⟨325, 326, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_240 :
    m9t11_03_evBoxOk 4 ⟨326, 327, 32, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_241 :
    m9t11_03_evBoxOk 4 ⟨654, 655, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_242 :
    m9t11_03_evBoxOk 4 ⟨655, 656, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_243 :
    m9t11_03_evBoxOk 4 ⟨656, 657, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_244 :
    m9t11_03_evBoxOk 4 ⟨657, 658, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_245 :
    m9t11_03_evBoxOk 4 ⟨658, 659, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_246 :
    m9t11_03_evBoxOk 4 ⟨659, 660, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_247 :
    m9t11_03_evBoxOk 4 ⟨660, 661, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_248 :
    m9t11_03_evBoxOk 4 ⟨661, 662, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_249 :
    m9t11_03_evBoxOk 4 ⟨662, 663, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_250 :
    m9t11_03_evBoxOk 4 ⟨663, 664, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_251 :
    m9t11_03_evBoxOk 4 ⟨664, 665, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_252 :
    m9t11_03_evBoxOk 4 ⟨665, 666, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_253 :
    m9t11_03_evBoxOk 4 ⟨666, 667, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_254 :
    m9t11_03_evBoxOk 4 ⟨667, 668, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_255 :
    m9t11_03_evBoxOk 4 ⟨668, 669, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_256 :
    m9t11_03_evBoxOk 4 ⟨669, 670, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_257 :
    m9t11_03_evBoxOk 4 ⟨670, 671, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_258 :
    m9t11_03_evBoxOk 4 ⟨671, 673, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_259 :
    m9t11_03_evBoxOk 4 ⟨673, 675, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_260 :
    m9t11_03_evBoxOk 4 ⟨675, 677, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_261 :
    m9t11_03_evBoxOk 4 ⟨677, 679, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_262 :
    m9t11_03_evBoxOk 4 ⟨679, 681, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_263 :
    m9t11_03_evBoxOk 4 ⟨681, 683, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_264 :
    m9t11_03_evBoxOk 4 ⟨683, 685, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_265 :
    m9t11_03_evBoxOk 4 ⟨685, 687, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_266 :
    m9t11_03_evBoxOk 4 ⟨687, 689, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_267 :
    m9t11_03_evBoxOk 4 ⟨689, 691, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_268 :
    m9t11_03_evBoxOk 4 ⟨691, 693, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_269 :
    m9t11_03_evBoxOk 4 ⟨693, 695, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_270 :
    m9t11_03_evBoxOk 4 ⟨695, 697, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_271 :
    m9t11_03_evBoxOk 4 ⟨697, 699, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_272 :
    m9t11_03_evBoxOk 4 ⟨699, 701, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_273 :
    m9t11_03_evBoxOk 4 ⟨701, 703, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_274 :
    m9t11_03_evBoxOk 4 ⟨703, 705, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_275 :
    m9t11_03_evBoxOk 4 ⟨705, 707, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_276 :
    m9t11_03_evBoxOk 4 ⟨707, 709, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_277 :
    m9t11_03_evBoxOk 4 ⟨709, 711, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_278 :
    m9t11_03_evBoxOk 4 ⟨711, 713, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_279 :
    m9t11_03_evBoxOk 4 ⟨713, 715, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_280 :
    m9t11_03_evBoxOk 4 ⟨715, 717, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_281 :
    m9t11_03_evBoxOk 4 ⟨717, 721, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_282 :
    m9t11_03_evBoxOk 4 ⟨721, 725, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_283 :
    m9t11_03_evBoxOk 4 ⟨725, 729, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_284 :
    m9t11_03_evBoxOk 4 ⟨729, 733, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_285 :
    m9t11_03_evBoxOk 4 ⟨733, 737, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_286 :
    m9t11_03_evBoxOk 4 ⟨737, 741, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_287 :
    m9t11_03_evBoxOk 4 ⟨741, 745, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_288 :
    m9t11_03_evBoxOk 4 ⟨745, 749, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_289 :
    m9t11_03_evBoxOk 4 ⟨749, 753, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_290 :
    m9t11_03_evBoxOk 4 ⟨753, 757, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_291 :
    m9t11_03_evBoxOk 4 ⟨757, 761, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_292 :
    m9t11_03_evBoxOk 4 ⟨761, 765, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_293 :
    m9t11_03_evBoxOk 4 ⟨765, 769, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_294 :
    m9t11_03_evBoxOk 4 ⟨769, 773, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_295 :
    m9t11_03_evBoxOk 4 ⟨773, 777, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_296 :
    m9t11_03_evBoxOk 4 ⟨777, 781, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_297 :
    m9t11_03_evBoxOk 4 ⟨781, 785, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_298 :
    m9t11_03_evBoxOk 4 ⟨785, 793, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_299 :
    m9t11_03_evBoxOk 4 ⟨793, 801, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_300 :
    m9t11_03_evBoxOk 4 ⟨801, 809, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_301 :
    m9t11_03_evBoxOk 4 ⟨809, 817, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_302 :
    m9t11_03_evBoxOk 4 ⟨817, 825, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_303 :
    m9t11_03_evBoxOk 4 ⟨825, 833, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_304 :
    m9t11_03_evBoxOk 4 ⟨833, 841, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_305 :
    m9t11_03_evBoxOk 4 ⟨841, 849, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_306 :
    m9t11_03_evBoxOk 4 ⟨849, 857, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_307 :
    m9t11_03_evBoxOk 4 ⟨857, 865, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_308 :
    m9t11_03_evBoxOk 4 ⟨865, 873, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_309 :
    m9t11_03_evBoxOk 4 ⟨873, 881, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_310 :
    m9t11_03_evBoxOk 4 ⟨881, 889, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_311 :
    m9t11_03_evBoxOk 4 ⟨889, 897, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_312 :
    m9t11_03_evBoxOk 4 ⟨897, 905, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_313 :
    m9t11_03_evBoxOk 4 ⟨905, 913, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_314 :
    m9t11_03_evBoxOk 4 ⟨913, 929, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_315 :
    m9t11_03_evBoxOk 4 ⟨929, 945, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_316 :
    m9t11_03_evBoxOk 4 ⟨945, 961, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_317 :
    m9t11_03_evBoxOk 4 ⟨961, 977, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_318 :
    m9t11_03_evBoxOk 4 ⟨977, 993, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_319 :
    m9t11_03_evBoxOk 4 ⟨993, 1009, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_320 :
    m9t11_03_evBoxOk 4 ⟨1009, 1025, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_321 :
    m9t11_03_evBoxOk 4 ⟨1025, 1041, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_322 :
    m9t11_03_evBoxOk 4 ⟨1041, 1057, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_323 :
    m9t11_03_evBoxOk 4 ⟨1057, 1073, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_324 :
    m9t11_03_evBoxOk 4 ⟨1073, 1089, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_325 :
    m9t11_03_evBoxOk 4 ⟨1089, 1105, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_326 :
    m9t11_03_evBoxOk 4 ⟨1105, 1121, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_327 :
    m9t11_03_evBoxOk 4 ⟨1121, 1137, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_328 :
    m9t11_03_evBoxOk 4 ⟨1137, 1153, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_329 :
    m9t11_03_evBoxOk 4 ⟨1153, 1169, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_330 :
    m9t11_03_evBoxOk 4 ⟨1169, 1201, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_331 :
    m9t11_03_evBoxOk 4 ⟨1201, 1233, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_332 :
    m9t11_03_evBoxOk 4 ⟨1233, 1265, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_333 :
    m9t11_03_evBoxOk 4 ⟨1265, 1297, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_334 :
    m9t11_03_evBoxOk 4 ⟨1297, 1329, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_335 :
    m9t11_03_evBoxOk 4 ⟨1329, 1361, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_336 :
    m9t11_03_evBoxOk 4 ⟨1361, 1393, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_337 :
    m9t11_03_evBoxOk 4 ⟨1393, 1425, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_338 :
    m9t11_03_evBoxOk 4 ⟨1425, 1457, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_339 :
    m9t11_03_evBoxOk 4 ⟨1457, 1489, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_340 :
    m9t11_03_evBoxOk 4 ⟨1489, 1521, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_341 :
    m9t11_03_evBoxOk 4 ⟨1521, 1553, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_342 :
    m9t11_03_evBoxOk 4 ⟨1553, 1585, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_343 :
    m9t11_03_evBoxOk 4 ⟨1585, 1617, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_344 :
    m9t11_03_evBoxOk 4 ⟨1617, 1649, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_345 :
    m9t11_03_evBoxOk 4 ⟨1649, 1681, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_346 :
    m9t11_03_evBoxOk 4 ⟨1681, 1713, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_347 :
    m9t11_03_evBoxOk 4 ⟨1713, 1777, 64, 11, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_348 :
    m9t11_03_evBoxOk 4 ⟨1777, 1841, 64, 11, 5, 0⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_349 :
    m9t11_03_evBoxOk 4 ⟨1841, 1905, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_350 :
    m9t11_03_evBoxOk 4 ⟨1905, 1969, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_351 :
    m9t11_03_evBoxOk 4 ⟨1969, 2033, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_352 :
    m9t11_03_evBoxOk 4 ⟨2033, 2097, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_353 :
    m9t11_03_evBoxOk 4 ⟨2097, 2161, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_354 :
    m9t11_03_evBoxOk 4 ⟨2161, 2225, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_355 :
    m9t11_03_evBoxOk 4 ⟨2225, 2289, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_356 :
    m9t11_03_evBoxOk 4 ⟨2289, 2353, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_357 :
    m9t11_03_evBoxOk 4 ⟨2353, 2417, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_358 :
    m9t11_03_evBoxOk 4 ⟨2417, 2481, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_359 :
    m9t11_03_evBoxOk 4 ⟨2481, 2545, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_360 :
    m9t11_03_evBoxOk 4 ⟨2545, 2609, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_361 :
    m9t11_03_evBoxOk 4 ⟨2609, 2673, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_362 :
    m9t11_03_evBoxOk 4 ⟨2673, 2737, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_363 :
    m9t11_03_evBoxOk 4 ⟨2737, 2801, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_364 :
    m9t11_03_evBoxOk 4 ⟨2801, 2865, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_365 :
    m9t11_03_evBoxOk 4 ⟨2865, 2929, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_366 :
    m9t11_03_evBoxOk 4 ⟨2929, 3057, 64, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_367 :
    m9t11_03_evBoxOk 4 ⟨3057, 3072, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t11_03_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_03_m11 m9t11_03_m12 m9t11_03_m22
      m9t11_03_m11Col m9t11_03_m12Col m9t11_03_m22Col
      m9t11_03_hsI m9t11_03_hσI m9t11_03_heI
      4 48 1
      210 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_03_m11 m9t11_03_m12 m9t11_03_m22
      m9t11_03_m11Col m9t11_03_m12Col m9t11_03_m22Col
      m9t11_03_hsI m9t11_03_hσI m9t11_03_heI
      4 48 1
      5 1 (m9t11_03_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_59 <|
  hr
private theorem m9t11_03_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_03_m11 m9t11_03_m12 m9t11_03_m22
      m9t11_03_m11Col m9t11_03_m12Col m9t11_03_m22Col
      m9t11_03_hsI m9t11_03_hσI m9t11_03_heI
      4 48 1
      469 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_03_m11 m9t11_03_m12 m9t11_03_m22
      m9t11_03_m11Col m9t11_03_m12Col m9t11_03_m22Col
      m9t11_03_hsI m9t11_03_hσI m9t11_03_heI
      4 48 1
      210 32 (m9t11_03_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_119 <|
  hr
private theorem m9t11_03_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_03_m11 m9t11_03_m12 m9t11_03_m22
      m9t11_03_m11Col m9t11_03_m12Col m9t11_03_m22Col
      m9t11_03_hsI m9t11_03_hσI m9t11_03_heI
      4 48 1
      266 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_03_m11 m9t11_03_m12 m9t11_03_m22
      m9t11_03_m11Col m9t11_03_m12Col m9t11_03_m22Col
      m9t11_03_hsI m9t11_03_hσI m9t11_03_heI
      4 48 1
      469 64 (m9t11_03_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_179 <|
  hr
private theorem m9t11_03_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_03_m11 m9t11_03_m12 m9t11_03_m22
      m9t11_03_m11Col m9t11_03_m12Col m9t11_03_m22Col
      m9t11_03_hsI m9t11_03_hσI m9t11_03_heI
      4 48 1
      326 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_03_m11 m9t11_03_m12 m9t11_03_m22
      m9t11_03_m11Col m9t11_03_m12Col m9t11_03_m22Col
      m9t11_03_hsI m9t11_03_hσI m9t11_03_heI
      4 48 1
      266 32 (m9t11_03_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_239 <|
  hr
private theorem m9t11_03_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_03_m11 m9t11_03_m12 m9t11_03_m22
      m9t11_03_m11Col m9t11_03_m12Col m9t11_03_m22Col
      m9t11_03_hsI m9t11_03_hσI m9t11_03_heI
      4 48 1
      801 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_03_m11 m9t11_03_m12 m9t11_03_m22
      m9t11_03_m11Col m9t11_03_m12Col m9t11_03_m22Col
      m9t11_03_hsI m9t11_03_hσI m9t11_03_heI
      4 48 1
      326 32 (m9t11_03_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_299 <|
  hr
private theorem m9t11_03_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_03_m11 m9t11_03_m12 m9t11_03_m22
      m9t11_03_m11Col m9t11_03_m12Col m9t11_03_m22Col
      m9t11_03_hsI m9t11_03_hσI m9t11_03_heI
      4 48 1
      2545 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_03_m11 m9t11_03_m12 m9t11_03_m22
      m9t11_03_m11Col m9t11_03_m12Col m9t11_03_m22Col
      m9t11_03_hsI m9t11_03_hσI m9t11_03_heI
      4 48 1
      801 64 (m9t11_03_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_359 <|
  hr
private theorem m9t11_03_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_03_m11 m9t11_03_m12 m9t11_03_m22
      m9t11_03_m11Col m9t11_03_m12Col m9t11_03_m22Col
      m9t11_03_hsI m9t11_03_hσI m9t11_03_heI
      4 48 1
      2545 64 m9t11_03_ev4_boxes_c6 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t11_03_ev4_367 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t11_03_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_03_m11 m9t11_03_m12 m9t11_03_m22
      m9t11_03_m11Col m9t11_03_m12Col m9t11_03_m22Col
      m9t11_03_hsI m9t11_03_hσI m9t11_03_heI
      4 48 1
      5 1 m9t11_03_ev4_boxes = true :=
  m9t11_03_ev4_ok_s0 <|
  m9t11_03_ev4_ok_s1 <|
  m9t11_03_ev4_ok_s2 <|
  m9t11_03_ev4_ok_s3 <|
  m9t11_03_ev4_ok_s4 <|
  m9t11_03_ev4_ok_s5 <|
  m9t11_03_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
