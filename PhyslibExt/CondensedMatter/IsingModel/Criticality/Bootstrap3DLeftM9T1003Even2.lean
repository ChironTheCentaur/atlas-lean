/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1003Core

/-!
# Mixed Even Chunk 2 for `[0.515,0.516]x[1.4035,1.404]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m9t10_03` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t10_03_ev4_0 :
    m9t10_03_evBoxOk 4 ⟨320, 321, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_1 :
    m9t10_03_evBoxOk 4 ⟨321, 323, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_2 :
    m9t10_03_evBoxOk 4 ⟨323, 325, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_3 :
    m9t10_03_evBoxOk 4 ⟨325, 327, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_4 :
    m9t10_03_evBoxOk 4 ⟨327, 329, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_5 :
    m9t10_03_evBoxOk 4 ⟨329, 331, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_6 :
    m9t10_03_evBoxOk 4 ⟨331, 332, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_7 :
    m9t10_03_evBoxOk 4 ⟨332, 333, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_8 :
    m9t10_03_evBoxOk 4 ⟨333, 334, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_9 :
    m9t10_03_evBoxOk 4 ⟨334, 335, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_10 :
    m9t10_03_evBoxOk 4 ⟨335, 336, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_11 :
    m9t10_03_evBoxOk 4 ⟨336, 337, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_12 :
    m9t10_03_evBoxOk 4 ⟨337, 338, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_13 :
    m9t10_03_evBoxOk 4 ⟨338, 339, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_14 :
    m9t10_03_evBoxOk 4 ⟨339, 340, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_15 :
    m9t10_03_evBoxOk 4 ⟨340, 341, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_16 :
    m9t10_03_evBoxOk 4 ⟨341, 342, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_17 :
    m9t10_03_evBoxOk 4 ⟨342, 343, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_18 :
    m9t10_03_evBoxOk 4 ⟨343, 344, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_19 :
    m9t10_03_evBoxOk 4 ⟨344, 345, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_20 :
    m9t10_03_evBoxOk 4 ⟨345, 346, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_21 :
    m9t10_03_evBoxOk 4 ⟨346, 347, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_22 :
    m9t10_03_evBoxOk 4 ⟨347, 348, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_23 :
    m9t10_03_evBoxOk 4 ⟨348, 349, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_24 :
    m9t10_03_evBoxOk 4 ⟨349, 351, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_25 :
    m9t10_03_evBoxOk 4 ⟨351, 353, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_26 :
    m9t10_03_evBoxOk 4 ⟨353, 355, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_27 :
    m9t10_03_evBoxOk 4 ⟨355, 357, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_28 :
    m9t10_03_evBoxOk 4 ⟨357, 359, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_29 :
    m9t10_03_evBoxOk 4 ⟨359, 361, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_30 :
    m9t10_03_evBoxOk 4 ⟨361, 363, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_31 :
    m9t10_03_evBoxOk 4 ⟨363, 365, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_32 :
    m9t10_03_evBoxOk 4 ⟨365, 367, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_33 :
    m9t10_03_evBoxOk 4 ⟨367, 369, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_34 :
    m9t10_03_evBoxOk 4 ⟨369, 371, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_35 :
    m9t10_03_evBoxOk 4 ⟨371, 373, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_36 :
    m9t10_03_evBoxOk 4 ⟨373, 375, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_37 :
    m9t10_03_evBoxOk 4 ⟨375, 377, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_38 :
    m9t10_03_evBoxOk 4 ⟨377, 379, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_39 :
    m9t10_03_evBoxOk 4 ⟨379, 381, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_40 :
    m9t10_03_evBoxOk 4 ⟨381, 383, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_41 :
    m9t10_03_evBoxOk 4 ⟨383, 385, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_42 :
    m9t10_03_evBoxOk 4 ⟨385, 387, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_43 :
    m9t10_03_evBoxOk 4 ⟨387, 389, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_44 :
    m9t10_03_evBoxOk 4 ⟨389, 391, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_45 :
    m9t10_03_evBoxOk 4 ⟨391, 393, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_46 :
    m9t10_03_evBoxOk 4 ⟨393, 395, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_47 :
    m9t10_03_evBoxOk 4 ⟨395, 397, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_48 :
    m9t10_03_evBoxOk 4 ⟨397, 399, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_49 :
    m9t10_03_evBoxOk 4 ⟨399, 401, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_50 :
    m9t10_03_evBoxOk 4 ⟨401, 403, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_51 :
    m9t10_03_evBoxOk 4 ⟨403, 405, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_52 :
    m9t10_03_evBoxOk 4 ⟨405, 407, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_53 :
    m9t10_03_evBoxOk 4 ⟨407, 409, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_54 :
    m9t10_03_evBoxOk 4 ⟨409, 411, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_55 :
    m9t10_03_evBoxOk 4 ⟨411, 413, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_56 :
    m9t10_03_evBoxOk 4 ⟨413, 415, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_57 :
    m9t10_03_evBoxOk 4 ⟨415, 417, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_58 :
    m9t10_03_evBoxOk 4 ⟨417, 419, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_59 :
    m9t10_03_evBoxOk 4 ⟨419, 421, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_60 :
    m9t10_03_evBoxOk 4 ⟨421, 422, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_61 :
    m9t10_03_evBoxOk 4 ⟨422, 423, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_62 :
    m9t10_03_evBoxOk 4 ⟨423, 424, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_63 :
    m9t10_03_evBoxOk 4 ⟨424, 425, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_64 :
    m9t10_03_evBoxOk 4 ⟨425, 426, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_65 :
    m9t10_03_evBoxOk 4 ⟨426, 427, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_66 :
    m9t10_03_evBoxOk 4 ⟨427, 428, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_67 :
    m9t10_03_evBoxOk 4 ⟨428, 429, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_68 :
    m9t10_03_evBoxOk 4 ⟨429, 430, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_69 :
    m9t10_03_evBoxOk 4 ⟨430, 431, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_70 :
    m9t10_03_evBoxOk 4 ⟨431, 432, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_71 :
    m9t10_03_evBoxOk 4 ⟨432, 433, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_72 :
    m9t10_03_evBoxOk 4 ⟨433, 434, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_73 :
    m9t10_03_evBoxOk 4 ⟨434, 435, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_74 :
    m9t10_03_evBoxOk 4 ⟨435, 436, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_75 :
    m9t10_03_evBoxOk 4 ⟨436, 437, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_76 :
    m9t10_03_evBoxOk 4 ⟨437, 438, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_77 :
    m9t10_03_evBoxOk 4 ⟨438, 439, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_78 :
    m9t10_03_evBoxOk 4 ⟨439, 440, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_79 :
    m9t10_03_evBoxOk 4 ⟨440, 441, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_80 :
    m9t10_03_evBoxOk 4 ⟨441, 442, 64, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_81 :
    m9t10_03_evBoxOk 4 ⟨884, 885, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_82 :
    m9t10_03_evBoxOk 4 ⟨885, 886, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_83 :
    m9t10_03_evBoxOk 4 ⟨886, 887, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_84 :
    m9t10_03_evBoxOk 4 ⟨887, 888, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_85 :
    m9t10_03_evBoxOk 4 ⟨888, 889, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_86 :
    m9t10_03_evBoxOk 4 ⟨889, 890, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_87 :
    m9t10_03_evBoxOk 4 ⟨890, 891, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_88 :
    m9t10_03_evBoxOk 4 ⟨891, 892, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_89 :
    m9t10_03_evBoxOk 4 ⟨892, 893, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_90 :
    m9t10_03_evBoxOk 4 ⟨893, 894, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_91 :
    m9t10_03_evBoxOk 4 ⟨894, 895, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_92 :
    m9t10_03_evBoxOk 4 ⟨895, 896, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_93 :
    m9t10_03_evBoxOk 4 ⟨896, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_94 :
    m9t10_03_evBoxOk 4 ⟨897, 898, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_95 :
    m9t10_03_evBoxOk 4 ⟨898, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_96 :
    m9t10_03_evBoxOk 4 ⟨899, 900, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_97 :
    m9t10_03_evBoxOk 4 ⟨900, 901, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_98 :
    m9t10_03_evBoxOk 4 ⟨901, 902, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_99 :
    m9t10_03_evBoxOk 4 ⟨902, 903, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_100 :
    m9t10_03_evBoxOk 4 ⟨903, 904, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_101 :
    m9t10_03_evBoxOk 4 ⟨904, 905, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_102 :
    m9t10_03_evBoxOk 4 ⟨905, 906, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_103 :
    m9t10_03_evBoxOk 4 ⟨906, 907, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_104 :
    m9t10_03_evBoxOk 4 ⟨907, 908, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_105 :
    m9t10_03_evBoxOk 4 ⟨908, 909, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_106 :
    m9t10_03_evBoxOk 4 ⟨909, 910, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_107 :
    m9t10_03_evBoxOk 4 ⟨910, 911, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_108 :
    m9t10_03_evBoxOk 4 ⟨911, 912, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_109 :
    m9t10_03_evBoxOk 4 ⟨912, 913, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_110 :
    m9t10_03_evBoxOk 4 ⟨913, 915, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_111 :
    m9t10_03_evBoxOk 4 ⟨915, 917, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_112 :
    m9t10_03_evBoxOk 4 ⟨917, 919, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_113 :
    m9t10_03_evBoxOk 4 ⟨919, 921, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_114 :
    m9t10_03_evBoxOk 4 ⟨921, 923, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_115 :
    m9t10_03_evBoxOk 4 ⟨923, 925, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_116 :
    m9t10_03_evBoxOk 4 ⟨925, 927, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_117 :
    m9t10_03_evBoxOk 4 ⟨927, 929, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_118 :
    m9t10_03_evBoxOk 4 ⟨929, 931, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_119 :
    m9t10_03_evBoxOk 4 ⟨931, 933, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_120 :
    m9t10_03_evBoxOk 4 ⟨933, 935, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_121 :
    m9t10_03_evBoxOk 4 ⟨935, 937, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_122 :
    m9t10_03_evBoxOk 4 ⟨937, 939, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_123 :
    m9t10_03_evBoxOk 4 ⟨939, 941, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_124 :
    m9t10_03_evBoxOk 4 ⟨941, 943, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_125 :
    m9t10_03_evBoxOk 4 ⟨943, 945, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_126 :
    m9t10_03_evBoxOk 4 ⟨945, 947, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_127 :
    m9t10_03_evBoxOk 4 ⟨947, 949, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_128 :
    m9t10_03_evBoxOk 4 ⟨949, 951, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_129 :
    m9t10_03_evBoxOk 4 ⟨951, 953, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_130 :
    m9t10_03_evBoxOk 4 ⟨953, 955, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_131 :
    m9t10_03_evBoxOk 4 ⟨955, 957, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_132 :
    m9t10_03_evBoxOk 4 ⟨957, 959, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_133 :
    m9t10_03_evBoxOk 4 ⟨959, 961, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_134 :
    m9t10_03_evBoxOk 4 ⟨961, 963, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_135 :
    m9t10_03_evBoxOk 4 ⟨963, 965, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_136 :
    m9t10_03_evBoxOk 4 ⟨965, 967, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_137 :
    m9t10_03_evBoxOk 4 ⟨967, 969, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_138 :
    m9t10_03_evBoxOk 4 ⟨969, 971, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_139 :
    m9t10_03_evBoxOk 4 ⟨971, 973, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_140 :
    m9t10_03_evBoxOk 4 ⟨973, 975, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_141 :
    m9t10_03_evBoxOk 4 ⟨975, 977, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_142 :
    m9t10_03_evBoxOk 4 ⟨977, 979, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_143 :
    m9t10_03_evBoxOk 4 ⟨979, 981, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_144 :
    m9t10_03_evBoxOk 4 ⟨981, 983, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_145 :
    m9t10_03_evBoxOk 4 ⟨983, 985, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_146 :
    m9t10_03_evBoxOk 4 ⟨985, 987, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_147 :
    m9t10_03_evBoxOk 4 ⟨987, 989, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_148 :
    m9t10_03_evBoxOk 4 ⟨989, 991, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_149 :
    m9t10_03_evBoxOk 4 ⟨991, 993, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_150 :
    m9t10_03_evBoxOk 4 ⟨993, 995, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_151 :
    m9t10_03_evBoxOk 4 ⟨995, 997, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_152 :
    m9t10_03_evBoxOk 4 ⟨997, 999, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_153 :
    m9t10_03_evBoxOk 4 ⟨999, 1001, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_154 :
    m9t10_03_evBoxOk 4 ⟨1001, 1003, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_155 :
    m9t10_03_evBoxOk 4 ⟨1003, 1005, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_156 :
    m9t10_03_evBoxOk 4 ⟨1005, 1007, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_157 :
    m9t10_03_evBoxOk 4 ⟨1007, 1009, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_158 :
    m9t10_03_evBoxOk 4 ⟨1009, 1011, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_159 :
    m9t10_03_evBoxOk 4 ⟨1011, 1013, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_160 :
    m9t10_03_evBoxOk 4 ⟨1013, 1015, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_161 :
    m9t10_03_evBoxOk 4 ⟨1015, 1017, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_162 :
    m9t10_03_evBoxOk 4 ⟨1017, 1019, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_163 :
    m9t10_03_evBoxOk 4 ⟨1019, 1021, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_164 :
    m9t10_03_evBoxOk 4 ⟨1021, 1023, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_165 :
    m9t10_03_evBoxOk 4 ⟨1023, 1025, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_166 :
    m9t10_03_evBoxOk 4 ⟨1025, 1027, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_167 :
    m9t10_03_evBoxOk 4 ⟨1027, 1029, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_168 :
    m9t10_03_evBoxOk 4 ⟨1029, 1031, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_169 :
    m9t10_03_evBoxOk 4 ⟨1031, 1033, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_170 :
    m9t10_03_evBoxOk 4 ⟨1033, 1035, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_171 :
    m9t10_03_evBoxOk 4 ⟨1035, 1037, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_172 :
    m9t10_03_evBoxOk 4 ⟨1037, 1039, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_173 :
    m9t10_03_evBoxOk 4 ⟨1039, 1041, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_174 :
    m9t10_03_evBoxOk 4 ⟨1041, 1043, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_175 :
    m9t10_03_evBoxOk 4 ⟨1043, 1045, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_176 :
    m9t10_03_evBoxOk 4 ⟨1045, 1047, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_177 :
    m9t10_03_evBoxOk 4 ⟨1047, 1049, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_178 :
    m9t10_03_evBoxOk 4 ⟨1049, 1051, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_179 :
    m9t10_03_evBoxOk 4 ⟨1051, 1053, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_180 :
    m9t10_03_evBoxOk 4 ⟨1053, 1055, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_181 :
    m9t10_03_evBoxOk 4 ⟨1055, 1057, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_182 :
    m9t10_03_evBoxOk 4 ⟨1057, 1059, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_183 :
    m9t10_03_evBoxOk 4 ⟨1059, 1061, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_184 :
    m9t10_03_evBoxOk 4 ⟨1061, 1065, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_185 :
    m9t10_03_evBoxOk 4 ⟨1065, 1069, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_186 :
    m9t10_03_evBoxOk 4 ⟨1069, 1073, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_187 :
    m9t10_03_evBoxOk 4 ⟨1073, 1077, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_188 :
    m9t10_03_evBoxOk 4 ⟨1077, 1081, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_189 :
    m9t10_03_evBoxOk 4 ⟨1081, 1085, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_190 :
    m9t10_03_evBoxOk 4 ⟨1085, 1089, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_191 :
    m9t10_03_evBoxOk 4 ⟨1089, 1093, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_192 :
    m9t10_03_evBoxOk 4 ⟨1093, 1097, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_193 :
    m9t10_03_evBoxOk 4 ⟨1097, 1101, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_194 :
    m9t10_03_evBoxOk 4 ⟨1101, 1105, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_195 :
    m9t10_03_evBoxOk 4 ⟨1105, 1109, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_196 :
    m9t10_03_evBoxOk 4 ⟨1109, 1113, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_197 :
    m9t10_03_evBoxOk 4 ⟨1113, 1117, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_198 :
    m9t10_03_evBoxOk 4 ⟨1117, 1121, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_199 :
    m9t10_03_evBoxOk 4 ⟨1121, 1125, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_200 :
    m9t10_03_evBoxOk 4 ⟨1125, 1129, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_201 :
    m9t10_03_evBoxOk 4 ⟨1129, 1133, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_202 :
    m9t10_03_evBoxOk 4 ⟨1133, 1137, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_203 :
    m9t10_03_evBoxOk 4 ⟨1137, 1141, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_204 :
    m9t10_03_evBoxOk 4 ⟨1141, 1145, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_205 :
    m9t10_03_evBoxOk 4 ⟨1145, 1149, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_206 :
    m9t10_03_evBoxOk 4 ⟨1149, 1153, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_207 :
    m9t10_03_evBoxOk 4 ⟨1153, 1157, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_208 :
    m9t10_03_evBoxOk 4 ⟨1157, 1161, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_209 :
    m9t10_03_evBoxOk 4 ⟨1161, 1165, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_210 :
    m9t10_03_evBoxOk 4 ⟨1165, 1169, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_211 :
    m9t10_03_evBoxOk 4 ⟨1169, 1173, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_212 :
    m9t10_03_evBoxOk 4 ⟨1173, 1177, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_213 :
    m9t10_03_evBoxOk 4 ⟨1177, 1181, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_214 :
    m9t10_03_evBoxOk 4 ⟨1181, 1185, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_215 :
    m9t10_03_evBoxOk 4 ⟨1185, 1189, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_216 :
    m9t10_03_evBoxOk 4 ⟨1189, 1193, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_217 :
    m9t10_03_evBoxOk 4 ⟨1193, 1197, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_218 :
    m9t10_03_evBoxOk 4 ⟨1197, 1201, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_219 :
    m9t10_03_evBoxOk 4 ⟨1201, 1205, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_220 :
    m9t10_03_evBoxOk 4 ⟨1205, 1209, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_221 :
    m9t10_03_evBoxOk 4 ⟨1209, 1213, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_222 :
    m9t10_03_evBoxOk 4 ⟨1213, 1217, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_223 :
    m9t10_03_evBoxOk 4 ⟨1217, 1221, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_224 :
    m9t10_03_evBoxOk 4 ⟨1221, 1225, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_225 :
    m9t10_03_evBoxOk 4 ⟨1225, 1229, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_226 :
    m9t10_03_evBoxOk 4 ⟨1229, 1233, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_227 :
    m9t10_03_evBoxOk 4 ⟨1233, 1237, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_228 :
    m9t10_03_evBoxOk 4 ⟨1237, 1241, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_229 :
    m9t10_03_evBoxOk 4 ⟨1241, 1245, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_230 :
    m9t10_03_evBoxOk 4 ⟨1245, 1249, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_231 :
    m9t10_03_evBoxOk 4 ⟨1249, 1253, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_232 :
    m9t10_03_evBoxOk 4 ⟨1253, 1257, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_233 :
    m9t10_03_evBoxOk 4 ⟨1257, 1261, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_234 :
    m9t10_03_evBoxOk 4 ⟨1261, 1265, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_235 :
    m9t10_03_evBoxOk 4 ⟨1265, 1269, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_236 :
    m9t10_03_evBoxOk 4 ⟨1269, 1273, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_237 :
    m9t10_03_evBoxOk 4 ⟨1273, 1277, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_238 :
    m9t10_03_evBoxOk 4 ⟨1277, 1281, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_239 :
    m9t10_03_evBoxOk 4 ⟨1281, 1285, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_240 :
    m9t10_03_evBoxOk 4 ⟨1285, 1289, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_241 :
    m9t10_03_evBoxOk 4 ⟨1289, 1293, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_242 :
    m9t10_03_evBoxOk 4 ⟨1293, 1297, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_243 :
    m9t10_03_evBoxOk 4 ⟨1297, 1301, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_244 :
    m9t10_03_evBoxOk 4 ⟨1301, 1305, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_245 :
    m9t10_03_evBoxOk 4 ⟨1305, 1309, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_246 :
    m9t10_03_evBoxOk 4 ⟨1309, 1313, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_247 :
    m9t10_03_evBoxOk 4 ⟨1313, 1317, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_248 :
    m9t10_03_evBoxOk 4 ⟨1317, 1321, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_249 :
    m9t10_03_evBoxOk 4 ⟨1321, 1325, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_250 :
    m9t10_03_evBoxOk 4 ⟨1325, 1329, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_251 :
    m9t10_03_evBoxOk 4 ⟨1329, 1333, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_252 :
    m9t10_03_evBoxOk 4 ⟨1333, 1337, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_253 :
    m9t10_03_evBoxOk 4 ⟨1337, 1341, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_254 :
    m9t10_03_evBoxOk 4 ⟨1341, 1345, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_255 :
    m9t10_03_evBoxOk 4 ⟨1345, 1349, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_256 :
    m9t10_03_evBoxOk 4 ⟨1349, 1353, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_257 :
    m9t10_03_evBoxOk 4 ⟨1353, 1357, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_258 :
    m9t10_03_evBoxOk 4 ⟨1357, 1361, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_259 :
    m9t10_03_evBoxOk 4 ⟨1361, 1365, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_260 :
    m9t10_03_evBoxOk 4 ⟨1365, 1369, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_261 :
    m9t10_03_evBoxOk 4 ⟨1369, 1373, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_262 :
    m9t10_03_evBoxOk 4 ⟨1373, 1377, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_263 :
    m9t10_03_evBoxOk 4 ⟨1377, 1381, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_264 :
    m9t10_03_evBoxOk 4 ⟨1381, 1385, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_265 :
    m9t10_03_evBoxOk 4 ⟨1385, 1389, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_266 :
    m9t10_03_evBoxOk 4 ⟨1389, 1393, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_267 :
    m9t10_03_evBoxOk 4 ⟨1393, 1397, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_268 :
    m9t10_03_evBoxOk 4 ⟨1397, 1401, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_269 :
    m9t10_03_evBoxOk 4 ⟨1401, 1405, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_270 :
    m9t10_03_evBoxOk 4 ⟨1405, 1409, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_271 :
    m9t10_03_evBoxOk 4 ⟨1409, 1413, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_272 :
    m9t10_03_evBoxOk 4 ⟨1413, 1417, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_273 :
    m9t10_03_evBoxOk 4 ⟨1417, 1421, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_274 :
    m9t10_03_evBoxOk 4 ⟨1421, 1425, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_275 :
    m9t10_03_evBoxOk 4 ⟨1425, 1429, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_276 :
    m9t10_03_evBoxOk 4 ⟨1429, 1433, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_277 :
    m9t10_03_evBoxOk 4 ⟨1433, 1437, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_278 :
    m9t10_03_evBoxOk 4 ⟨1437, 1441, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_279 :
    m9t10_03_evBoxOk 4 ⟨1441, 1445, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_280 :
    m9t10_03_evBoxOk 4 ⟨1445, 1453, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_281 :
    m9t10_03_evBoxOk 4 ⟨1453, 1461, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_282 :
    m9t10_03_evBoxOk 4 ⟨1461, 1469, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_283 :
    m9t10_03_evBoxOk 4 ⟨1469, 1477, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_284 :
    m9t10_03_evBoxOk 4 ⟨1477, 1485, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_285 :
    m9t10_03_evBoxOk 4 ⟨1485, 1493, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_286 :
    m9t10_03_evBoxOk 4 ⟨1493, 1501, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_287 :
    m9t10_03_evBoxOk 4 ⟨1501, 1509, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_288 :
    m9t10_03_evBoxOk 4 ⟨1509, 1517, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_289 :
    m9t10_03_evBoxOk 4 ⟨1517, 1525, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_290 :
    m9t10_03_evBoxOk 4 ⟨1525, 1533, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_291 :
    m9t10_03_evBoxOk 4 ⟨1533, 1541, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_292 :
    m9t10_03_evBoxOk 4 ⟨1541, 1549, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_293 :
    m9t10_03_evBoxOk 4 ⟨1549, 1557, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_294 :
    m9t10_03_evBoxOk 4 ⟨1557, 1565, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_295 :
    m9t10_03_evBoxOk 4 ⟨1565, 1573, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_296 :
    m9t10_03_evBoxOk 4 ⟨1573, 1581, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_297 :
    m9t10_03_evBoxOk 4 ⟨1581, 1597, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_298 :
    m9t10_03_evBoxOk 4 ⟨1597, 1613, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_299 :
    m9t10_03_evBoxOk 4 ⟨1613, 1629, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_300 :
    m9t10_03_evBoxOk 4 ⟨1629, 1645, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_301 :
    m9t10_03_evBoxOk 4 ⟨1645, 1661, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_302 :
    m9t10_03_evBoxOk 4 ⟨1661, 1677, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_303 :
    m9t10_03_evBoxOk 4 ⟨1677, 1693, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_304 :
    m9t10_03_evBoxOk 4 ⟨1693, 1709, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_305 :
    m9t10_03_evBoxOk 4 ⟨1709, 1725, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_306 :
    m9t10_03_evBoxOk 4 ⟨1725, 1741, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_307 :
    m9t10_03_evBoxOk 4 ⟨1741, 1757, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_308 :
    m9t10_03_evBoxOk 4 ⟨1757, 1773, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_309 :
    m9t10_03_evBoxOk 4 ⟨1773, 1789, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_310 :
    m9t10_03_evBoxOk 4 ⟨1789, 1805, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_311 :
    m9t10_03_evBoxOk 4 ⟨1805, 1821, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_312 :
    m9t10_03_evBoxOk 4 ⟨1821, 1837, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_313 :
    m9t10_03_evBoxOk 4 ⟨1837, 1869, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_314 :
    m9t10_03_evBoxOk 4 ⟨1869, 1901, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_315 :
    m9t10_03_evBoxOk 4 ⟨1901, 1933, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_316 :
    m9t10_03_evBoxOk 4 ⟨1933, 1965, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_317 :
    m9t10_03_evBoxOk 4 ⟨1965, 1997, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_318 :
    m9t10_03_evBoxOk 4 ⟨1997, 2029, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_319 :
    m9t10_03_evBoxOk 4 ⟨2029, 2061, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_320 :
    m9t10_03_evBoxOk 4 ⟨2061, 2093, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_321 :
    m9t10_03_evBoxOk 4 ⟨2093, 2125, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_322 :
    m9t10_03_evBoxOk 4 ⟨2125, 2157, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_323 :
    m9t10_03_evBoxOk 4 ⟨2157, 2189, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_324 :
    m9t10_03_evBoxOk 4 ⟨2189, 2221, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_325 :
    m9t10_03_evBoxOk 4 ⟨2221, 2253, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_326 :
    m9t10_03_evBoxOk 4 ⟨2253, 2285, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_327 :
    m9t10_03_evBoxOk 4 ⟨2285, 2317, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_328 :
    m9t10_03_evBoxOk 4 ⟨2317, 2349, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_329 :
    m9t10_03_evBoxOk 4 ⟨2349, 2381, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_330 :
    m9t10_03_evBoxOk 4 ⟨2381, 2445, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_331 :
    m9t10_03_evBoxOk 4 ⟨2445, 2509, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_332 :
    m9t10_03_evBoxOk 4 ⟨2509, 2573, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_333 :
    m9t10_03_evBoxOk 4 ⟨2573, 2637, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_334 :
    m9t10_03_evBoxOk 4 ⟨2637, 2701, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_335 :
    m9t10_03_evBoxOk 4 ⟨2701, 2765, 128, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_336 :
    m9t10_03_evBoxOk 4 ⟨2765, 2829, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_337 :
    m9t10_03_evBoxOk 4 ⟨2829, 2893, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_338 :
    m9t10_03_evBoxOk 4 ⟨2893, 2957, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_339 :
    m9t10_03_evBoxOk 4 ⟨2957, 3021, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_340 :
    m9t10_03_evBoxOk 4 ⟨3021, 3085, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_341 :
    m9t10_03_evBoxOk 4 ⟨3085, 3149, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_342 :
    m9t10_03_evBoxOk 4 ⟨3149, 3213, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_343 :
    m9t10_03_evBoxOk 4 ⟨3213, 3277, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_344 :
    m9t10_03_evBoxOk 4 ⟨3277, 3341, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_345 :
    m9t10_03_evBoxOk 4 ⟨3341, 3405, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_346 :
    m9t10_03_evBoxOk 4 ⟨3405, 3469, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_347 :
    m9t10_03_evBoxOk 4 ⟨3469, 3533, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_348 :
    m9t10_03_evBoxOk 4 ⟨3533, 3661, 128, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_349 :
    m9t10_03_evBoxOk 4 ⟨3661, 3789, 128, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_350 :
    m9t10_03_evBoxOk 4 ⟨3789, 3917, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_351 :
    m9t10_03_evBoxOk 4 ⟨3917, 4045, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_352 :
    m9t10_03_evBoxOk 4 ⟨4045, 4173, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_353 :
    m9t10_03_evBoxOk 4 ⟨4173, 4301, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_354 :
    m9t10_03_evBoxOk 4 ⟨4301, 4429, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_355 :
    m9t10_03_evBoxOk 4 ⟨4429, 4557, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_356 :
    m9t10_03_evBoxOk 4 ⟨4557, 4685, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_357 :
    m9t10_03_evBoxOk 4 ⟨4685, 4813, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_358 :
    m9t10_03_evBoxOk 4 ⟨4813, 4941, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_359 :
    m9t10_03_evBoxOk 4 ⟨4941, 5069, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_360 :
    m9t10_03_evBoxOk 4 ⟨5069, 5197, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_361 :
    m9t10_03_evBoxOk 4 ⟨5197, 5325, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_362 :
    m9t10_03_evBoxOk 4 ⟨5325, 5453, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_363 :
    m9t10_03_evBoxOk 4 ⟨5453, 5581, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_364 :
    m9t10_03_evBoxOk 4 ⟨5581, 5709, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_365 :
    m9t10_03_evBoxOk 4 ⟨5709, 5837, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_366 :
    m9t10_03_evBoxOk 4 ⟨5837, 5965, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_367 :
    m9t10_03_evBoxOk 4 ⟨5965, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t10_03_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_03_m11 m9t10_03_m12 m9t10_03_m22
      m9t10_03_m11Col m9t10_03_m12Col m9t10_03_m22Col
      m9t10_03_hsI m9t10_03_hσI m9t10_03_heI
      4 48 1
      421 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_03_m11 m9t10_03_m12 m9t10_03_m22
      m9t10_03_m11Col m9t10_03_m12Col m9t10_03_m22Col
      m9t10_03_hsI m9t10_03_hσI m9t10_03_heI
      4 48 1
      5 1 (m9t10_03_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_59 <|
  hr
private theorem m9t10_03_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_03_m11 m9t10_03_m12 m9t10_03_m22
      m9t10_03_m11Col m9t10_03_m12Col m9t10_03_m22Col
      m9t10_03_hsI m9t10_03_hσI m9t10_03_heI
      4 48 1
      933 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_03_m11 m9t10_03_m12 m9t10_03_m22
      m9t10_03_m11Col m9t10_03_m12Col m9t10_03_m22Col
      m9t10_03_hsI m9t10_03_hσI m9t10_03_heI
      4 48 1
      421 64 (m9t10_03_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_119 <|
  hr
private theorem m9t10_03_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_03_m11 m9t10_03_m12 m9t10_03_m22
      m9t10_03_m11Col m9t10_03_m12Col m9t10_03_m22Col
      m9t10_03_hsI m9t10_03_hσI m9t10_03_heI
      4 48 1
      1053 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_03_m11 m9t10_03_m12 m9t10_03_m22
      m9t10_03_m11Col m9t10_03_m12Col m9t10_03_m22Col
      m9t10_03_hsI m9t10_03_hσI m9t10_03_heI
      4 48 1
      933 128 (m9t10_03_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_179 <|
  hr
private theorem m9t10_03_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_03_m11 m9t10_03_m12 m9t10_03_m22
      m9t10_03_m11Col m9t10_03_m12Col m9t10_03_m22Col
      m9t10_03_hsI m9t10_03_hσI m9t10_03_heI
      4 48 1
      1285 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_03_m11 m9t10_03_m12 m9t10_03_m22
      m9t10_03_m11Col m9t10_03_m12Col m9t10_03_m22Col
      m9t10_03_hsI m9t10_03_hσI m9t10_03_heI
      4 48 1
      1053 128 (m9t10_03_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_239 <|
  hr
private theorem m9t10_03_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_03_m11 m9t10_03_m12 m9t10_03_m22
      m9t10_03_m11Col m9t10_03_m12Col m9t10_03_m22Col
      m9t10_03_hsI m9t10_03_hσI m9t10_03_heI
      4 48 1
      1629 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_03_m11 m9t10_03_m12 m9t10_03_m22
      m9t10_03_m11Col m9t10_03_m12Col m9t10_03_m22Col
      m9t10_03_hsI m9t10_03_hσI m9t10_03_heI
      4 48 1
      1285 128 (m9t10_03_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_299 <|
  hr
private theorem m9t10_03_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_03_m11 m9t10_03_m12 m9t10_03_m22
      m9t10_03_m11Col m9t10_03_m12Col m9t10_03_m22Col
      m9t10_03_hsI m9t10_03_hσI m9t10_03_heI
      4 48 1
      5069 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_03_m11 m9t10_03_m12 m9t10_03_m22
      m9t10_03_m11Col m9t10_03_m12Col m9t10_03_m22Col
      m9t10_03_hsI m9t10_03_hσI m9t10_03_heI
      4 48 1
      1629 128 (m9t10_03_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_359 <|
  hr
private theorem m9t10_03_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_03_m11 m9t10_03_m12 m9t10_03_m22
      m9t10_03_m11Col m9t10_03_m12Col m9t10_03_m22Col
      m9t10_03_hsI m9t10_03_hσI m9t10_03_heI
      4 48 1
      5069 128 m9t10_03_ev4_boxes_c6 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_03_ev4_367 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t10_03_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_03_m11 m9t10_03_m12 m9t10_03_m22
      m9t10_03_m11Col m9t10_03_m12Col m9t10_03_m22Col
      m9t10_03_hsI m9t10_03_hσI m9t10_03_heI
      4 48 1
      5 1 m9t10_03_ev4_boxes = true :=
  m9t10_03_ev4_ok_s0 <|
  m9t10_03_ev4_ok_s1 <|
  m9t10_03_ev4_ok_s2 <|
  m9t10_03_ev4_ok_s3 <|
  m9t10_03_ev4_ok_s4 <|
  m9t10_03_ev4_ok_s5 <|
  m9t10_03_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
