/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP123Core

/-!
# Parent Odd Continuum Chunk 4 for `[103/200,129/250]x[2201/1600,4407/3200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp123_od4_s0_0 :
    pcp123_odBoxOk 4
      ⟨80, 81, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_1 :
    pcp123_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_2 :
    pcp123_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_3 :
    pcp123_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_4 :
    pcp123_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_5 :
    pcp123_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_6 :
    pcp123_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_7 :
    pcp123_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_8 :
    pcp123_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_9 :
    pcp123_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_10 :
    pcp123_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_11 :
    pcp123_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_12 :
    pcp123_odBoxOk 4
      ⟨184, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_13 :
    pcp123_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_14 :
    pcp123_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_15 :
    pcp123_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_16 :
    pcp123_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_17 :
    pcp123_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_18 :
    pcp123_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_19 :
    pcp123_odBoxOk 4
      ⟨191, 192, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_20 :
    pcp123_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_21 :
    pcp123_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_22 :
    pcp123_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_23 :
    pcp123_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_24 :
    pcp123_odBoxOk 4
      ⟨388, 389, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_25 :
    pcp123_odBoxOk 4
      ⟨389, 390, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_26 :
    pcp123_odBoxOk 4
      ⟨780, 781, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_27 :
    pcp123_odBoxOk 4
      ⟨781, 782, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_28 :
    pcp123_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_29 :
    pcp123_odBoxOk 4
      ⟨783, 784, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_30 :
    pcp123_odBoxOk 4
      ⟨392, 393, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_31 :
    pcp123_odBoxOk 4
      ⟨393, 394, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_32 :
    pcp123_odBoxOk 4
      ⟨394, 395, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_33 :
    pcp123_odBoxOk 4
      ⟨395, 396, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_34 :
    pcp123_odBoxOk 4
      ⟨396, 397, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_35 :
    pcp123_odBoxOk 4
      ⟨397, 398, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_36 :
    pcp123_odBoxOk 4
      ⟨199, 200, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_37 :
    pcp123_odBoxOk 4
      ⟨200, 201, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_38 :
    pcp123_odBoxOk 4
      ⟨201, 202, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_39 :
    pcp123_odBoxOk 4
      ⟨202, 203, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_40 :
    pcp123_odBoxOk 4
      ⟨203, 204, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_41 :
    pcp123_odBoxOk 4
      ⟨204, 205, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_42 :
    pcp123_odBoxOk 4
      ⟨205, 207, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_43 :
    pcp123_odBoxOk 4
      ⟨207, 209, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_44 :
    pcp123_odBoxOk 4
      ⟨209, 211, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_45 :
    pcp123_odBoxOk 4
      ⟨211, 213, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_46 :
    pcp123_odBoxOk 4
      ⟨213, 215, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_47 :
    pcp123_odBoxOk 4
      ⟨215, 217, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_48 :
    pcp123_odBoxOk 4
      ⟨217, 219, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_49 :
    pcp123_odBoxOk 4
      ⟨219, 221, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_50 :
    pcp123_odBoxOk 4
      ⟨221, 223, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_51 :
    pcp123_odBoxOk 4
      ⟨223, 225, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_52 :
    pcp123_odBoxOk 4
      ⟨225, 227, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_53 :
    pcp123_odBoxOk 4
      ⟨227, 229, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_54 :
    pcp123_odBoxOk 4
      ⟨229, 231, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_55 :
    pcp123_odBoxOk 4
      ⟨231, 235, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_56 :
    pcp123_odBoxOk 4
      ⟨235, 239, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_57 :
    pcp123_odBoxOk 4
      ⟨239, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_58 :
    pcp123_odBoxOk 4
      ⟨243, 247, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_59 :
    pcp123_odBoxOk 4
      ⟨247, 251, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_60 :
    pcp123_odBoxOk 4
      ⟨251, 255, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_61 :
    pcp123_odBoxOk 4
      ⟨255, 259, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_62 :
    pcp123_odBoxOk 4
      ⟨259, 263, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_63 :
    pcp123_odBoxOk 4
      ⟨263, 267, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_64 :
    pcp123_odBoxOk 4
      ⟨267, 271, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_65 :
    pcp123_odBoxOk 4
      ⟨271, 275, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_66 :
    pcp123_odBoxOk 4
      ⟨275, 279, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_67 :
    pcp123_odBoxOk 4
      ⟨279, 283, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_68 :
    pcp123_odBoxOk 4
      ⟨283, 287, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_69 :
    pcp123_odBoxOk 4
      ⟨287, 291, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_70 :
    pcp123_odBoxOk 4
      ⟨291, 295, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_71 :
    pcp123_odBoxOk 4
      ⟨295, 299, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_72 :
    pcp123_odBoxOk 4
      ⟨299, 303, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_73 :
    pcp123_odBoxOk 4
      ⟨303, 305, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_74 :
    pcp123_odBoxOk 4
      ⟨305, 307, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_75 :
    pcp123_odBoxOk 4
      ⟨307, 309, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_76 :
    pcp123_odBoxOk 4
      ⟨309, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_77 :
    pcp123_odBoxOk 4
      ⟨311, 313, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_78 :
    pcp123_odBoxOk 4
      ⟨313, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_79 :
    pcp123_odBoxOk 4
      ⟨315, 317, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_80 :
    pcp123_odBoxOk 4
      ⟨317, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_81 :
    pcp123_odBoxOk 4
      ⟨319, 321, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_82 :
    pcp123_odBoxOk 4
      ⟨321, 323, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_83 :
    pcp123_odBoxOk 4
      ⟨323, 325, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_84 :
    pcp123_odBoxOk 4
      ⟨325, 327, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_85 :
    pcp123_odBoxOk 4
      ⟨327, 329, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_86 :
    pcp123_odBoxOk 4
      ⟨329, 331, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_87 :
    pcp123_odBoxOk 4
      ⟨331, 333, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_88 :
    pcp123_odBoxOk 4
      ⟨333, 335, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_89 :
    pcp123_odBoxOk 4
      ⟨335, 337, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_90 :
    pcp123_odBoxOk 4
      ⟨337, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_91 :
    pcp123_odBoxOk 4
      ⟨339, 341, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_92 :
    pcp123_odBoxOk 4
      ⟨341, 343, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_93 :
    pcp123_odBoxOk 4
      ⟨343, 345, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_94 :
    pcp123_odBoxOk 4
      ⟨345, 347, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_95 :
    pcp123_odBoxOk 4
      ⟨347, 349, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_96 :
    pcp123_odBoxOk 4
      ⟨349, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_97 :
    pcp123_odBoxOk 4
      ⟨351, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_98 :
    pcp123_odBoxOk 4
      ⟨353, 355, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_99 :
    pcp123_odBoxOk 4
      ⟨355, 357, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_100 :
    pcp123_odBoxOk 4
      ⟨357, 359, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_101 :
    pcp123_odBoxOk 4
      ⟨359, 363, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_102 :
    pcp123_odBoxOk 4
      ⟨363, 367, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_103 :
    pcp123_odBoxOk 4
      ⟨367, 371, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_104 :
    pcp123_odBoxOk 4
      ⟨371, 375, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_105 :
    pcp123_odBoxOk 4
      ⟨375, 379, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_106 :
    pcp123_odBoxOk 4
      ⟨379, 383, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_107 :
    pcp123_odBoxOk 4
      ⟨383, 387, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_108 :
    pcp123_odBoxOk 4
      ⟨387, 391, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_109 :
    pcp123_odBoxOk 4
      ⟨391, 395, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_110 :
    pcp123_odBoxOk 4
      ⟨395, 399, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_111 :
    pcp123_odBoxOk 4
      ⟨399, 403, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_112 :
    pcp123_odBoxOk 4
      ⟨403, 407, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_113 :
    pcp123_odBoxOk 4
      ⟨407, 411, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_114 :
    pcp123_odBoxOk 4
      ⟨411, 415, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_115 :
    pcp123_odBoxOk 4
      ⟨415, 423, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_116 :
    pcp123_odBoxOk 4
      ⟨423, 431, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_117 :
    pcp123_odBoxOk 4
      ⟨431, 439, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_118 :
    pcp123_odBoxOk 4
      ⟨439, 447, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_119 :
    pcp123_odBoxOk 4
      ⟨447, 455, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_120 :
    pcp123_odBoxOk 4
      ⟨455, 463, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_121 :
    pcp123_odBoxOk 4
      ⟨463, 471, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_122 :
    pcp123_odBoxOk 4
      ⟨471, 479, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_123 :
    pcp123_odBoxOk 4
      ⟨479, 487, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_124 :
    pcp123_odBoxOk 4
      ⟨487, 495, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_125 :
    pcp123_odBoxOk 4
      ⟨495, 503, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_126 :
    pcp123_odBoxOk 4
      ⟨503, 511, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_127 :
    pcp123_odBoxOk 4
      ⟨511, 519, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_128 :
    pcp123_odBoxOk 4
      ⟨519, 527, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_129 :
    pcp123_odBoxOk 4
      ⟨527, 535, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_130 :
    pcp123_odBoxOk 4
      ⟨535, 551, 32, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_131 :
    pcp123_odBoxOk 4
      ⟨551, 567, 32, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_132 :
    pcp123_odBoxOk 4
      ⟨567, 583, 32, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_133 :
    pcp123_odBoxOk 4
      ⟨583, 599, 32, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_134 :
    pcp123_odBoxOk 4
      ⟨599, 615, 32, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_135 :
    pcp123_odBoxOk 4
      ⟨615, 631, 32, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_136 :
    pcp123_odBoxOk 4
      ⟨631, 647, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_137 :
    pcp123_odBoxOk 4
      ⟨647, 663, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_138 :
    pcp123_odBoxOk 4
      ⟨663, 679, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_139 :
    pcp123_odBoxOk 4
      ⟨679, 695, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_140 :
    pcp123_odBoxOk 4
      ⟨695, 711, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_141 :
    pcp123_odBoxOk 4
      ⟨711, 727, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_142 :
    pcp123_odBoxOk 4
      ⟨727, 743, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_143 :
    pcp123_odBoxOk 4
      ⟨743, 759, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_144 :
    pcp123_odBoxOk 4
      ⟨759, 775, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_145 :
    pcp123_odBoxOk 4
      ⟨775, 791, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_146 :
    pcp123_odBoxOk 4
      ⟨791, 823, 32, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_147 :
    pcp123_odBoxOk 4
      ⟨823, 855, 32, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_148 :
    pcp123_odBoxOk 4
      ⟨855, 887, 32, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_149 :
    pcp123_odBoxOk 4
      ⟨887, 919, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_150 :
    pcp123_odBoxOk 4
      ⟨919, 951, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_151 :
    pcp123_odBoxOk 4
      ⟨951, 983, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_152 :
    pcp123_odBoxOk 4
      ⟨983, 1015, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_153 :
    pcp123_odBoxOk 4
      ⟨1015, 1047, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_154 :
    pcp123_odBoxOk 4
      ⟨1047, 1079, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_155 :
    pcp123_odBoxOk 4
      ⟨1079, 1111, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_156 :
    pcp123_odBoxOk 4
      ⟨1111, 1143, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_157 :
    pcp123_odBoxOk 4
      ⟨1143, 1175, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_158 :
    pcp123_odBoxOk 4
      ⟨1175, 1207, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_159 :
    pcp123_odBoxOk 4
      ⟨1207, 1239, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_160 :
    pcp123_odBoxOk 4
      ⟨1239, 1271, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_161 :
    pcp123_odBoxOk 4
      ⟨1271, 1303, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_162 :
    pcp123_odBoxOk 4
      ⟨1303, 1367, 32, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_163 :
    pcp123_odBoxOk 4
      ⟨1367, 1431, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_164 :
    pcp123_odBoxOk 4
      ⟨2862, 2967, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od4_s0_165 :
    pcp123_odBoxOk 4
      ⟨2967, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp123_od4_s0_boxes_c0 : List OddFastBox :=
  [⟨80, 81, 16, 43, 12, 1, true⟩, ⟨81, 82, 16, 43, 10, 1, true⟩, ⟨82, 83, 16, 43, 9, 1, true⟩,
   ⟨83, 84, 16, 43, 9, 1, true⟩, ⟨84, 85, 16, 43, 9, 1, true⟩, ⟨85, 86, 16, 43, 9, 1, true⟩,
   ⟨86, 87, 16, 43, 9, 1, true⟩, ⟨87, 88, 16, 43, 9, 1, true⟩, ⟨88, 89, 16, 43, 10, 1, false⟩,
   ⟨89, 90, 16, 43, 10, 1, false⟩, ⟨90, 91, 16, 43, 11, 1, false⟩, ⟨91, 92, 16, 43, 11, 1, false⟩,
   ⟨184, 185, 32, 43, 9, 1, false⟩, ⟨185, 186, 32, 43, 10, 1, false⟩,
   ⟨186, 187, 32, 43, 10, 1, false⟩, ⟨187, 188, 32, 43, 10, 1, false⟩,
   ⟨188, 189, 32, 43, 11, 1, false⟩, ⟨189, 190, 32, 43, 11, 1, false⟩,
   ⟨190, 191, 32, 43, 11, 1, false⟩, ⟨191, 192, 32, 43, 13, 1, false⟩,
   ⟨384, 385, 64, 42, 11, 1, false⟩, ⟨385, 386, 64, 42, 11, 1, false⟩,
   ⟨386, 387, 64, 42, 12, 1, false⟩, ⟨387, 388, 64, 42, 13, 1, false⟩,
   ⟨388, 389, 64, 42, 13, 1, false⟩, ⟨389, 390, 64, 42, 15, 1, false⟩,
   ⟨780, 781, 128, 42, 13, 1, false⟩, ⟨781, 782, 128, 42, 13, 1, false⟩,
   ⟨782, 783, 128, 42, 13, 1, false⟩, ⟨783, 784, 128, 42, 13, 1, false⟩,
   ⟨392, 393, 64, 42, 15, 1, false⟩, ⟨393, 394, 64, 42, 13, 1, false⟩,
   ⟨394, 395, 64, 42, 12, 1, false⟩, ⟨395, 396, 64, 42, 12, 1, false⟩,
   ⟨396, 397, 64, 42, 11, 1, false⟩, ⟨397, 398, 64, 42, 11, 1, false⟩,
   ⟨199, 200, 32, 42, 13, 1, false⟩, ⟨200, 201, 32, 42, 11, 1, false⟩,
   ⟨201, 202, 32, 42, 11, 1, false⟩, ⟨202, 203, 32, 42, 10, 1, false⟩,
   ⟨203, 204, 32, 42, 10, 1, false⟩, ⟨204, 205, 32, 42, 10, 1, false⟩,
   ⟨205, 207, 32, 42, 13, 1, false⟩, ⟨207, 209, 32, 42, 11, 1, false⟩,
   ⟨209, 211, 32, 42, 10, 1, false⟩, ⟨211, 213, 32, 42, 9, 1, false⟩,
   ⟨213, 215, 32, 42, 9, 1, false⟩, ⟨215, 217, 32, 42, 9, 1, false⟩,
   ⟨217, 219, 32, 42, 9, 1, false⟩, ⟨219, 221, 32, 42, 8, 1, false⟩,
   ⟨221, 223, 32, 42, 8, 1, false⟩, ⟨223, 225, 32, 42, 8, 1, false⟩,
   ⟨225, 227, 32, 41, 8, 1, false⟩, ⟨227, 229, 32, 41, 8, 1, false⟩,
   ⟨229, 231, 32, 41, 8, 1, false⟩, ⟨231, 235, 32, 41, 11, 1, false⟩,
   ⟨235, 239, 32, 41, 9, 1, false⟩, ⟨239, 243, 32, 41, 9, 1, false⟩,
   ⟨243, 247, 32, 41, 9, 1, false⟩, ⟨247, 251, 32, 41, 9, 1, false⟩]
def pcp123_od4_s0_boxes_c1 : List OddFastBox :=
  [⟨251, 255, 32, 41, 8, 1, false⟩, ⟨255, 259, 32, 41, 8, 1, false⟩,
   ⟨259, 263, 32, 40, 8, 1, false⟩, ⟨263, 267, 32, 40, 8, 1, false⟩,
   ⟨267, 271, 32, 40, 8, 1, false⟩, ⟨271, 275, 32, 40, 8, 1, false⟩,
   ⟨275, 279, 32, 40, 8, 1, false⟩, ⟨279, 283, 32, 40, 8, 1, false⟩,
   ⟨283, 287, 32, 40, 8, 1, false⟩, ⟨287, 291, 32, 40, 9, 1, false⟩,
   ⟨291, 295, 32, 39, 9, 1, false⟩, ⟨295, 299, 32, 39, 9, 1, false⟩,
   ⟨299, 303, 32, 39, 9, 1, false⟩, ⟨303, 305, 32, 39, 7, 1, false⟩,
   ⟨305, 307, 32, 39, 7, 1, false⟩, ⟨307, 309, 32, 39, 7, 1, false⟩,
   ⟨309, 311, 32, 39, 7, 1, false⟩, ⟨311, 313, 32, 39, 7, 1, false⟩,
   ⟨313, 315, 32, 39, 7, 1, false⟩, ⟨315, 317, 32, 39, 7, 1, false⟩,
   ⟨317, 319, 32, 39, 7, 1, false⟩, ⟨319, 321, 32, 39, 7, 1, false⟩,
   ⟨321, 323, 32, 38, 7, 1, false⟩, ⟨323, 325, 32, 38, 7, 1, false⟩,
   ⟨325, 327, 32, 38, 7, 1, false⟩, ⟨327, 329, 32, 38, 7, 1, false⟩,
   ⟨329, 331, 32, 38, 7, 1, false⟩, ⟨331, 333, 32, 38, 8, 1, false⟩,
   ⟨333, 335, 32, 38, 8, 1, false⟩, ⟨335, 337, 32, 38, 7, 1, false⟩,
   ⟨337, 339, 32, 38, 7, 1, false⟩, ⟨339, 341, 32, 38, 7, 1, false⟩,
   ⟨341, 343, 32, 38, 7, 1, false⟩, ⟨343, 345, 32, 38, 7, 1, false⟩,
   ⟨345, 347, 32, 38, 7, 1, false⟩, ⟨347, 349, 32, 38, 7, 1, false⟩,
   ⟨349, 351, 32, 38, 7, 1, false⟩, ⟨351, 353, 32, 38, 7, 1, false⟩,
   ⟨353, 355, 32, 37, 7, 1, false⟩, ⟨355, 357, 32, 37, 7, 1, false⟩,
   ⟨357, 359, 32, 37, 7, 1, false⟩, ⟨359, 363, 32, 37, 10, 1, false⟩,
   ⟨363, 367, 32, 37, 9, 1, false⟩, ⟨367, 371, 32, 37, 8, 1, false⟩,
   ⟨371, 375, 32, 37, 7, 1, false⟩, ⟨375, 379, 32, 37, 7, 1, false⟩,
   ⟨379, 383, 32, 37, 7, 1, false⟩, ⟨383, 387, 32, 37, 7, 1, false⟩,
   ⟨387, 391, 32, 36, 7, 1, false⟩, ⟨391, 395, 32, 36, 6, 1, false⟩,
   ⟨395, 399, 32, 36, 6, 1, false⟩, ⟨399, 403, 32, 36, 6, 1, false⟩,
   ⟨403, 407, 32, 36, 6, 1, false⟩, ⟨407, 411, 32, 36, 6, 1, false⟩,
   ⟨411, 415, 32, 36, 5, 1, false⟩, ⟨415, 423, 32, 36, 9, 1, false⟩,
   ⟨423, 431, 32, 35, 7, 1, false⟩, ⟨431, 439, 32, 35, 7, 1, false⟩,
   ⟨439, 447, 32, 35, 6, 1, false⟩, ⟨447, 455, 32, 35, 6, 1, false⟩]
def pcp123_od4_s0_boxes_c2 : List OddFastBox :=
  [⟨455, 463, 32, 34, 6, 1, false⟩, ⟨463, 471, 32, 34, 5, 1, false⟩,
   ⟨471, 479, 32, 34, 5, 1, false⟩, ⟨479, 487, 32, 34, 5, 1, false⟩,
   ⟨487, 495, 32, 33, 5, 1, false⟩, ⟨495, 503, 32, 33, 5, 1, false⟩,
   ⟨503, 511, 32, 33, 5, 1, false⟩, ⟨511, 519, 32, 33, 5, 1, false⟩,
   ⟨519, 527, 32, 32, 5, 1, false⟩, ⟨527, 535, 32, 32, 5, 1, false⟩,
   ⟨535, 551, 32, 32, 7, 1, false⟩, ⟨551, 567, 32, 31, 6, 1, false⟩,
   ⟨567, 583, 32, 31, 6, 1, false⟩, ⟨583, 599, 32, 30, 5, 1, false⟩,
   ⟨599, 615, 32, 30, 5, 1, false⟩, ⟨615, 631, 32, 29, 5, 1, false⟩,
   ⟨631, 647, 32, 29, 6, 0, false⟩, ⟨647, 663, 32, 28, 5, 0, false⟩,
   ⟨663, 679, 32, 28, 5, 0, false⟩, ⟨679, 695, 32, 27, 5, 0, false⟩,
   ⟨695, 711, 32, 27, 5, 0, false⟩, ⟨711, 727, 32, 26, 5, 0, false⟩,
   ⟨727, 743, 32, 26, 5, 0, false⟩, ⟨743, 759, 32, 25, 5, 0, false⟩,
   ⟨759, 775, 32, 25, 5, 0, false⟩, ⟨775, 791, 32, 24, 4, 0, false⟩,
   ⟨791, 823, 32, 24, 7, 1, false⟩, ⟨823, 855, 32, 23, 7, 0, false⟩,
   ⟨855, 887, 32, 22, 6, 0, false⟩, ⟨887, 919, 32, 21, 5, 0, false⟩,
   ⟨919, 951, 32, 20, 5, 0, false⟩, ⟨951, 983, 32, 19, 5, 0, false⟩,
   ⟨983, 1015, 32, 18, 5, 0, false⟩, ⟨1015, 1047, 32, 17, 5, 0, false⟩,
   ⟨1047, 1079, 32, 16, 5, 0, false⟩, ⟨1079, 1111, 32, 15, 5, 0, false⟩,
   ⟨1111, 1143, 32, 14, 4, 0, false⟩, ⟨1143, 1175, 32, 13, 4, 0, false⟩,
   ⟨1175, 1207, 32, 12, 4, 0, false⟩, ⟨1207, 1239, 32, 11, 4, 0, false⟩,
   ⟨1239, 1271, 32, 10, 4, 0, false⟩, ⟨1271, 1303, 32, 9, 4, 0, false⟩,
   ⟨1303, 1367, 32, 8, 7, 1, false⟩, ⟨1367, 1431, 32, 6, 5, 0, false⟩,
   ⟨2862, 2967, 64, 4, 4, 0, false⟩, ⟨2967, 3072, 64, 2, 2, 0, false⟩]
def pcp123_od4_s0_boxes : List OddFastBox :=
  pcp123_od4_s0_boxes_c0 ++ pcp123_od4_s0_boxes_c1 ++ pcp123_od4_s0_boxes_c2
private theorem pcp123_od4_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 4 48 1 3072 64
      251 32 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 4 48 1 3072 64
      80 16 (pcp123_od4_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_59 <|
  hr
private theorem pcp123_od4_s0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 4 48 1 3072 64
      455 32 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 4 48 1 3072 64
      251 32 (pcp123_od4_s0_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_119 <|
  hr
private theorem pcp123_od4_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 4 48 1 3072 64
      455 32 pcp123_od4_s0_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_139 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_140 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_141 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_142 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_143 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_144 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_145 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_146 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_147 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_148 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_149 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_150 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_151 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_152 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_153 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_154 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_155 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_156 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_157 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_158 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_159 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_160 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_161 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_162 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_163 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_164 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od4_s0_165 <|
  checkOddSegFast_nil (by decide)
theorem pcp123_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 4 48 1 3072 64
      80 16 pcp123_od4_s0_boxes = true :=
  pcp123_od4_s0_ok_s0 <|
  pcp123_od4_s0_ok_s1 <|
  pcp123_od4_s0_ok_last

theorem pcp123_od4_s0 :
    OnRect 8240 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 4
        80 16 3072 64) :=
  pcp123_oddSeg 4 80 16 (by decide) 3072 64 (by decide)
    pcp123_od4_s0_boxes rfl pcp123_od4_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
