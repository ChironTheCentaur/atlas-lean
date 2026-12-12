/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAA01Core

/-!
# Mixed Odd Chunk 6 for `[0.515,0.516]x[1.361563,1.363125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9aaa_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aaa_01_od6_0 :
    m9aaa_01_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_1 :
    m9aaa_01_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_2 :
    m9aaa_01_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_3 :
    m9aaa_01_odBoxOk 6
      ⟨115, 116, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_4 :
    m9aaa_01_odBoxOk 6
      ⟨116, 117, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_5 :
    m9aaa_01_odBoxOk 6
      ⟨234, 235, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_6 :
    m9aaa_01_odBoxOk 6
      ⟨235, 236, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_7 :
    m9aaa_01_odBoxOk 6
      ⟨236, 237, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_8 :
    m9aaa_01_odBoxOk 6
      ⟨237, 238, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_9 :
    m9aaa_01_odBoxOk 6
      ⟨238, 239, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_10 :
    m9aaa_01_odBoxOk 6
      ⟨239, 240, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_11 :
    m9aaa_01_odBoxOk 6
      ⟨480, 481, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_12 :
    m9aaa_01_odBoxOk 6
      ⟨481, 482, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_13 :
    m9aaa_01_odBoxOk 6
      ⟨482, 483, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_14 :
    m9aaa_01_odBoxOk 6
      ⟨483, 484, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_15 :
    m9aaa_01_odBoxOk 6
      ⟨484, 485, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_16 :
    m9aaa_01_odBoxOk 6
      ⟨485, 486, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_17 :
    m9aaa_01_odBoxOk 6
      ⟨486, 487, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_18 :
    m9aaa_01_odBoxOk 6
      ⟨487, 488, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_19 :
    m9aaa_01_odBoxOk 6
      ⟨488, 489, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_20 :
    m9aaa_01_odBoxOk 6
      ⟨489, 490, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_21 :
    m9aaa_01_odBoxOk 6
      ⟨490, 491, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_22 :
    m9aaa_01_odBoxOk 6
      ⟨491, 492, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_23 :
    m9aaa_01_odBoxOk 6
      ⟨492, 493, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_24 :
    m9aaa_01_odBoxOk 6
      ⟨493, 494, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_25 :
    m9aaa_01_odBoxOk 6
      ⟨494, 495, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_26 :
    m9aaa_01_odBoxOk 6
      ⟨495, 496, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_27 :
    m9aaa_01_odBoxOk 6
      ⟨248, 249, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_28 :
    m9aaa_01_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_29 :
    m9aaa_01_odBoxOk 6
      ⟨250, 251, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_30 :
    m9aaa_01_odBoxOk 6
      ⟨251, 252, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_31 :
    m9aaa_01_odBoxOk 6
      ⟨252, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_32 :
    m9aaa_01_odBoxOk 6
      ⟨253, 254, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_33 :
    m9aaa_01_odBoxOk 6
      ⟨254, 255, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_34 :
    m9aaa_01_odBoxOk 6
      ⟨255, 256, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_35 :
    m9aaa_01_odBoxOk 6
      ⟨256, 257, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_36 :
    m9aaa_01_odBoxOk 6
      ⟨257, 259, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_37 :
    m9aaa_01_odBoxOk 6
      ⟨259, 261, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_38 :
    m9aaa_01_odBoxOk 6
      ⟨261, 263, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_39 :
    m9aaa_01_odBoxOk 6
      ⟨263, 265, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_40 :
    m9aaa_01_odBoxOk 6
      ⟨265, 267, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_41 :
    m9aaa_01_odBoxOk 6
      ⟨267, 269, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_42 :
    m9aaa_01_odBoxOk 6
      ⟨269, 271, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_43 :
    m9aaa_01_odBoxOk 6
      ⟨271, 273, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_44 :
    m9aaa_01_odBoxOk 6
      ⟨273, 275, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_45 :
    m9aaa_01_odBoxOk 6
      ⟨275, 277, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_46 :
    m9aaa_01_odBoxOk 6
      ⟨277, 279, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_47 :
    m9aaa_01_odBoxOk 6
      ⟨279, 281, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_48 :
    m9aaa_01_odBoxOk 6
      ⟨281, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_49 :
    m9aaa_01_odBoxOk 6
      ⟨283, 285, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_50 :
    m9aaa_01_odBoxOk 6
      ⟨285, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_51 :
    m9aaa_01_odBoxOk 6
      ⟨287, 289, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_52 :
    m9aaa_01_odBoxOk 6
      ⟨289, 291, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_53 :
    m9aaa_01_odBoxOk 6
      ⟨291, 293, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_54 :
    m9aaa_01_odBoxOk 6
      ⟨293, 295, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_55 :
    m9aaa_01_odBoxOk 6
      ⟨295, 297, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_56 :
    m9aaa_01_odBoxOk 6
      ⟨297, 299, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_57 :
    m9aaa_01_odBoxOk 6
      ⟨299, 301, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_58 :
    m9aaa_01_odBoxOk 6
      ⟨301, 303, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_59 :
    m9aaa_01_odBoxOk 6
      ⟨303, 305, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_60 :
    m9aaa_01_odBoxOk 6
      ⟨305, 307, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_61 :
    m9aaa_01_odBoxOk 6
      ⟨307, 309, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_62 :
    m9aaa_01_odBoxOk 6
      ⟨309, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_63 :
    m9aaa_01_odBoxOk 6
      ⟨311, 313, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_64 :
    m9aaa_01_odBoxOk 6
      ⟨313, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_65 :
    m9aaa_01_odBoxOk 6
      ⟨315, 317, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_66 :
    m9aaa_01_odBoxOk 6
      ⟨317, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_67 :
    m9aaa_01_odBoxOk 6
      ⟨319, 321, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_68 :
    m9aaa_01_odBoxOk 6
      ⟨321, 323, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_69 :
    m9aaa_01_odBoxOk 6
      ⟨323, 325, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_70 :
    m9aaa_01_odBoxOk 6
      ⟨325, 327, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_71 :
    m9aaa_01_odBoxOk 6
      ⟨327, 329, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_72 :
    m9aaa_01_odBoxOk 6
      ⟨329, 331, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_73 :
    m9aaa_01_odBoxOk 6
      ⟨331, 333, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_74 :
    m9aaa_01_odBoxOk 6
      ⟨333, 335, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_75 :
    m9aaa_01_odBoxOk 6
      ⟨335, 337, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_76 :
    m9aaa_01_odBoxOk 6
      ⟨337, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_77 :
    m9aaa_01_odBoxOk 6
      ⟨339, 341, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_78 :
    m9aaa_01_odBoxOk 6
      ⟨341, 343, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_79 :
    m9aaa_01_odBoxOk 6
      ⟨343, 345, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_80 :
    m9aaa_01_odBoxOk 6
      ⟨345, 347, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_81 :
    m9aaa_01_odBoxOk 6
      ⟨347, 349, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_82 :
    m9aaa_01_odBoxOk 6
      ⟨349, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_83 :
    m9aaa_01_odBoxOk 6
      ⟨351, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_84 :
    m9aaa_01_odBoxOk 6
      ⟨353, 355, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_85 :
    m9aaa_01_odBoxOk 6
      ⟨355, 357, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_86 :
    m9aaa_01_odBoxOk 6
      ⟨357, 359, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_87 :
    m9aaa_01_odBoxOk 6
      ⟨359, 361, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_88 :
    m9aaa_01_odBoxOk 6
      ⟨361, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_89 :
    m9aaa_01_odBoxOk 6
      ⟨363, 365, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_90 :
    m9aaa_01_odBoxOk 6
      ⟨365, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_91 :
    m9aaa_01_odBoxOk 6
      ⟨367, 369, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_92 :
    m9aaa_01_odBoxOk 6
      ⟨369, 371, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_93 :
    m9aaa_01_odBoxOk 6
      ⟨371, 373, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_94 :
    m9aaa_01_odBoxOk 6
      ⟨373, 375, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_95 :
    m9aaa_01_odBoxOk 6
      ⟨375, 377, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_96 :
    m9aaa_01_odBoxOk 6
      ⟨377, 379, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_97 :
    m9aaa_01_odBoxOk 6
      ⟨379, 381, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_98 :
    m9aaa_01_odBoxOk 6
      ⟨381, 383, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_99 :
    m9aaa_01_odBoxOk 6
      ⟨383, 385, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_100 :
    m9aaa_01_odBoxOk 6
      ⟨385, 387, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_101 :
    m9aaa_01_odBoxOk 6
      ⟨387, 389, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_102 :
    m9aaa_01_odBoxOk 6
      ⟨389, 391, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_103 :
    m9aaa_01_odBoxOk 6
      ⟨391, 393, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_104 :
    m9aaa_01_odBoxOk 6
      ⟨393, 395, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_105 :
    m9aaa_01_odBoxOk 6
      ⟨395, 397, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_106 :
    m9aaa_01_odBoxOk 6
      ⟨397, 399, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_107 :
    m9aaa_01_odBoxOk 6
      ⟨399, 401, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_108 :
    m9aaa_01_odBoxOk 6
      ⟨401, 403, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_109 :
    m9aaa_01_odBoxOk 6
      ⟨403, 407, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_110 :
    m9aaa_01_odBoxOk 6
      ⟨407, 411, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_111 :
    m9aaa_01_odBoxOk 6
      ⟨411, 415, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_112 :
    m9aaa_01_odBoxOk 6
      ⟨415, 419, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_113 :
    m9aaa_01_odBoxOk 6
      ⟨419, 423, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_114 :
    m9aaa_01_odBoxOk 6
      ⟨423, 427, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_115 :
    m9aaa_01_odBoxOk 6
      ⟨427, 431, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_116 :
    m9aaa_01_odBoxOk 6
      ⟨431, 435, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_117 :
    m9aaa_01_odBoxOk 6
      ⟨435, 439, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_118 :
    m9aaa_01_odBoxOk 6
      ⟨439, 443, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_119 :
    m9aaa_01_odBoxOk 6
      ⟨443, 447, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_120 :
    m9aaa_01_odBoxOk 6
      ⟨447, 451, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_121 :
    m9aaa_01_odBoxOk 6
      ⟨451, 455, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_122 :
    m9aaa_01_odBoxOk 6
      ⟨455, 459, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_123 :
    m9aaa_01_odBoxOk 6
      ⟨459, 463, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_124 :
    m9aaa_01_odBoxOk 6
      ⟨463, 467, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_125 :
    m9aaa_01_odBoxOk 6
      ⟨467, 475, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_126 :
    m9aaa_01_odBoxOk 6
      ⟨475, 483, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_127 :
    m9aaa_01_odBoxOk 6
      ⟨483, 491, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_128 :
    m9aaa_01_odBoxOk 6
      ⟨491, 499, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_129 :
    m9aaa_01_odBoxOk 6
      ⟨499, 507, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_130 :
    m9aaa_01_odBoxOk 6
      ⟨507, 515, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_131 :
    m9aaa_01_odBoxOk 6
      ⟨515, 523, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_132 :
    m9aaa_01_odBoxOk 6
      ⟨523, 531, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_133 :
    m9aaa_01_odBoxOk 6
      ⟨531, 539, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_134 :
    m9aaa_01_odBoxOk 6
      ⟨539, 547, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_135 :
    m9aaa_01_odBoxOk 6
      ⟨547, 555, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_136 :
    m9aaa_01_odBoxOk 6
      ⟨555, 563, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_137 :
    m9aaa_01_odBoxOk 6
      ⟨563, 571, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_138 :
    m9aaa_01_odBoxOk 6
      ⟨571, 579, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_139 :
    m9aaa_01_odBoxOk 6
      ⟨579, 587, 32, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_140 :
    m9aaa_01_odBoxOk 6
      ⟨587, 603, 32, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_141 :
    m9aaa_01_odBoxOk 6
      ⟨603, 619, 32, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_142 :
    m9aaa_01_odBoxOk 6
      ⟨619, 635, 32, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_143 :
    m9aaa_01_odBoxOk 6
      ⟨635, 651, 32, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_144 :
    m9aaa_01_odBoxOk 6
      ⟨651, 667, 32, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_145 :
    m9aaa_01_odBoxOk 6
      ⟨667, 683, 32, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_146 :
    m9aaa_01_odBoxOk 6
      ⟨683, 699, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_147 :
    m9aaa_01_odBoxOk 6
      ⟨699, 715, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_148 :
    m9aaa_01_odBoxOk 6
      ⟨715, 731, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_149 :
    m9aaa_01_odBoxOk 6
      ⟨731, 747, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_150 :
    m9aaa_01_odBoxOk 6
      ⟨747, 763, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_151 :
    m9aaa_01_odBoxOk 6
      ⟨763, 779, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_152 :
    m9aaa_01_odBoxOk 6
      ⟨779, 795, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_153 :
    m9aaa_01_odBoxOk 6
      ⟨795, 811, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_154 :
    m9aaa_01_odBoxOk 6
      ⟨811, 827, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_155 :
    m9aaa_01_odBoxOk 6
      ⟨827, 859, 32, 23, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_156 :
    m9aaa_01_odBoxOk 6
      ⟨859, 891, 32, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_157 :
    m9aaa_01_odBoxOk 6
      ⟨891, 923, 32, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_158 :
    m9aaa_01_odBoxOk 6
      ⟨923, 955, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_159 :
    m9aaa_01_odBoxOk 6
      ⟨955, 987, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_160 :
    m9aaa_01_odBoxOk 6
      ⟨987, 1019, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_161 :
    m9aaa_01_odBoxOk 6
      ⟨1019, 1051, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_162 :
    m9aaa_01_odBoxOk 6
      ⟨1051, 1083, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_163 :
    m9aaa_01_odBoxOk 6
      ⟨1083, 1115, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_164 :
    m9aaa_01_odBoxOk 6
      ⟨1115, 1147, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_165 :
    m9aaa_01_odBoxOk 6
      ⟨1147, 1179, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_166 :
    m9aaa_01_odBoxOk 6
      ⟨1179, 1211, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_167 :
    m9aaa_01_odBoxOk 6
      ⟨1211, 1243, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_168 :
    m9aaa_01_odBoxOk 6
      ⟨1243, 1275, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_169 :
    m9aaa_01_odBoxOk 6
      ⟨1275, 1307, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_170 :
    m9aaa_01_odBoxOk 6
      ⟨1307, 1339, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_171 :
    m9aaa_01_odBoxOk 6
      ⟨1339, 1403, 32, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_172 :
    m9aaa_01_odBoxOk 6
      ⟨1403, 1467, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_173 :
    m9aaa_01_odBoxOk 6
      ⟨1467, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_01_pPos m9aaa_01_pNeg m9aaa_01_pPosCol m9aaa_01_pNegCol
      8240 8256 21785 21810 16000 6
      48 1
      305 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_01_pPos m9aaa_01_pNeg m9aaa_01_pPosCol m9aaa_01_pNegCol
      8240 8256 21785 21810 16000 6
      48 1
      7 1 (m9aaa_01_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_59 <|
  hr
private theorem m9aaa_01_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_01_pPos m9aaa_01_pNeg m9aaa_01_pPosCol m9aaa_01_pNegCol
      8240 8256 21785 21810 16000 6
      48 1
      447 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_01_pPos m9aaa_01_pNeg m9aaa_01_pPosCol m9aaa_01_pNegCol
      8240 8256 21785 21810 16000 6
      48 1
      305 32 (m9aaa_01_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_119 <|
  hr
private theorem m9aaa_01_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_01_pPos m9aaa_01_pNeg m9aaa_01_pPosCol m9aaa_01_pNegCol
      8240 8256 21785 21810 16000 6
      48 1
      447 32 m9aaa_01_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od6_173 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aaa_01_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_01_pPos m9aaa_01_pNeg m9aaa_01_pPosCol m9aaa_01_pNegCol
      8240 8256 21785 21810 16000 6
      48 1
      7 1 m9aaa_01_od6_boxes = true :=
  m9aaa_01_od6_ok_s0 <|
  m9aaa_01_od6_ok_s1 <|
  m9aaa_01_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
