/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiA00bbCore

/-!
# Mixed Odd Chunk 6 for `[0.51275,0.5135]x[1.359375,1.36125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m7bbha_00bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbha_00bb_od6_0 :
    m7bbha_00bb_odBoxOk 6
      ⟨56, 57, 8, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_1 :
    m7bbha_00bb_odBoxOk 6
      ⟨57, 58, 8, 41, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_2 :
    m7bbha_00bb_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_3 :
    m7bbha_00bb_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_4 :
    m7bbha_00bb_odBoxOk 6
      ⟨118, 119, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_5 :
    m7bbha_00bb_odBoxOk 6
      ⟨119, 120, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_6 :
    m7bbha_00bb_odBoxOk 6
      ⟨240, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_7 :
    m7bbha_00bb_odBoxOk 6
      ⟨241, 242, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_8 :
    m7bbha_00bb_odBoxOk 6
      ⟨242, 243, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_9 :
    m7bbha_00bb_odBoxOk 6
      ⟨243, 244, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_10 :
    m7bbha_00bb_odBoxOk 6
      ⟨244, 245, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_11 :
    m7bbha_00bb_odBoxOk 6
      ⟨245, 246, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_12 :
    m7bbha_00bb_odBoxOk 6
      ⟨246, 247, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_13 :
    m7bbha_00bb_odBoxOk 6
      ⟨247, 248, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_14 :
    m7bbha_00bb_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_15 :
    m7bbha_00bb_odBoxOk 6
      ⟨249, 250, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_16 :
    m7bbha_00bb_odBoxOk 6
      ⟨250, 251, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_17 :
    m7bbha_00bb_odBoxOk 6
      ⟨251, 252, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_18 :
    m7bbha_00bb_odBoxOk 6
      ⟨252, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_19 :
    m7bbha_00bb_odBoxOk 6
      ⟨253, 255, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_20 :
    m7bbha_00bb_odBoxOk 6
      ⟨255, 257, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_21 :
    m7bbha_00bb_odBoxOk 6
      ⟨257, 259, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_22 :
    m7bbha_00bb_odBoxOk 6
      ⟨259, 261, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_23 :
    m7bbha_00bb_odBoxOk 6
      ⟨261, 263, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_24 :
    m7bbha_00bb_odBoxOk 6
      ⟨263, 265, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_25 :
    m7bbha_00bb_odBoxOk 6
      ⟨265, 267, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_26 :
    m7bbha_00bb_odBoxOk 6
      ⟨267, 269, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_27 :
    m7bbha_00bb_odBoxOk 6
      ⟨269, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_28 :
    m7bbha_00bb_odBoxOk 6
      ⟨273, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_29 :
    m7bbha_00bb_odBoxOk 6
      ⟨277, 281, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_30 :
    m7bbha_00bb_odBoxOk 6
      ⟨281, 285, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_31 :
    m7bbha_00bb_odBoxOk 6
      ⟨285, 289, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_32 :
    m7bbha_00bb_odBoxOk 6
      ⟨289, 293, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_33 :
    m7bbha_00bb_odBoxOk 6
      ⟨293, 297, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_34 :
    m7bbha_00bb_odBoxOk 6
      ⟨297, 301, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_35 :
    m7bbha_00bb_odBoxOk 6
      ⟨301, 305, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_36 :
    m7bbha_00bb_odBoxOk 6
      ⟨305, 309, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_37 :
    m7bbha_00bb_odBoxOk 6
      ⟨309, 313, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_38 :
    m7bbha_00bb_odBoxOk 6
      ⟨313, 317, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_39 :
    m7bbha_00bb_odBoxOk 6
      ⟨317, 321, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_40 :
    m7bbha_00bb_odBoxOk 6
      ⟨321, 325, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_41 :
    m7bbha_00bb_odBoxOk 6
      ⟨325, 329, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_42 :
    m7bbha_00bb_odBoxOk 6
      ⟨329, 333, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_43 :
    m7bbha_00bb_odBoxOk 6
      ⟨333, 337, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_44 :
    m7bbha_00bb_odBoxOk 6
      ⟨337, 341, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_45 :
    m7bbha_00bb_odBoxOk 6
      ⟨341, 345, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_46 :
    m7bbha_00bb_odBoxOk 6
      ⟨345, 349, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_47 :
    m7bbha_00bb_odBoxOk 6
      ⟨349, 353, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_48 :
    m7bbha_00bb_odBoxOk 6
      ⟨353, 357, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_49 :
    m7bbha_00bb_odBoxOk 6
      ⟨357, 361, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_50 :
    m7bbha_00bb_odBoxOk 6
      ⟨361, 365, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_51 :
    m7bbha_00bb_odBoxOk 6
      ⟨365, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_52 :
    m7bbha_00bb_odBoxOk 6
      ⟨367, 369, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_53 :
    m7bbha_00bb_odBoxOk 6
      ⟨369, 371, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_54 :
    m7bbha_00bb_odBoxOk 6
      ⟨371, 373, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_55 :
    m7bbha_00bb_odBoxOk 6
      ⟨373, 375, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_56 :
    m7bbha_00bb_odBoxOk 6
      ⟨375, 377, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_57 :
    m7bbha_00bb_odBoxOk 6
      ⟨377, 379, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_58 :
    m7bbha_00bb_odBoxOk 6
      ⟨379, 381, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_59 :
    m7bbha_00bb_odBoxOk 6
      ⟨381, 383, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_60 :
    m7bbha_00bb_odBoxOk 6
      ⟨383, 385, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_61 :
    m7bbha_00bb_odBoxOk 6
      ⟨385, 387, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_62 :
    m7bbha_00bb_odBoxOk 6
      ⟨387, 389, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_63 :
    m7bbha_00bb_odBoxOk 6
      ⟨389, 391, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_64 :
    m7bbha_00bb_odBoxOk 6
      ⟨391, 393, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_65 :
    m7bbha_00bb_odBoxOk 6
      ⟨393, 395, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_66 :
    m7bbha_00bb_odBoxOk 6
      ⟨395, 397, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_67 :
    m7bbha_00bb_odBoxOk 6
      ⟨397, 401, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_68 :
    m7bbha_00bb_odBoxOk 6
      ⟨401, 405, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_69 :
    m7bbha_00bb_odBoxOk 6
      ⟨405, 409, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_70 :
    m7bbha_00bb_odBoxOk 6
      ⟨409, 413, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_71 :
    m7bbha_00bb_odBoxOk 6
      ⟨413, 417, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_72 :
    m7bbha_00bb_odBoxOk 6
      ⟨417, 421, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_73 :
    m7bbha_00bb_odBoxOk 6
      ⟨421, 425, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_74 :
    m7bbha_00bb_odBoxOk 6
      ⟨425, 429, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_75 :
    m7bbha_00bb_odBoxOk 6
      ⟨429, 433, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_76 :
    m7bbha_00bb_odBoxOk 6
      ⟨433, 437, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_77 :
    m7bbha_00bb_odBoxOk 6
      ⟨437, 445, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_78 :
    m7bbha_00bb_odBoxOk 6
      ⟨445, 453, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_79 :
    m7bbha_00bb_odBoxOk 6
      ⟨453, 461, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_80 :
    m7bbha_00bb_odBoxOk 6
      ⟨461, 469, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_81 :
    m7bbha_00bb_odBoxOk 6
      ⟨469, 477, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_82 :
    m7bbha_00bb_odBoxOk 6
      ⟨477, 485, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_83 :
    m7bbha_00bb_odBoxOk 6
      ⟨485, 493, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_84 :
    m7bbha_00bb_odBoxOk 6
      ⟨493, 501, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_85 :
    m7bbha_00bb_odBoxOk 6
      ⟨501, 509, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_86 :
    m7bbha_00bb_odBoxOk 6
      ⟨509, 525, 32, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_87 :
    m7bbha_00bb_odBoxOk 6
      ⟨525, 541, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_88 :
    m7bbha_00bb_odBoxOk 6
      ⟨541, 557, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_89 :
    m7bbha_00bb_odBoxOk 6
      ⟨557, 573, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_90 :
    m7bbha_00bb_odBoxOk 6
      ⟨573, 589, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_91 :
    m7bbha_00bb_odBoxOk 6
      ⟨589, 605, 32, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_92 :
    m7bbha_00bb_odBoxOk 6
      ⟨605, 621, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_93 :
    m7bbha_00bb_odBoxOk 6
      ⟨621, 637, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_94 :
    m7bbha_00bb_odBoxOk 6
      ⟨637, 653, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_95 :
    m7bbha_00bb_odBoxOk 6
      ⟨653, 669, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_96 :
    m7bbha_00bb_odBoxOk 6
      ⟨669, 701, 32, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_97 :
    m7bbha_00bb_odBoxOk 6
      ⟨701, 733, 32, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_98 :
    m7bbha_00bb_odBoxOk 6
      ⟨733, 765, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_99 :
    m7bbha_00bb_odBoxOk 6
      ⟨765, 797, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_100 :
    m7bbha_00bb_odBoxOk 6
      ⟨797, 829, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_101 :
    m7bbha_00bb_odBoxOk 6
      ⟨829, 861, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_102 :
    m7bbha_00bb_odBoxOk 6
      ⟨861, 893, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_103 :
    m7bbha_00bb_odBoxOk 6
      ⟨893, 925, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_104 :
    m7bbha_00bb_odBoxOk 6
      ⟨925, 957, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_105 :
    m7bbha_00bb_odBoxOk 6
      ⟨957, 989, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_106 :
    m7bbha_00bb_odBoxOk 6
      ⟨989, 1021, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_107 :
    m7bbha_00bb_odBoxOk 6
      ⟨1021, 1085, 32, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_108 :
    m7bbha_00bb_odBoxOk 6
      ⟨1085, 1149, 32, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_109 :
    m7bbha_00bb_odBoxOk 6
      ⟨1149, 1213, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_110 :
    m7bbha_00bb_odBoxOk 6
      ⟨1213, 1277, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_111 :
    m7bbha_00bb_odBoxOk 6
      ⟨1277, 1341, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_112 :
    m7bbha_00bb_odBoxOk 6
      ⟨1341, 1405, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_113 :
    m7bbha_00bb_odBoxOk 6
      ⟨1405, 1469, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_114 :
    m7bbha_00bb_odBoxOk 6
      ⟨1469, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbha_00bb_pPos m7bbha_00bb_pNeg m7bbha_00bb_pPosCol m7bbha_00bb_pNegCol
      4102 4108 10875 10890 8000 6
      48 1
      383 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbha_00bb_pPos m7bbha_00bb_pNeg m7bbha_00bb_pPosCol m7bbha_00bb_pNegCol
      4102 4108 10875 10890 8000 6
      48 1
      7 1 (m7bbha_00bb_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_59 <|
  hr
private theorem m7bbha_00bb_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbha_00bb_pPos m7bbha_00bb_pNeg m7bbha_00bb_pPosCol m7bbha_00bb_pNegCol
      4102 4108 10875 10890 8000 6
      48 1
      383 32 m7bbha_00bb_od6_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od6_114 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbha_00bb_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbha_00bb_pPos m7bbha_00bb_pNeg m7bbha_00bb_pPosCol m7bbha_00bb_pNegCol
      4102 4108 10875 10890 8000 6
      48 1
      7 1 m7bbha_00bb_od6_boxes = true :=
  m7bbha_00bb_od6_ok_s0 <|
  m7bbha_00bb_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
