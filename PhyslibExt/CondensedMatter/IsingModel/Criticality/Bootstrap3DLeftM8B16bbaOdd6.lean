/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16bbaCore

/-!
# Mixed Odd Chunk 6 for `[0.516,0.5165]x[1.28375,1.285]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m8b_16bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_16bba_od6_0 :
    m8b_16bba_odBoxOk 6
      ⟨112, 113, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_1 :
    m8b_16bba_odBoxOk 6
      ⟨113, 114, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_2 :
    m8b_16bba_odBoxOk 6
      ⟨114, 115, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_3 :
    m8b_16bba_odBoxOk 6
      ⟨115, 116, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_4 :
    m8b_16bba_odBoxOk 6
      ⟨116, 117, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_5 :
    m8b_16bba_odBoxOk 6
      ⟨117, 118, 16, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_6 :
    m8b_16bba_odBoxOk 6
      ⟨236, 237, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_7 :
    m8b_16bba_odBoxOk 6
      ⟨237, 238, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_8 :
    m8b_16bba_odBoxOk 6
      ⟨238, 239, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_9 :
    m8b_16bba_odBoxOk 6
      ⟨239, 240, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_10 :
    m8b_16bba_odBoxOk 6
      ⟨240, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_11 :
    m8b_16bba_odBoxOk 6
      ⟨241, 242, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_12 :
    m8b_16bba_odBoxOk 6
      ⟨242, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_13 :
    m8b_16bba_odBoxOk 6
      ⟨243, 244, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_14 :
    m8b_16bba_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_15 :
    m8b_16bba_odBoxOk 6
      ⟨245, 246, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_16 :
    m8b_16bba_odBoxOk 6
      ⟨246, 247, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_17 :
    m8b_16bba_odBoxOk 6
      ⟨247, 248, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_18 :
    m8b_16bba_odBoxOk 6
      ⟨248, 249, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_19 :
    m8b_16bba_odBoxOk 6
      ⟨249, 250, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_20 :
    m8b_16bba_odBoxOk 6
      ⟨250, 251, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_21 :
    m8b_16bba_odBoxOk 6
      ⟨251, 252, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_22 :
    m8b_16bba_odBoxOk 6
      ⟨252, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_23 :
    m8b_16bba_odBoxOk 6
      ⟨253, 254, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_24 :
    m8b_16bba_odBoxOk 6
      ⟨254, 255, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_25 :
    m8b_16bba_odBoxOk 6
      ⟨255, 257, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_26 :
    m8b_16bba_odBoxOk 6
      ⟨257, 259, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_27 :
    m8b_16bba_odBoxOk 6
      ⟨259, 261, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_28 :
    m8b_16bba_odBoxOk 6
      ⟨261, 263, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_29 :
    m8b_16bba_odBoxOk 6
      ⟨263, 265, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_30 :
    m8b_16bba_odBoxOk 6
      ⟨265, 267, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_31 :
    m8b_16bba_odBoxOk 6
      ⟨267, 269, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_32 :
    m8b_16bba_odBoxOk 6
      ⟨269, 271, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_33 :
    m8b_16bba_odBoxOk 6
      ⟨271, 273, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_34 :
    m8b_16bba_odBoxOk 6
      ⟨273, 275, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_35 :
    m8b_16bba_odBoxOk 6
      ⟨275, 277, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_36 :
    m8b_16bba_odBoxOk 6
      ⟨277, 279, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_37 :
    m8b_16bba_odBoxOk 6
      ⟨279, 281, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_38 :
    m8b_16bba_odBoxOk 6
      ⟨281, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_39 :
    m8b_16bba_odBoxOk 6
      ⟨283, 285, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_40 :
    m8b_16bba_odBoxOk 6
      ⟨285, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_41 :
    m8b_16bba_odBoxOk 6
      ⟨287, 289, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_42 :
    m8b_16bba_odBoxOk 6
      ⟨289, 291, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_43 :
    m8b_16bba_odBoxOk 6
      ⟨291, 293, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_44 :
    m8b_16bba_odBoxOk 6
      ⟨293, 295, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_45 :
    m8b_16bba_odBoxOk 6
      ⟨295, 297, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_46 :
    m8b_16bba_odBoxOk 6
      ⟨297, 301, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_47 :
    m8b_16bba_odBoxOk 6
      ⟨301, 305, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_48 :
    m8b_16bba_odBoxOk 6
      ⟨305, 309, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_49 :
    m8b_16bba_odBoxOk 6
      ⟨309, 313, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_50 :
    m8b_16bba_odBoxOk 6
      ⟨313, 317, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_51 :
    m8b_16bba_odBoxOk 6
      ⟨317, 321, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_52 :
    m8b_16bba_odBoxOk 6
      ⟨321, 325, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_53 :
    m8b_16bba_odBoxOk 6
      ⟨325, 329, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_54 :
    m8b_16bba_odBoxOk 6
      ⟨329, 333, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_55 :
    m8b_16bba_odBoxOk 6
      ⟨333, 337, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_56 :
    m8b_16bba_odBoxOk 6
      ⟨337, 341, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_57 :
    m8b_16bba_odBoxOk 6
      ⟨341, 345, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_58 :
    m8b_16bba_odBoxOk 6
      ⟨345, 349, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_59 :
    m8b_16bba_odBoxOk 6
      ⟨349, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_60 :
    m8b_16bba_odBoxOk 6
      ⟨353, 357, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_61 :
    m8b_16bba_odBoxOk 6
      ⟨357, 361, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_62 :
    m8b_16bba_odBoxOk 6
      ⟨361, 365, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_63 :
    m8b_16bba_odBoxOk 6
      ⟨365, 369, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_64 :
    m8b_16bba_odBoxOk 6
      ⟨369, 373, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_65 :
    m8b_16bba_odBoxOk 6
      ⟨373, 377, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_66 :
    m8b_16bba_odBoxOk 6
      ⟨377, 381, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_67 :
    m8b_16bba_odBoxOk 6
      ⟨381, 385, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_68 :
    m8b_16bba_odBoxOk 6
      ⟨385, 389, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_69 :
    m8b_16bba_odBoxOk 6
      ⟨389, 393, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_70 :
    m8b_16bba_odBoxOk 6
      ⟨393, 397, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_71 :
    m8b_16bba_odBoxOk 6
      ⟨397, 401, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_72 :
    m8b_16bba_odBoxOk 6
      ⟨401, 405, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_73 :
    m8b_16bba_odBoxOk 6
      ⟨405, 409, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_74 :
    m8b_16bba_odBoxOk 6
      ⟨409, 413, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_75 :
    m8b_16bba_odBoxOk 6
      ⟨413, 417, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_76 :
    m8b_16bba_odBoxOk 6
      ⟨417, 421, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_77 :
    m8b_16bba_odBoxOk 6
      ⟨421, 425, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_78 :
    m8b_16bba_odBoxOk 6
      ⟨425, 429, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_79 :
    m8b_16bba_odBoxOk 6
      ⟨429, 433, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_80 :
    m8b_16bba_odBoxOk 6
      ⟨433, 437, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_81 :
    m8b_16bba_odBoxOk 6
      ⟨437, 445, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_82 :
    m8b_16bba_odBoxOk 6
      ⟨445, 453, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_83 :
    m8b_16bba_odBoxOk 6
      ⟨453, 461, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_84 :
    m8b_16bba_odBoxOk 6
      ⟨461, 469, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_85 :
    m8b_16bba_odBoxOk 6
      ⟨469, 477, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_86 :
    m8b_16bba_odBoxOk 6
      ⟨477, 485, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_87 :
    m8b_16bba_odBoxOk 6
      ⟨485, 493, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_88 :
    m8b_16bba_odBoxOk 6
      ⟨493, 501, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_89 :
    m8b_16bba_odBoxOk 6
      ⟨501, 509, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_90 :
    m8b_16bba_odBoxOk 6
      ⟨509, 517, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_91 :
    m8b_16bba_odBoxOk 6
      ⟨517, 525, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_92 :
    m8b_16bba_odBoxOk 6
      ⟨525, 533, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_93 :
    m8b_16bba_odBoxOk 6
      ⟨533, 541, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_94 :
    m8b_16bba_odBoxOk 6
      ⟨541, 549, 32, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_95 :
    m8b_16bba_odBoxOk 6
      ⟨549, 557, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_96 :
    m8b_16bba_odBoxOk 6
      ⟨557, 565, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_97 :
    m8b_16bba_odBoxOk 6
      ⟨565, 573, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_98 :
    m8b_16bba_odBoxOk 6
      ⟨573, 589, 32, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_99 :
    m8b_16bba_odBoxOk 6
      ⟨589, 605, 32, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_100 :
    m8b_16bba_odBoxOk 6
      ⟨605, 621, 32, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_101 :
    m8b_16bba_odBoxOk 6
      ⟨621, 637, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_102 :
    m8b_16bba_odBoxOk 6
      ⟨637, 653, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_103 :
    m8b_16bba_odBoxOk 6
      ⟨653, 669, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_104 :
    m8b_16bba_odBoxOk 6
      ⟨669, 685, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_105 :
    m8b_16bba_odBoxOk 6
      ⟨685, 701, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_106 :
    m8b_16bba_odBoxOk 6
      ⟨701, 717, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_107 :
    m8b_16bba_odBoxOk 6
      ⟨717, 733, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_108 :
    m8b_16bba_odBoxOk 6
      ⟨733, 749, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_109 :
    m8b_16bba_odBoxOk 6
      ⟨749, 765, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_110 :
    m8b_16bba_odBoxOk 6
      ⟨765, 781, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_111 :
    m8b_16bba_odBoxOk 6
      ⟨781, 797, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_112 :
    m8b_16bba_odBoxOk 6
      ⟨797, 813, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_113 :
    m8b_16bba_odBoxOk 6
      ⟨813, 845, 32, 23, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_114 :
    m8b_16bba_odBoxOk 6
      ⟨845, 877, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_115 :
    m8b_16bba_odBoxOk 6
      ⟨877, 909, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_116 :
    m8b_16bba_odBoxOk 6
      ⟨909, 941, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_117 :
    m8b_16bba_odBoxOk 6
      ⟨941, 973, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_118 :
    m8b_16bba_odBoxOk 6
      ⟨973, 1005, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_119 :
    m8b_16bba_odBoxOk 6
      ⟨1005, 1037, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_120 :
    m8b_16bba_odBoxOk 6
      ⟨1037, 1069, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_121 :
    m8b_16bba_odBoxOk 6
      ⟨1069, 1101, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_122 :
    m8b_16bba_odBoxOk 6
      ⟨1101, 1133, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_123 :
    m8b_16bba_odBoxOk 6
      ⟨1133, 1165, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_124 :
    m8b_16bba_odBoxOk 6
      ⟨1165, 1197, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_125 :
    m8b_16bba_odBoxOk 6
      ⟨1197, 1229, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_126 :
    m8b_16bba_odBoxOk 6
      ⟨1229, 1261, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_127 :
    m8b_16bba_odBoxOk 6
      ⟨1261, 1325, 32, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_128 :
    m8b_16bba_odBoxOk 6
      ⟨1325, 1389, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_129 :
    m8b_16bba_odBoxOk 6
      ⟨1389, 1453, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_130 :
    m8b_16bba_odBoxOk 6
      ⟨2906, 2989, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_131 :
    m8b_16bba_odBoxOk 6
      ⟨2989, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bba_pPos m8b_16bba_pNeg m8b_16bba_pPosCol m8b_16bba_pNegCol
      2064 2066 5135 5140 4000 6
      48 1
      353 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bba_pPos m8b_16bba_pNeg m8b_16bba_pPosCol m8b_16bba_pNegCol
      2064 2066 5135 5140 4000 6
      48 1
      7 1 (m8b_16bba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_59 <|
  hr
private theorem m8b_16bba_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bba_pPos m8b_16bba_pNeg m8b_16bba_pPosCol m8b_16bba_pNegCol
      2064 2066 5135 5140 4000 6
      48 1
      1037 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bba_pPos m8b_16bba_pNeg m8b_16bba_pPosCol m8b_16bba_pNegCol
      2064 2066 5135 5140 4000 6
      48 1
      353 32 (m8b_16bba_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_119 <|
  hr
private theorem m8b_16bba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bba_pPos m8b_16bba_pNeg m8b_16bba_pPosCol m8b_16bba_pNegCol
      2064 2066 5135 5140 4000 6
      48 1
      1037 32 m8b_16bba_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bba_od6_131 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_16bba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bba_pPos m8b_16bba_pNeg m8b_16bba_pPosCol m8b_16bba_pNegCol
      2064 2066 5135 5140 4000 6
      48 1
      7 1 m8b_16bba_od6_boxes = true :=
  m8b_16bba_od6_ok_s0 <|
  m8b_16bba_od6_ok_s1 <|
  m8b_16bba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
