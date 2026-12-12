/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1001Core

/-!
# Mixed Odd Chunk 6 for `[0.515,0.516]x[1.4025,1.403]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9t10_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t10_01_od6_0 :
    m9t10_01_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_1 :
    m9t10_01_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_2 :
    m9t10_01_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_3 :
    m9t10_01_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_4 :
    m9t10_01_odBoxOk 6
      ⟨116, 117, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_5 :
    m9t10_01_odBoxOk 6
      ⟨117, 118, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_6 :
    m9t10_01_odBoxOk 6
      ⟨236, 237, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_7 :
    m9t10_01_odBoxOk 6
      ⟨237, 238, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_8 :
    m9t10_01_odBoxOk 6
      ⟨238, 239, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_9 :
    m9t10_01_odBoxOk 6
      ⟨239, 240, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_10 :
    m9t10_01_odBoxOk 6
      ⟨240, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_11 :
    m9t10_01_odBoxOk 6
      ⟨241, 242, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_12 :
    m9t10_01_odBoxOk 6
      ⟨242, 243, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_13 :
    m9t10_01_odBoxOk 6
      ⟨243, 244, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_14 :
    m9t10_01_odBoxOk 6
      ⟨244, 245, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_15 :
    m9t10_01_odBoxOk 6
      ⟨245, 246, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_16 :
    m9t10_01_odBoxOk 6
      ⟨246, 247, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_17 :
    m9t10_01_odBoxOk 6
      ⟨247, 248, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_18 :
    m9t10_01_odBoxOk 6
      ⟨248, 249, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_19 :
    m9t10_01_odBoxOk 6
      ⟨249, 250, 32, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_20 :
    m9t10_01_odBoxOk 6
      ⟨500, 501, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_21 :
    m9t10_01_odBoxOk 6
      ⟨501, 502, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_22 :
    m9t10_01_odBoxOk 6
      ⟨502, 503, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_23 :
    m9t10_01_odBoxOk 6
      ⟨503, 504, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_24 :
    m9t10_01_odBoxOk 6
      ⟨504, 505, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_25 :
    m9t10_01_odBoxOk 6
      ⟨505, 506, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_26 :
    m9t10_01_odBoxOk 6
      ⟨506, 507, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_27 :
    m9t10_01_odBoxOk 6
      ⟨507, 508, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_28 :
    m9t10_01_odBoxOk 6
      ⟨508, 509, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_29 :
    m9t10_01_odBoxOk 6
      ⟨509, 510, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_30 :
    m9t10_01_odBoxOk 6
      ⟨510, 511, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_31 :
    m9t10_01_odBoxOk 6
      ⟨511, 512, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_32 :
    m9t10_01_odBoxOk 6
      ⟨512, 513, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_33 :
    m9t10_01_odBoxOk 6
      ⟨513, 514, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_34 :
    m9t10_01_odBoxOk 6
      ⟨514, 515, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_35 :
    m9t10_01_odBoxOk 6
      ⟨515, 516, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_36 :
    m9t10_01_odBoxOk 6
      ⟨516, 517, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_37 :
    m9t10_01_odBoxOk 6
      ⟨517, 518, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_38 :
    m9t10_01_odBoxOk 6
      ⟨518, 519, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_39 :
    m9t10_01_odBoxOk 6
      ⟨519, 520, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_40 :
    m9t10_01_odBoxOk 6
      ⟨520, 521, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_41 :
    m9t10_01_odBoxOk 6
      ⟨521, 522, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_42 :
    m9t10_01_odBoxOk 6
      ⟨522, 523, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_43 :
    m9t10_01_odBoxOk 6
      ⟨523, 524, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_44 :
    m9t10_01_odBoxOk 6
      ⟨524, 525, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_45 :
    m9t10_01_odBoxOk 6
      ⟨525, 526, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_46 :
    m9t10_01_odBoxOk 6
      ⟨526, 527, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_47 :
    m9t10_01_odBoxOk 6
      ⟨527, 528, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_48 :
    m9t10_01_odBoxOk 6
      ⟨528, 529, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_49 :
    m9t10_01_odBoxOk 6
      ⟨529, 530, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_50 :
    m9t10_01_odBoxOk 6
      ⟨530, 531, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_51 :
    m9t10_01_odBoxOk 6
      ⟨531, 532, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_52 :
    m9t10_01_odBoxOk 6
      ⟨532, 533, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_53 :
    m9t10_01_odBoxOk 6
      ⟨533, 534, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_54 :
    m9t10_01_odBoxOk 6
      ⟨534, 535, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_55 :
    m9t10_01_odBoxOk 6
      ⟨535, 536, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_56 :
    m9t10_01_odBoxOk 6
      ⟨536, 537, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_57 :
    m9t10_01_odBoxOk 6
      ⟨537, 538, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_58 :
    m9t10_01_odBoxOk 6
      ⟨538, 539, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_59 :
    m9t10_01_odBoxOk 6
      ⟨539, 540, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_60 :
    m9t10_01_odBoxOk 6
      ⟨540, 541, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_61 :
    m9t10_01_odBoxOk 6
      ⟨541, 542, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_62 :
    m9t10_01_odBoxOk 6
      ⟨542, 543, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_63 :
    m9t10_01_odBoxOk 6
      ⟨543, 544, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_64 :
    m9t10_01_odBoxOk 6
      ⟨272, 273, 32, 40, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_65 :
    m9t10_01_odBoxOk 6
      ⟨273, 274, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_66 :
    m9t10_01_odBoxOk 6
      ⟨274, 275, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_67 :
    m9t10_01_odBoxOk 6
      ⟨275, 276, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_68 :
    m9t10_01_odBoxOk 6
      ⟨276, 277, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_69 :
    m9t10_01_odBoxOk 6
      ⟨277, 278, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_70 :
    m9t10_01_odBoxOk 6
      ⟨278, 279, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_71 :
    m9t10_01_odBoxOk 6
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_72 :
    m9t10_01_odBoxOk 6
      ⟨280, 281, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_73 :
    m9t10_01_odBoxOk 6
      ⟨281, 282, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_74 :
    m9t10_01_odBoxOk 6
      ⟨282, 283, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_75 :
    m9t10_01_odBoxOk 6
      ⟨283, 284, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_76 :
    m9t10_01_odBoxOk 6
      ⟨284, 285, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_77 :
    m9t10_01_odBoxOk 6
      ⟨285, 286, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_78 :
    m9t10_01_odBoxOk 6
      ⟨286, 287, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_79 :
    m9t10_01_odBoxOk 6
      ⟨287, 288, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_80 :
    m9t10_01_odBoxOk 6
      ⟨288, 289, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_81 :
    m9t10_01_odBoxOk 6
      ⟨289, 290, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_82 :
    m9t10_01_odBoxOk 6
      ⟨290, 291, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_83 :
    m9t10_01_odBoxOk 6
      ⟨291, 292, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_84 :
    m9t10_01_odBoxOk 6
      ⟨292, 293, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_85 :
    m9t10_01_odBoxOk 6
      ⟨293, 294, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_86 :
    m9t10_01_odBoxOk 6
      ⟨294, 295, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_87 :
    m9t10_01_odBoxOk 6
      ⟨295, 297, 32, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_88 :
    m9t10_01_odBoxOk 6
      ⟨297, 299, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_89 :
    m9t10_01_odBoxOk 6
      ⟨299, 301, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_90 :
    m9t10_01_odBoxOk 6
      ⟨301, 303, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_91 :
    m9t10_01_odBoxOk 6
      ⟨303, 305, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_92 :
    m9t10_01_odBoxOk 6
      ⟨305, 307, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_93 :
    m9t10_01_odBoxOk 6
      ⟨307, 309, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_94 :
    m9t10_01_odBoxOk 6
      ⟨309, 311, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_95 :
    m9t10_01_odBoxOk 6
      ⟨311, 313, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_96 :
    m9t10_01_odBoxOk 6
      ⟨313, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_97 :
    m9t10_01_odBoxOk 6
      ⟨315, 317, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_98 :
    m9t10_01_odBoxOk 6
      ⟨317, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_99 :
    m9t10_01_odBoxOk 6
      ⟨319, 321, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_100 :
    m9t10_01_odBoxOk 6
      ⟨321, 323, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_101 :
    m9t10_01_odBoxOk 6
      ⟨323, 325, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_102 :
    m9t10_01_odBoxOk 6
      ⟨325, 329, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_103 :
    m9t10_01_odBoxOk 6
      ⟨329, 333, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_104 :
    m9t10_01_odBoxOk 6
      ⟨333, 337, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_105 :
    m9t10_01_odBoxOk 6
      ⟨337, 341, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_106 :
    m9t10_01_odBoxOk 6
      ⟨341, 345, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_107 :
    m9t10_01_odBoxOk 6
      ⟨345, 349, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_108 :
    m9t10_01_odBoxOk 6
      ⟨349, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_109 :
    m9t10_01_odBoxOk 6
      ⟨353, 357, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_110 :
    m9t10_01_odBoxOk 6
      ⟨357, 361, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_111 :
    m9t10_01_odBoxOk 6
      ⟨361, 365, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_112 :
    m9t10_01_odBoxOk 6
      ⟨365, 369, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_113 :
    m9t10_01_odBoxOk 6
      ⟨369, 373, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_114 :
    m9t10_01_odBoxOk 6
      ⟨373, 377, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_115 :
    m9t10_01_odBoxOk 6
      ⟨377, 385, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_116 :
    m9t10_01_odBoxOk 6
      ⟨385, 393, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_117 :
    m9t10_01_odBoxOk 6
      ⟨393, 401, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_118 :
    m9t10_01_odBoxOk 6
      ⟨401, 409, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_119 :
    m9t10_01_odBoxOk 6
      ⟨409, 417, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_120 :
    m9t10_01_odBoxOk 6
      ⟨417, 425, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_121 :
    m9t10_01_odBoxOk 6
      ⟨425, 433, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_122 :
    m9t10_01_odBoxOk 6
      ⟨433, 441, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_123 :
    m9t10_01_odBoxOk 6
      ⟨441, 449, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_124 :
    m9t10_01_odBoxOk 6
      ⟨449, 457, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_125 :
    m9t10_01_odBoxOk 6
      ⟨457, 465, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_126 :
    m9t10_01_odBoxOk 6
      ⟨465, 473, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_127 :
    m9t10_01_odBoxOk 6
      ⟨473, 481, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_128 :
    m9t10_01_odBoxOk 6
      ⟨481, 497, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_129 :
    m9t10_01_odBoxOk 6
      ⟨497, 513, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_130 :
    m9t10_01_odBoxOk 6
      ⟨513, 529, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_131 :
    m9t10_01_odBoxOk 6
      ⟨529, 545, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_132 :
    m9t10_01_odBoxOk 6
      ⟨545, 561, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_133 :
    m9t10_01_odBoxOk 6
      ⟨561, 577, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_134 :
    m9t10_01_odBoxOk 6
      ⟨577, 593, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_135 :
    m9t10_01_odBoxOk 6
      ⟨593, 609, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_136 :
    m9t10_01_odBoxOk 6
      ⟨609, 625, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_137 :
    m9t10_01_odBoxOk 6
      ⟨625, 641, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_138 :
    m9t10_01_odBoxOk 6
      ⟨641, 657, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_139 :
    m9t10_01_odBoxOk 6
      ⟨657, 673, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_140 :
    m9t10_01_odBoxOk 6
      ⟨673, 705, 32, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_141 :
    m9t10_01_odBoxOk 6
      ⟨705, 737, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_142 :
    m9t10_01_odBoxOk 6
      ⟨737, 769, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_143 :
    m9t10_01_odBoxOk 6
      ⟨769, 801, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_144 :
    m9t10_01_odBoxOk 6
      ⟨801, 833, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_145 :
    m9t10_01_odBoxOk 6
      ⟨833, 865, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_146 :
    m9t10_01_odBoxOk 6
      ⟨865, 897, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_147 :
    m9t10_01_odBoxOk 6
      ⟨897, 929, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_148 :
    m9t10_01_odBoxOk 6
      ⟨929, 961, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_149 :
    m9t10_01_odBoxOk 6
      ⟨961, 993, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_150 :
    m9t10_01_odBoxOk 6
      ⟨993, 1025, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_151 :
    m9t10_01_odBoxOk 6
      ⟨1025, 1057, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_152 :
    m9t10_01_odBoxOk 6
      ⟨1057, 1121, 32, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_153 :
    m9t10_01_odBoxOk 6
      ⟨1121, 1185, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_154 :
    m9t10_01_odBoxOk 6
      ⟨1185, 1249, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_155 :
    m9t10_01_odBoxOk 6
      ⟨1249, 1313, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_156 :
    m9t10_01_odBoxOk 6
      ⟨1313, 1377, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_157 :
    m9t10_01_odBoxOk 6
      ⟨1377, 1441, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_158 :
    m9t10_01_odBoxOk 6
      ⟨1441, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_01_pPos m9t10_01_pNeg m9t10_01_pPosCol m9t10_01_pNegCol
      1030 1032 2805 2806 2000 6
      48 1
      540 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_01_pPos m9t10_01_pNeg m9t10_01_pPosCol m9t10_01_pNegCol
      1030 1032 2805 2806 2000 6
      48 1
      7 1 (m9t10_01_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_59 <|
  hr
private theorem m9t10_01_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_01_pPos m9t10_01_pNeg m9t10_01_pPosCol m9t10_01_pNegCol
      1030 1032 2805 2806 2000 6
      48 1
      417 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_01_pPos m9t10_01_pNeg m9t10_01_pPosCol m9t10_01_pNegCol
      1030 1032 2805 2806 2000 6
      48 1
      540 64 (m9t10_01_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_119 <|
  hr
private theorem m9t10_01_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_01_pPos m9t10_01_pNeg m9t10_01_pPosCol m9t10_01_pNegCol
      1030 1032 2805 2806 2000 6
      48 1
      417 32 m9t10_01_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od6_158 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t10_01_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_01_pPos m9t10_01_pNeg m9t10_01_pPosCol m9t10_01_pNegCol
      1030 1032 2805 2806 2000 6
      48 1
      7 1 m9t10_01_od6_boxes = true :=
  m9t10_01_od6_ok_s0 <|
  m9t10_01_od6_ok_s1 <|
  m9t10_01_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
