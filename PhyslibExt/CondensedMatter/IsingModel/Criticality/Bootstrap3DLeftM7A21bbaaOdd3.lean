/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A21bbaaCore

/-!
# Mixed Odd Chunk 3 for `[0.51425,0.514625]x[1.2175,1.21875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m7a_21bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_21bbaa_od3_0 :
    m7a_21bbaa_odBoxOk 3
      ⟨64, 65, 16, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_1 :
    m7a_21bbaa_odBoxOk 3
      ⟨65, 66, 16, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_2 :
    m7a_21bbaa_odBoxOk 3
      ⟨66, 67, 16, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_3 :
    m7a_21bbaa_odBoxOk 3
      ⟨134, 135, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_4 :
    m7a_21bbaa_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_5 :
    m7a_21bbaa_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_6 :
    m7a_21bbaa_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_7 :
    m7a_21bbaa_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_8 :
    m7a_21bbaa_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_9 :
    m7a_21bbaa_odBoxOk 3
      ⟨140, 141, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_10 :
    m7a_21bbaa_odBoxOk 3
      ⟨141, 142, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_11 :
    m7a_21bbaa_odBoxOk 3
      ⟨142, 143, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_12 :
    m7a_21bbaa_odBoxOk 3
      ⟨286, 287, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_13 :
    m7a_21bbaa_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_14 :
    m7a_21bbaa_odBoxOk 3
      ⟨288, 289, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_15 :
    m7a_21bbaa_odBoxOk 3
      ⟨289, 290, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_16 :
    m7a_21bbaa_odBoxOk 3
      ⟨290, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_17 :
    m7a_21bbaa_odBoxOk 3
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_18 :
    m7a_21bbaa_odBoxOk 3
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_19 :
    m7a_21bbaa_odBoxOk 3
      ⟨293, 294, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_20 :
    m7a_21bbaa_odBoxOk 3
      ⟨294, 295, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_21 :
    m7a_21bbaa_odBoxOk 3
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_22 :
    m7a_21bbaa_odBoxOk 3
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_23 :
    m7a_21bbaa_odBoxOk 3
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_24 :
    m7a_21bbaa_odBoxOk 3
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_25 :
    m7a_21bbaa_odBoxOk 3
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_26 :
    m7a_21bbaa_odBoxOk 3
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_27 :
    m7a_21bbaa_odBoxOk 3
      ⟨301, 303, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_28 :
    m7a_21bbaa_odBoxOk 3
      ⟨303, 305, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_29 :
    m7a_21bbaa_odBoxOk 3
      ⟨305, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_30 :
    m7a_21bbaa_odBoxOk 3
      ⟨307, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_31 :
    m7a_21bbaa_odBoxOk 3
      ⟨309, 311, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_32 :
    m7a_21bbaa_odBoxOk 3
      ⟨311, 313, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_33 :
    m7a_21bbaa_odBoxOk 3
      ⟨313, 315, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_34 :
    m7a_21bbaa_odBoxOk 3
      ⟨315, 317, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_35 :
    m7a_21bbaa_odBoxOk 3
      ⟨317, 319, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_36 :
    m7a_21bbaa_odBoxOk 3
      ⟨319, 321, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_37 :
    m7a_21bbaa_odBoxOk 3
      ⟨321, 323, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_38 :
    m7a_21bbaa_odBoxOk 3
      ⟨323, 325, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_39 :
    m7a_21bbaa_odBoxOk 3
      ⟨325, 329, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_40 :
    m7a_21bbaa_odBoxOk 3
      ⟨329, 333, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_41 :
    m7a_21bbaa_odBoxOk 3
      ⟨333, 337, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_42 :
    m7a_21bbaa_odBoxOk 3
      ⟨337, 341, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_43 :
    m7a_21bbaa_odBoxOk 3
      ⟨341, 345, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_44 :
    m7a_21bbaa_odBoxOk 3
      ⟨345, 349, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_45 :
    m7a_21bbaa_odBoxOk 3
      ⟨349, 353, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_46 :
    m7a_21bbaa_odBoxOk 3
      ⟨353, 357, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_47 :
    m7a_21bbaa_odBoxOk 3
      ⟨357, 361, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_48 :
    m7a_21bbaa_odBoxOk 3
      ⟨361, 365, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_49 :
    m7a_21bbaa_odBoxOk 3
      ⟨365, 369, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_50 :
    m7a_21bbaa_odBoxOk 3
      ⟨369, 373, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_51 :
    m7a_21bbaa_odBoxOk 3
      ⟨373, 377, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_52 :
    m7a_21bbaa_odBoxOk 3
      ⟨377, 381, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_53 :
    m7a_21bbaa_odBoxOk 3
      ⟨381, 385, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_54 :
    m7a_21bbaa_odBoxOk 3
      ⟨385, 389, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_55 :
    m7a_21bbaa_odBoxOk 3
      ⟨389, 393, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_56 :
    m7a_21bbaa_odBoxOk 3
      ⟨393, 397, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_57 :
    m7a_21bbaa_odBoxOk 3
      ⟨397, 401, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_58 :
    m7a_21bbaa_odBoxOk 3
      ⟨401, 405, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_59 :
    m7a_21bbaa_odBoxOk 3
      ⟨405, 409, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_60 :
    m7a_21bbaa_odBoxOk 3
      ⟨409, 413, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_61 :
    m7a_21bbaa_odBoxOk 3
      ⟨413, 417, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_62 :
    m7a_21bbaa_odBoxOk 3
      ⟨417, 421, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_63 :
    m7a_21bbaa_odBoxOk 3
      ⟨421, 425, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_64 :
    m7a_21bbaa_odBoxOk 3
      ⟨425, 429, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_65 :
    m7a_21bbaa_odBoxOk 3
      ⟨429, 433, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_66 :
    m7a_21bbaa_odBoxOk 3
      ⟨433, 437, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_67 :
    m7a_21bbaa_odBoxOk 3
      ⟨437, 441, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_68 :
    m7a_21bbaa_odBoxOk 3
      ⟨441, 445, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_69 :
    m7a_21bbaa_odBoxOk 3
      ⟨445, 449, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_70 :
    m7a_21bbaa_odBoxOk 3
      ⟨449, 453, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_71 :
    m7a_21bbaa_odBoxOk 3
      ⟨453, 457, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_72 :
    m7a_21bbaa_odBoxOk 3
      ⟨457, 461, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_73 :
    m7a_21bbaa_odBoxOk 3
      ⟨461, 465, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_74 :
    m7a_21bbaa_odBoxOk 3
      ⟨465, 469, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_75 :
    m7a_21bbaa_odBoxOk 3
      ⟨469, 473, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_76 :
    m7a_21bbaa_odBoxOk 3
      ⟨473, 477, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_77 :
    m7a_21bbaa_odBoxOk 3
      ⟨477, 481, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_78 :
    m7a_21bbaa_odBoxOk 3
      ⟨481, 485, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_79 :
    m7a_21bbaa_odBoxOk 3
      ⟨485, 489, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_80 :
    m7a_21bbaa_odBoxOk 3
      ⟨489, 493, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_81 :
    m7a_21bbaa_odBoxOk 3
      ⟨493, 497, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_82 :
    m7a_21bbaa_odBoxOk 3
      ⟨497, 501, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_83 :
    m7a_21bbaa_odBoxOk 3
      ⟨501, 505, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_84 :
    m7a_21bbaa_odBoxOk 3
      ⟨505, 509, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_85 :
    m7a_21bbaa_odBoxOk 3
      ⟨509, 513, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_86 :
    m7a_21bbaa_odBoxOk 3
      ⟨513, 517, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_87 :
    m7a_21bbaa_odBoxOk 3
      ⟨517, 521, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_88 :
    m7a_21bbaa_odBoxOk 3
      ⟨521, 525, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_89 :
    m7a_21bbaa_odBoxOk 3
      ⟨525, 529, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_90 :
    m7a_21bbaa_odBoxOk 3
      ⟨529, 533, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_91 :
    m7a_21bbaa_odBoxOk 3
      ⟨533, 537, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_92 :
    m7a_21bbaa_odBoxOk 3
      ⟨537, 541, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_93 :
    m7a_21bbaa_odBoxOk 3
      ⟨541, 545, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_94 :
    m7a_21bbaa_odBoxOk 3
      ⟨545, 549, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_95 :
    m7a_21bbaa_odBoxOk 3
      ⟨549, 553, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_96 :
    m7a_21bbaa_odBoxOk 3
      ⟨553, 557, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_97 :
    m7a_21bbaa_odBoxOk 3
      ⟨557, 565, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_98 :
    m7a_21bbaa_odBoxOk 3
      ⟨565, 573, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_99 :
    m7a_21bbaa_odBoxOk 3
      ⟨573, 581, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_100 :
    m7a_21bbaa_odBoxOk 3
      ⟨581, 589, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_101 :
    m7a_21bbaa_odBoxOk 3
      ⟨589, 597, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_102 :
    m7a_21bbaa_odBoxOk 3
      ⟨597, 605, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_103 :
    m7a_21bbaa_odBoxOk 3
      ⟨605, 613, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_104 :
    m7a_21bbaa_odBoxOk 3
      ⟨613, 621, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_105 :
    m7a_21bbaa_odBoxOk 3
      ⟨621, 629, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_106 :
    m7a_21bbaa_odBoxOk 3
      ⟨629, 637, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_107 :
    m7a_21bbaa_odBoxOk 3
      ⟨637, 645, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_108 :
    m7a_21bbaa_odBoxOk 3
      ⟨645, 653, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_109 :
    m7a_21bbaa_odBoxOk 3
      ⟨653, 661, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_110 :
    m7a_21bbaa_odBoxOk 3
      ⟨661, 669, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_111 :
    m7a_21bbaa_odBoxOk 3
      ⟨669, 685, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_112 :
    m7a_21bbaa_odBoxOk 3
      ⟨685, 701, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_113 :
    m7a_21bbaa_odBoxOk 3
      ⟨701, 717, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_114 :
    m7a_21bbaa_odBoxOk 3
      ⟨717, 733, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_115 :
    m7a_21bbaa_odBoxOk 3
      ⟨733, 749, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_116 :
    m7a_21bbaa_odBoxOk 3
      ⟨749, 765, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_117 :
    m7a_21bbaa_odBoxOk 3
      ⟨765, 781, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_118 :
    m7a_21bbaa_odBoxOk 3
      ⟨781, 797, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_119 :
    m7a_21bbaa_odBoxOk 3
      ⟨797, 813, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_120 :
    m7a_21bbaa_odBoxOk 3
      ⟨813, 829, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_121 :
    m7a_21bbaa_odBoxOk 3
      ⟨829, 845, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_122 :
    m7a_21bbaa_odBoxOk 3
      ⟨845, 861, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_123 :
    m7a_21bbaa_odBoxOk 3
      ⟨861, 877, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_124 :
    m7a_21bbaa_odBoxOk 3
      ⟨877, 909, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_125 :
    m7a_21bbaa_odBoxOk 3
      ⟨909, 941, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_126 :
    m7a_21bbaa_odBoxOk 3
      ⟨941, 973, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_127 :
    m7a_21bbaa_odBoxOk 3
      ⟨973, 1005, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_128 :
    m7a_21bbaa_odBoxOk 3
      ⟨1005, 1037, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_129 :
    m7a_21bbaa_odBoxOk 3
      ⟨1037, 1069, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_130 :
    m7a_21bbaa_odBoxOk 3
      ⟨1069, 1101, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_131 :
    m7a_21bbaa_odBoxOk 3
      ⟨1101, 1133, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_132 :
    m7a_21bbaa_odBoxOk 3
      ⟨1133, 1165, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_133 :
    m7a_21bbaa_odBoxOk 3
      ⟨1165, 1197, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_134 :
    m7a_21bbaa_odBoxOk 3
      ⟨1197, 1229, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_135 :
    m7a_21bbaa_odBoxOk 3
      ⟨1229, 1261, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_136 :
    m7a_21bbaa_odBoxOk 3
      ⟨1261, 1325, 64, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_137 :
    m7a_21bbaa_odBoxOk 3
      ⟨1325, 1389, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_138 :
    m7a_21bbaa_odBoxOk 3
      ⟨1389, 1453, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_139 :
    m7a_21bbaa_odBoxOk 3
      ⟨1453, 1517, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_140 :
    m7a_21bbaa_odBoxOk 3
      ⟨1517, 1581, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_141 :
    m7a_21bbaa_odBoxOk 3
      ⟨1581, 1645, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_142 :
    m7a_21bbaa_odBoxOk 3
      ⟨1645, 1709, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_143 :
    m7a_21bbaa_odBoxOk 3
      ⟨1709, 1773, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_144 :
    m7a_21bbaa_odBoxOk 3
      ⟨1773, 1837, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_145 :
    m7a_21bbaa_odBoxOk 3
      ⟨1837, 1901, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_146 :
    m7a_21bbaa_odBoxOk 3
      ⟨1901, 1965, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_147 :
    m7a_21bbaa_odBoxOk 3
      ⟨1965, 2029, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_148 :
    m7a_21bbaa_odBoxOk 3
      ⟨2029, 2157, 64, 17, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_149 :
    m7a_21bbaa_odBoxOk 3
      ⟨2157, 2285, 64, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_150 :
    m7a_21bbaa_odBoxOk 3
      ⟨2285, 2413, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_151 :
    m7a_21bbaa_odBoxOk 3
      ⟨2413, 2541, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_152 :
    m7a_21bbaa_odBoxOk 3
      ⟨2541, 2669, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_153 :
    m7a_21bbaa_odBoxOk 3
      ⟨2669, 2797, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_154 :
    m7a_21bbaa_odBoxOk 3
      ⟨2797, 2925, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_155 :
    m7a_21bbaa_odBoxOk 3
      ⟨2925, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_21bbaa_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_21bbaa_pPos m7a_21bbaa_pNeg m7a_21bbaa_pPosCol m7a_21bbaa_pNegCol
      4114 4117 9740 9750 8000 3
      48 1
      409 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_21bbaa_pPos m7a_21bbaa_pNeg m7a_21bbaa_pPosCol m7a_21bbaa_pNegCol
      4114 4117 9740 9750 8000 3
      48 1
      4 1 (m7a_21bbaa_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_59 <|
  hr
private theorem m7a_21bbaa_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_21bbaa_pPos m7a_21bbaa_pNeg m7a_21bbaa_pPosCol m7a_21bbaa_pNegCol
      4114 4117 9740 9750 8000 3
      48 1
      813 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_21bbaa_pPos m7a_21bbaa_pNeg m7a_21bbaa_pPosCol m7a_21bbaa_pNegCol
      4114 4117 9740 9750 8000 3
      48 1
      409 64 (m7a_21bbaa_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_119 <|
  hr
private theorem m7a_21bbaa_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_21bbaa_pPos m7a_21bbaa_pNeg m7a_21bbaa_pPosCol m7a_21bbaa_pNegCol
      4114 4117 9740 9750 8000 3
      48 1
      813 64 m7a_21bbaa_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_21bbaa_od3_155 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_21bbaa_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_21bbaa_pPos m7a_21bbaa_pNeg m7a_21bbaa_pPosCol m7a_21bbaa_pNegCol
      4114 4117 9740 9750 8000 3
      48 1
      4 1 m7a_21bbaa_od3_boxes = true :=
  m7a_21bbaa_od3_ok_s0 <|
  m7a_21bbaa_od3_ok_s1 <|
  m7a_21bbaa_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
