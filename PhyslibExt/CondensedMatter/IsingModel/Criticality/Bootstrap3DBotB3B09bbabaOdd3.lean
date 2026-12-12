/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbabaCore

/-!
# Mixed Odd Chunk 3 for `[0.517,0.51735]x[1.31925,1.32]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b3b_09bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_09bbaba_od3_0 :
    b3b_09bbaba_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_1 :
    b3b_09bbaba_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_2 :
    b3b_09bbaba_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_3 :
    b3b_09bbaba_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_4 :
    b3b_09bbaba_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_5 :
    b3b_09bbaba_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_6 :
    b3b_09bbaba_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_7 :
    b3b_09bbaba_odBoxOk 3
      ⟨135, 136, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_8 :
    b3b_09bbaba_odBoxOk 3
      ⟨136, 137, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_9 :
    b3b_09bbaba_odBoxOk 3
      ⟨137, 138, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_10 :
    b3b_09bbaba_odBoxOk 3
      ⟨138, 139, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_11 :
    b3b_09bbaba_odBoxOk 3
      ⟨139, 140, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_12 :
    b3b_09bbaba_odBoxOk 3
      ⟨280, 281, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_13 :
    b3b_09bbaba_odBoxOk 3
      ⟨281, 282, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_14 :
    b3b_09bbaba_odBoxOk 3
      ⟨282, 283, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_15 :
    b3b_09bbaba_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_16 :
    b3b_09bbaba_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_17 :
    b3b_09bbaba_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_18 :
    b3b_09bbaba_odBoxOk 3
      ⟨286, 287, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_19 :
    b3b_09bbaba_odBoxOk 3
      ⟨287, 288, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_20 :
    b3b_09bbaba_odBoxOk 3
      ⟨288, 289, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_21 :
    b3b_09bbaba_odBoxOk 3
      ⟨289, 290, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_22 :
    b3b_09bbaba_odBoxOk 3
      ⟨290, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_23 :
    b3b_09bbaba_odBoxOk 3
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_24 :
    b3b_09bbaba_odBoxOk 3
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_25 :
    b3b_09bbaba_odBoxOk 3
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_26 :
    b3b_09bbaba_odBoxOk 3
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_27 :
    b3b_09bbaba_odBoxOk 3
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_28 :
    b3b_09bbaba_odBoxOk 3
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_29 :
    b3b_09bbaba_odBoxOk 3
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_30 :
    b3b_09bbaba_odBoxOk 3
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_31 :
    b3b_09bbaba_odBoxOk 3
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_32 :
    b3b_09bbaba_odBoxOk 3
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_33 :
    b3b_09bbaba_odBoxOk 3
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_34 :
    b3b_09bbaba_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_35 :
    b3b_09bbaba_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_36 :
    b3b_09bbaba_odBoxOk 3
      ⟨304, 305, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_37 :
    b3b_09bbaba_odBoxOk 3
      ⟨305, 307, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_38 :
    b3b_09bbaba_odBoxOk 3
      ⟨307, 309, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_39 :
    b3b_09bbaba_odBoxOk 3
      ⟨309, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_40 :
    b3b_09bbaba_odBoxOk 3
      ⟨311, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_41 :
    b3b_09bbaba_odBoxOk 3
      ⟨313, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_42 :
    b3b_09bbaba_odBoxOk 3
      ⟨315, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_43 :
    b3b_09bbaba_odBoxOk 3
      ⟨317, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_44 :
    b3b_09bbaba_odBoxOk 3
      ⟨319, 321, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_45 :
    b3b_09bbaba_odBoxOk 3
      ⟨321, 323, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_46 :
    b3b_09bbaba_odBoxOk 3
      ⟨323, 325, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_47 :
    b3b_09bbaba_odBoxOk 3
      ⟨325, 327, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_48 :
    b3b_09bbaba_odBoxOk 3
      ⟨327, 329, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_49 :
    b3b_09bbaba_odBoxOk 3
      ⟨329, 331, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_50 :
    b3b_09bbaba_odBoxOk 3
      ⟨331, 333, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_51 :
    b3b_09bbaba_odBoxOk 3
      ⟨333, 335, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_52 :
    b3b_09bbaba_odBoxOk 3
      ⟨335, 337, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_53 :
    b3b_09bbaba_odBoxOk 3
      ⟨337, 339, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_54 :
    b3b_09bbaba_odBoxOk 3
      ⟨339, 341, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_55 :
    b3b_09bbaba_odBoxOk 3
      ⟨341, 343, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_56 :
    b3b_09bbaba_odBoxOk 3
      ⟨343, 345, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_57 :
    b3b_09bbaba_odBoxOk 3
      ⟨345, 347, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_58 :
    b3b_09bbaba_odBoxOk 3
      ⟨347, 349, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_59 :
    b3b_09bbaba_odBoxOk 3
      ⟨349, 351, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_60 :
    b3b_09bbaba_odBoxOk 3
      ⟨351, 353, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_61 :
    b3b_09bbaba_odBoxOk 3
      ⟨353, 355, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_62 :
    b3b_09bbaba_odBoxOk 3
      ⟨355, 357, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_63 :
    b3b_09bbaba_odBoxOk 3
      ⟨357, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_64 :
    b3b_09bbaba_odBoxOk 3
      ⟨359, 361, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_65 :
    b3b_09bbaba_odBoxOk 3
      ⟨361, 363, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_66 :
    b3b_09bbaba_odBoxOk 3
      ⟨363, 365, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_67 :
    b3b_09bbaba_odBoxOk 3
      ⟨365, 367, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_68 :
    b3b_09bbaba_odBoxOk 3
      ⟨367, 369, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_69 :
    b3b_09bbaba_odBoxOk 3
      ⟨369, 371, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_70 :
    b3b_09bbaba_odBoxOk 3
      ⟨371, 373, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_71 :
    b3b_09bbaba_odBoxOk 3
      ⟨373, 377, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_72 :
    b3b_09bbaba_odBoxOk 3
      ⟨377, 381, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_73 :
    b3b_09bbaba_odBoxOk 3
      ⟨381, 385, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_74 :
    b3b_09bbaba_odBoxOk 3
      ⟨385, 389, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_75 :
    b3b_09bbaba_odBoxOk 3
      ⟨389, 393, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_76 :
    b3b_09bbaba_odBoxOk 3
      ⟨393, 397, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_77 :
    b3b_09bbaba_odBoxOk 3
      ⟨397, 401, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_78 :
    b3b_09bbaba_odBoxOk 3
      ⟨401, 405, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_79 :
    b3b_09bbaba_odBoxOk 3
      ⟨405, 409, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_80 :
    b3b_09bbaba_odBoxOk 3
      ⟨409, 413, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_81 :
    b3b_09bbaba_odBoxOk 3
      ⟨413, 417, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_82 :
    b3b_09bbaba_odBoxOk 3
      ⟨417, 421, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_83 :
    b3b_09bbaba_odBoxOk 3
      ⟨421, 425, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_84 :
    b3b_09bbaba_odBoxOk 3
      ⟨425, 429, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_85 :
    b3b_09bbaba_odBoxOk 3
      ⟨429, 433, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_86 :
    b3b_09bbaba_odBoxOk 3
      ⟨433, 437, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_87 :
    b3b_09bbaba_odBoxOk 3
      ⟨437, 441, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_88 :
    b3b_09bbaba_odBoxOk 3
      ⟨441, 445, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_89 :
    b3b_09bbaba_odBoxOk 3
      ⟨445, 449, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_90 :
    b3b_09bbaba_odBoxOk 3
      ⟨449, 453, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_91 :
    b3b_09bbaba_odBoxOk 3
      ⟨453, 457, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_92 :
    b3b_09bbaba_odBoxOk 3
      ⟨457, 461, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_93 :
    b3b_09bbaba_odBoxOk 3
      ⟨461, 465, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_94 :
    b3b_09bbaba_odBoxOk 3
      ⟨465, 469, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_95 :
    b3b_09bbaba_odBoxOk 3
      ⟨469, 473, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_96 :
    b3b_09bbaba_odBoxOk 3
      ⟨473, 477, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_97 :
    b3b_09bbaba_odBoxOk 3
      ⟨477, 481, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_98 :
    b3b_09bbaba_odBoxOk 3
      ⟨481, 485, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_99 :
    b3b_09bbaba_odBoxOk 3
      ⟨485, 489, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_100 :
    b3b_09bbaba_odBoxOk 3
      ⟨489, 493, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_101 :
    b3b_09bbaba_odBoxOk 3
      ⟨493, 501, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_102 :
    b3b_09bbaba_odBoxOk 3
      ⟨501, 509, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_103 :
    b3b_09bbaba_odBoxOk 3
      ⟨509, 517, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_104 :
    b3b_09bbaba_odBoxOk 3
      ⟨517, 525, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_105 :
    b3b_09bbaba_odBoxOk 3
      ⟨525, 533, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_106 :
    b3b_09bbaba_odBoxOk 3
      ⟨533, 541, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_107 :
    b3b_09bbaba_odBoxOk 3
      ⟨541, 549, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_108 :
    b3b_09bbaba_odBoxOk 3
      ⟨549, 557, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_109 :
    b3b_09bbaba_odBoxOk 3
      ⟨557, 565, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_110 :
    b3b_09bbaba_odBoxOk 3
      ⟨565, 573, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_111 :
    b3b_09bbaba_odBoxOk 3
      ⟨573, 581, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_112 :
    b3b_09bbaba_odBoxOk 3
      ⟨581, 589, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_113 :
    b3b_09bbaba_odBoxOk 3
      ⟨589, 597, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_114 :
    b3b_09bbaba_odBoxOk 3
      ⟨597, 605, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_115 :
    b3b_09bbaba_odBoxOk 3
      ⟨605, 613, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_116 :
    b3b_09bbaba_odBoxOk 3
      ⟨613, 621, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_117 :
    b3b_09bbaba_odBoxOk 3
      ⟨621, 629, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_118 :
    b3b_09bbaba_odBoxOk 3
      ⟨629, 637, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_119 :
    b3b_09bbaba_odBoxOk 3
      ⟨637, 645, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_120 :
    b3b_09bbaba_odBoxOk 3
      ⟨645, 661, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_121 :
    b3b_09bbaba_odBoxOk 3
      ⟨661, 677, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_122 :
    b3b_09bbaba_odBoxOk 3
      ⟨677, 693, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_123 :
    b3b_09bbaba_odBoxOk 3
      ⟨693, 709, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_124 :
    b3b_09bbaba_odBoxOk 3
      ⟨709, 725, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_125 :
    b3b_09bbaba_odBoxOk 3
      ⟨725, 741, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_126 :
    b3b_09bbaba_odBoxOk 3
      ⟨741, 757, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_127 :
    b3b_09bbaba_odBoxOk 3
      ⟨757, 773, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_128 :
    b3b_09bbaba_odBoxOk 3
      ⟨773, 789, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_129 :
    b3b_09bbaba_odBoxOk 3
      ⟨789, 805, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_130 :
    b3b_09bbaba_odBoxOk 3
      ⟨805, 821, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_131 :
    b3b_09bbaba_odBoxOk 3
      ⟨821, 853, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_132 :
    b3b_09bbaba_odBoxOk 3
      ⟨853, 885, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_133 :
    b3b_09bbaba_odBoxOk 3
      ⟨885, 917, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_134 :
    b3b_09bbaba_odBoxOk 3
      ⟨917, 949, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_135 :
    b3b_09bbaba_odBoxOk 3
      ⟨949, 981, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_136 :
    b3b_09bbaba_odBoxOk 3
      ⟨981, 1013, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_137 :
    b3b_09bbaba_odBoxOk 3
      ⟨1013, 1045, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_138 :
    b3b_09bbaba_odBoxOk 3
      ⟨1045, 1077, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_139 :
    b3b_09bbaba_odBoxOk 3
      ⟨1077, 1109, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_140 :
    b3b_09bbaba_odBoxOk 3
      ⟨1109, 1141, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_141 :
    b3b_09bbaba_odBoxOk 3
      ⟨1141, 1205, 64, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_142 :
    b3b_09bbaba_odBoxOk 3
      ⟨1205, 1269, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_143 :
    b3b_09bbaba_odBoxOk 3
      ⟨1269, 1333, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_144 :
    b3b_09bbaba_odBoxOk 3
      ⟨1333, 1397, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_145 :
    b3b_09bbaba_odBoxOk 3
      ⟨1397, 1461, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_146 :
    b3b_09bbaba_odBoxOk 3
      ⟨1461, 1525, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_147 :
    b3b_09bbaba_odBoxOk 3
      ⟨1525, 1589, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_148 :
    b3b_09bbaba_odBoxOk 3
      ⟨1589, 1653, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_149 :
    b3b_09bbaba_odBoxOk 3
      ⟨1653, 1717, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_150 :
    b3b_09bbaba_odBoxOk 3
      ⟨1717, 1781, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_151 :
    b3b_09bbaba_odBoxOk 3
      ⟨1781, 1909, 64, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_152 :
    b3b_09bbaba_odBoxOk 3
      ⟨1909, 2037, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_153 :
    b3b_09bbaba_odBoxOk 3
      ⟨2037, 2165, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_154 :
    b3b_09bbaba_odBoxOk 3
      ⟨2165, 2293, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_155 :
    b3b_09bbaba_odBoxOk 3
      ⟨2293, 2421, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_156 :
    b3b_09bbaba_odBoxOk 3
      ⟨2421, 2549, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_157 :
    b3b_09bbaba_odBoxOk 3
      ⟨2549, 2677, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_158 :
    b3b_09bbaba_odBoxOk 3
      ⟨2677, 2805, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_159 :
    b3b_09bbaba_odBoxOk 3
      ⟨2805, 2933, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_160 :
    b3b_09bbaba_odBoxOk 3
      ⟨2933, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbaba_pPos b3b_09bbaba_pNeg b3b_09bbaba_pPosCol b3b_09bbaba_pNegCol
      10340 10347 26385 26400 20000 3
      48 1
      351 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbaba_pPos b3b_09bbaba_pNeg b3b_09bbaba_pPosCol b3b_09bbaba_pNegCol
      10340 10347 26385 26400 20000 3
      48 1
      4 1 (b3b_09bbaba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_59 <|
  hr
private theorem b3b_09bbaba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbaba_pPos b3b_09bbaba_pNeg b3b_09bbaba_pPosCol b3b_09bbaba_pNegCol
      10340 10347 26385 26400 20000 3
      48 1
      645 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbaba_pPos b3b_09bbaba_pNeg b3b_09bbaba_pPosCol b3b_09bbaba_pNegCol
      10340 10347 26385 26400 20000 3
      48 1
      351 64 (b3b_09bbaba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_119 <|
  hr
private theorem b3b_09bbaba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbaba_pPos b3b_09bbaba_pNeg b3b_09bbaba_pPosCol b3b_09bbaba_pNegCol
      10340 10347 26385 26400 20000 3
      48 1
      645 64 b3b_09bbaba_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od3_160 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3b_09bbaba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbaba_pPos b3b_09bbaba_pNeg b3b_09bbaba_pPosCol b3b_09bbaba_pNegCol
      10340 10347 26385 26400 20000 3
      48 1
      4 1 b3b_09bbaba_od3_boxes = true :=
  b3b_09bbaba_od3_ok_s0 <|
  b3b_09bbaba_od3_ok_s1 <|
  b3b_09bbaba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
