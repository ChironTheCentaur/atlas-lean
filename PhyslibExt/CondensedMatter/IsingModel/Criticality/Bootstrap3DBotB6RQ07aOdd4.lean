/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RQ07aCore

/-!
# Mixed Odd Chunk 4 for `[0.51735,0.517525]x[1.3962,1.3964]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b6rq_07a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rq_07a_od4_0 :
    b6rq_07a_odBoxOk 4
      ⟨160, 161, 32, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_1 :
    b6rq_07a_odBoxOk 4
      ⟨161, 163, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_2 :
    b6rq_07a_odBoxOk 4
      ⟨163, 165, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_3 :
    b6rq_07a_odBoxOk 4
      ⟨165, 169, 32, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_4 :
    b6rq_07a_odBoxOk 4
      ⟨169, 173, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_5 :
    b6rq_07a_odBoxOk 4
      ⟨173, 177, 32, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_6 :
    b6rq_07a_odBoxOk 4
      ⟨177, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_7 :
    b6rq_07a_odBoxOk 4
      ⟨179, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_8 :
    b6rq_07a_odBoxOk 4
      ⟨181, 183, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_9 :
    b6rq_07a_odBoxOk 4
      ⟨183, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_10 :
    b6rq_07a_odBoxOk 4
      ⟨185, 187, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_11 :
    b6rq_07a_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_12 :
    b6rq_07a_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_13 :
    b6rq_07a_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_14 :
    b6rq_07a_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_15 :
    b6rq_07a_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_16 :
    b6rq_07a_odBoxOk 4
      ⟨192, 193, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_17 :
    b6rq_07a_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_18 :
    b6rq_07a_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_19 :
    b6rq_07a_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_20 :
    b6rq_07a_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_21 :
    b6rq_07a_odBoxOk 4
      ⟨390, 391, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_22 :
    b6rq_07a_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_23 :
    b6rq_07a_odBoxOk 4
      ⟨783, 784, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_24 :
    b6rq_07a_odBoxOk 4
      ⟨784, 785, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_25 :
    b6rq_07a_odBoxOk 4
      ⟨785, 786, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_26 :
    b6rq_07a_odBoxOk 4
      ⟨786, 787, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_27 :
    b6rq_07a_odBoxOk 4
      ⟨787, 788, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_28 :
    b6rq_07a_odBoxOk 4
      ⟨394, 395, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_29 :
    b6rq_07a_odBoxOk 4
      ⟨395, 396, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_30 :
    b6rq_07a_odBoxOk 4
      ⟨396, 397, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_31 :
    b6rq_07a_odBoxOk 4
      ⟨397, 398, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_32 :
    b6rq_07a_odBoxOk 4
      ⟨199, 200, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_33 :
    b6rq_07a_odBoxOk 4
      ⟨200, 201, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_34 :
    b6rq_07a_odBoxOk 4
      ⟨201, 202, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_35 :
    b6rq_07a_odBoxOk 4
      ⟨202, 203, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_36 :
    b6rq_07a_odBoxOk 4
      ⟨203, 204, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_37 :
    b6rq_07a_odBoxOk 4
      ⟨102, 103, 16, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_38 :
    b6rq_07a_odBoxOk 4
      ⟨103, 104, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_39 :
    b6rq_07a_odBoxOk 4
      ⟨104, 105, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_40 :
    b6rq_07a_odBoxOk 4
      ⟨105, 106, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_41 :
    b6rq_07a_odBoxOk 4
      ⟨106, 107, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_42 :
    b6rq_07a_odBoxOk 4
      ⟨107, 108, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_43 :
    b6rq_07a_odBoxOk 4
      ⟨108, 109, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_44 :
    b6rq_07a_odBoxOk 4
      ⟨109, 110, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_45 :
    b6rq_07a_odBoxOk 4
      ⟨55, 56, 8, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_46 :
    b6rq_07a_odBoxOk 4
      ⟨56, 57, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_47 :
    b6rq_07a_odBoxOk 4
      ⟨57, 58, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_48 :
    b6rq_07a_odBoxOk 4
      ⟨58, 59, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_49 :
    b6rq_07a_odBoxOk 4
      ⟨59, 60, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_50 :
    b6rq_07a_odBoxOk 4
      ⟨60, 61, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_51 :
    b6rq_07a_odBoxOk 4
      ⟨61, 62, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_52 :
    b6rq_07a_odBoxOk 4
      ⟨62, 63, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_53 :
    b6rq_07a_odBoxOk 4
      ⟨63, 64, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_54 :
    b6rq_07a_odBoxOk 4
      ⟨64, 65, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_55 :
    b6rq_07a_odBoxOk 4
      ⟨65, 66, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_56 :
    b6rq_07a_odBoxOk 4
      ⟨66, 67, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_57 :
    b6rq_07a_odBoxOk 4
      ⟨67, 68, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_58 :
    b6rq_07a_odBoxOk 4
      ⟨68, 69, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_59 :
    b6rq_07a_odBoxOk 4
      ⟨69, 70, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_60 :
    b6rq_07a_odBoxOk 4
      ⟨70, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_61 :
    b6rq_07a_odBoxOk 4
      ⟨71, 72, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_62 :
    b6rq_07a_odBoxOk 4
      ⟨72, 73, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_63 :
    b6rq_07a_odBoxOk 4
      ⟨73, 74, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_64 :
    b6rq_07a_odBoxOk 4
      ⟨74, 75, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_65 :
    b6rq_07a_odBoxOk 4
      ⟨75, 76, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_66 :
    b6rq_07a_odBoxOk 4
      ⟨76, 77, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_67 :
    b6rq_07a_odBoxOk 4
      ⟨77, 78, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_68 :
    b6rq_07a_odBoxOk 4
      ⟨78, 79, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_69 :
    b6rq_07a_odBoxOk 4
      ⟨79, 80, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_70 :
    b6rq_07a_odBoxOk 4
      ⟨160, 161, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_71 :
    b6rq_07a_odBoxOk 4
      ⟨161, 162, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_72 :
    b6rq_07a_odBoxOk 4
      ⟨162, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_73 :
    b6rq_07a_odBoxOk 4
      ⟨163, 164, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_74 :
    b6rq_07a_odBoxOk 4
      ⟨164, 165, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_75 :
    b6rq_07a_odBoxOk 4
      ⟨165, 166, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_76 :
    b6rq_07a_odBoxOk 4
      ⟨166, 167, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_77 :
    b6rq_07a_odBoxOk 4
      ⟨167, 168, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_78 :
    b6rq_07a_odBoxOk 4
      ⟨168, 169, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_79 :
    b6rq_07a_odBoxOk 4
      ⟨169, 170, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_80 :
    b6rq_07a_odBoxOk 4
      ⟨170, 171, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_81 :
    b6rq_07a_odBoxOk 4
      ⟨171, 172, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_82 :
    b6rq_07a_odBoxOk 4
      ⟨172, 173, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_83 :
    b6rq_07a_odBoxOk 4
      ⟨346, 347, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_84 :
    b6rq_07a_odBoxOk 4
      ⟨347, 348, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_85 :
    b6rq_07a_odBoxOk 4
      ⟨348, 349, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_86 :
    b6rq_07a_odBoxOk 4
      ⟨349, 350, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_87 :
    b6rq_07a_odBoxOk 4
      ⟨350, 351, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_88 :
    b6rq_07a_odBoxOk 4
      ⟨351, 352, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_89 :
    b6rq_07a_odBoxOk 4
      ⟨352, 353, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_90 :
    b6rq_07a_odBoxOk 4
      ⟨353, 354, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_91 :
    b6rq_07a_odBoxOk 4
      ⟨354, 355, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_92 :
    b6rq_07a_odBoxOk 4
      ⟨355, 356, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_93 :
    b6rq_07a_odBoxOk 4
      ⟨356, 357, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_94 :
    b6rq_07a_odBoxOk 4
      ⟨357, 359, 32, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_95 :
    b6rq_07a_odBoxOk 4
      ⟨359, 361, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_96 :
    b6rq_07a_odBoxOk 4
      ⟨361, 363, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_97 :
    b6rq_07a_odBoxOk 4
      ⟨363, 365, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_98 :
    b6rq_07a_odBoxOk 4
      ⟨365, 367, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_99 :
    b6rq_07a_odBoxOk 4
      ⟨367, 369, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_100 :
    b6rq_07a_odBoxOk 4
      ⟨369, 371, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_101 :
    b6rq_07a_odBoxOk 4
      ⟨371, 373, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_102 :
    b6rq_07a_odBoxOk 4
      ⟨373, 375, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_103 :
    b6rq_07a_odBoxOk 4
      ⟨375, 377, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_104 :
    b6rq_07a_odBoxOk 4
      ⟨377, 381, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_105 :
    b6rq_07a_odBoxOk 4
      ⟨381, 385, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_106 :
    b6rq_07a_odBoxOk 4
      ⟨385, 389, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_107 :
    b6rq_07a_odBoxOk 4
      ⟨389, 393, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_108 :
    b6rq_07a_odBoxOk 4
      ⟨393, 397, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_109 :
    b6rq_07a_odBoxOk 4
      ⟨397, 401, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_110 :
    b6rq_07a_odBoxOk 4
      ⟨401, 405, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_111 :
    b6rq_07a_odBoxOk 4
      ⟨405, 409, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_112 :
    b6rq_07a_odBoxOk 4
      ⟨409, 413, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_113 :
    b6rq_07a_odBoxOk 4
      ⟨413, 417, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_114 :
    b6rq_07a_odBoxOk 4
      ⟨417, 421, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_115 :
    b6rq_07a_odBoxOk 4
      ⟨421, 429, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_116 :
    b6rq_07a_odBoxOk 4
      ⟨429, 437, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_117 :
    b6rq_07a_odBoxOk 4
      ⟨437, 445, 32, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_118 :
    b6rq_07a_odBoxOk 4
      ⟨445, 453, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_119 :
    b6rq_07a_odBoxOk 4
      ⟨453, 461, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_120 :
    b6rq_07a_odBoxOk 4
      ⟨461, 469, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_121 :
    b6rq_07a_odBoxOk 4
      ⟨469, 477, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_122 :
    b6rq_07a_odBoxOk 4
      ⟨477, 485, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_123 :
    b6rq_07a_odBoxOk 4
      ⟨485, 493, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_124 :
    b6rq_07a_odBoxOk 4
      ⟨493, 501, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_125 :
    b6rq_07a_odBoxOk 4
      ⟨501, 509, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_126 :
    b6rq_07a_odBoxOk 4
      ⟨509, 517, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_127 :
    b6rq_07a_odBoxOk 4
      ⟨517, 533, 32, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_128 :
    b6rq_07a_odBoxOk 4
      ⟨533, 549, 32, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_129 :
    b6rq_07a_odBoxOk 4
      ⟨549, 565, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_130 :
    b6rq_07a_odBoxOk 4
      ⟨565, 581, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_131 :
    b6rq_07a_odBoxOk 4
      ⟨581, 597, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_132 :
    b6rq_07a_odBoxOk 4
      ⟨597, 613, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_133 :
    b6rq_07a_odBoxOk 4
      ⟨613, 629, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_134 :
    b6rq_07a_odBoxOk 4
      ⟨629, 645, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_135 :
    b6rq_07a_odBoxOk 4
      ⟨645, 661, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_136 :
    b6rq_07a_odBoxOk 4
      ⟨661, 677, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_137 :
    b6rq_07a_odBoxOk 4
      ⟨677, 693, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_138 :
    b6rq_07a_odBoxOk 4
      ⟨693, 709, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_139 :
    b6rq_07a_odBoxOk 4
      ⟨709, 725, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_140 :
    b6rq_07a_odBoxOk 4
      ⟨725, 741, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_141 :
    b6rq_07a_odBoxOk 4
      ⟨741, 773, 32, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_142 :
    b6rq_07a_odBoxOk 4
      ⟨773, 805, 32, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_143 :
    b6rq_07a_odBoxOk 4
      ⟨805, 837, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_144 :
    b6rq_07a_odBoxOk 4
      ⟨837, 869, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_145 :
    b6rq_07a_odBoxOk 4
      ⟨869, 901, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_146 :
    b6rq_07a_odBoxOk 4
      ⟨901, 933, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_147 :
    b6rq_07a_odBoxOk 4
      ⟨933, 965, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_148 :
    b6rq_07a_odBoxOk 4
      ⟨965, 997, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_149 :
    b6rq_07a_odBoxOk 4
      ⟨997, 1029, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_150 :
    b6rq_07a_odBoxOk 4
      ⟨1029, 1061, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_151 :
    b6rq_07a_odBoxOk 4
      ⟨1061, 1093, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_152 :
    b6rq_07a_odBoxOk 4
      ⟨1093, 1125, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_153 :
    b6rq_07a_odBoxOk 4
      ⟨1125, 1157, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_154 :
    b6rq_07a_odBoxOk 4
      ⟨1157, 1189, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_155 :
    b6rq_07a_odBoxOk 4
      ⟨1189, 1221, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_156 :
    b6rq_07a_odBoxOk 4
      ⟨1221, 1285, 32, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_157 :
    b6rq_07a_odBoxOk 4
      ⟨1285, 1349, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_158 :
    b6rq_07a_odBoxOk 4
      ⟨1349, 1413, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_159 :
    b6rq_07a_odBoxOk 4
      ⟨2826, 2949, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_160 :
    b6rq_07a_odBoxOk 4
      ⟨2949, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_07a_pPos b6rq_07a_pNeg b6rq_07a_pPosCol b6rq_07a_pNegCol
      20694 20701 55848 55856 40000 4
      48 1
      70 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_07a_pPos b6rq_07a_pNeg b6rq_07a_pPosCol b6rq_07a_pNegCol
      20694 20701 55848 55856 40000 4
      48 1
      5 1 (b6rq_07a_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_59 <|
  hr
private theorem b6rq_07a_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_07a_pPos b6rq_07a_pNeg b6rq_07a_pPosCol b6rq_07a_pNegCol
      20694 20701 55848 55856 40000 4
      48 1
      461 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_07a_pPos b6rq_07a_pNeg b6rq_07a_pPosCol b6rq_07a_pNegCol
      20694 20701 55848 55856 40000 4
      48 1
      70 8 (b6rq_07a_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_119 <|
  hr
private theorem b6rq_07a_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_07a_pPos b6rq_07a_pNeg b6rq_07a_pPosCol b6rq_07a_pNegCol
      20694 20701 55848 55856 40000 4
      48 1
      461 32 b6rq_07a_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od4_160 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6rq_07a_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_07a_pPos b6rq_07a_pNeg b6rq_07a_pPosCol b6rq_07a_pNegCol
      20694 20701 55848 55856 40000 4
      48 1
      5 1 b6rq_07a_od4_boxes = true :=
  b6rq_07a_od4_ok_s0 <|
  b6rq_07a_od4_ok_s1 <|
  b6rq_07a_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
