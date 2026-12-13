/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB6AS00aCore

/-!
# Mixed Odd Chunk 4 for `[0.5177,0.51805]x[1.392,1.3925]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b6as_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6as_00a_od4_0 :
    b6as_00a_odBoxOk 4
      ⟨320, 321, 64, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_1 :
    b6as_00a_odBoxOk 4
      ⟨321, 323, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_2 :
    b6as_00a_odBoxOk 4
      ⟨323, 327, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_3 :
    b6as_00a_odBoxOk 4
      ⟨327, 331, 64, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_4 :
    b6as_00a_odBoxOk 4
      ⟨331, 339, 64, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_5 :
    b6as_00a_odBoxOk 4
      ⟨339, 347, 64, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_6 :
    b6as_00a_odBoxOk 4
      ⟨347, 351, 64, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_7 :
    b6as_00a_odBoxOk 4
      ⟨351, 355, 64, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_8 :
    b6as_00a_odBoxOk 4
      ⟨355, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_9 :
    b6as_00a_odBoxOk 4
      ⟨359, 363, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_10 :
    b6as_00a_odBoxOk 4
      ⟨363, 367, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_11 :
    b6as_00a_odBoxOk 4
      ⟨367, 371, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_12 :
    b6as_00a_odBoxOk 4
      ⟨371, 375, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_13 :
    b6as_00a_odBoxOk 4
      ⟨375, 377, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_14 :
    b6as_00a_odBoxOk 4
      ⟨377, 379, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_15 :
    b6as_00a_odBoxOk 4
      ⟨379, 381, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_16 :
    b6as_00a_odBoxOk 4
      ⟨381, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_17 :
    b6as_00a_odBoxOk 4
      ⟨383, 385, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_18 :
    b6as_00a_odBoxOk 4
      ⟨385, 387, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_19 :
    b6as_00a_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_20 :
    b6as_00a_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_21 :
    b6as_00a_odBoxOk 4
      ⟨389, 390, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_22 :
    b6as_00a_odBoxOk 4
      ⟨390, 391, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_23 :
    b6as_00a_odBoxOk 4
      ⟨391, 392, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_24 :
    b6as_00a_odBoxOk 4
      ⟨392, 393, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_25 :
    b6as_00a_odBoxOk 4
      ⟨393, 394, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_26 :
    b6as_00a_odBoxOk 4
      ⟨394, 395, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_27 :
    b6as_00a_odBoxOk 4
      ⟨395, 396, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_28 :
    b6as_00a_odBoxOk 4
      ⟨396, 397, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_29 :
    b6as_00a_odBoxOk 4
      ⟨397, 398, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_30 :
    b6as_00a_odBoxOk 4
      ⟨199, 200, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_31 :
    b6as_00a_odBoxOk 4
      ⟨200, 201, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_32 :
    b6as_00a_odBoxOk 4
      ⟨201, 202, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_33 :
    b6as_00a_odBoxOk 4
      ⟨202, 203, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_34 :
    b6as_00a_odBoxOk 4
      ⟨203, 204, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_35 :
    b6as_00a_odBoxOk 4
      ⟨102, 103, 16, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_36 :
    b6as_00a_odBoxOk 4
      ⟨103, 104, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_37 :
    b6as_00a_odBoxOk 4
      ⟨104, 105, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_38 :
    b6as_00a_odBoxOk 4
      ⟨105, 106, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_39 :
    b6as_00a_odBoxOk 4
      ⟨106, 107, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_40 :
    b6as_00a_odBoxOk 4
      ⟨107, 108, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_41 :
    b6as_00a_odBoxOk 4
      ⟨108, 109, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_42 :
    b6as_00a_odBoxOk 4
      ⟨109, 110, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_43 :
    b6as_00a_odBoxOk 4
      ⟨55, 56, 8, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_44 :
    b6as_00a_odBoxOk 4
      ⟨56, 57, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_45 :
    b6as_00a_odBoxOk 4
      ⟨57, 58, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_46 :
    b6as_00a_odBoxOk 4
      ⟨58, 59, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_47 :
    b6as_00a_odBoxOk 4
      ⟨59, 60, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_48 :
    b6as_00a_odBoxOk 4
      ⟨60, 61, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_49 :
    b6as_00a_odBoxOk 4
      ⟨61, 62, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_50 :
    b6as_00a_odBoxOk 4
      ⟨62, 63, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_51 :
    b6as_00a_odBoxOk 4
      ⟨63, 64, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_52 :
    b6as_00a_odBoxOk 4
      ⟨64, 65, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_53 :
    b6as_00a_odBoxOk 4
      ⟨65, 66, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_54 :
    b6as_00a_odBoxOk 4
      ⟨66, 67, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_55 :
    b6as_00a_odBoxOk 4
      ⟨67, 68, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_56 :
    b6as_00a_odBoxOk 4
      ⟨68, 69, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_57 :
    b6as_00a_odBoxOk 4
      ⟨69, 70, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_58 :
    b6as_00a_odBoxOk 4
      ⟨70, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_59 :
    b6as_00a_odBoxOk 4
      ⟨71, 72, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_60 :
    b6as_00a_odBoxOk 4
      ⟨72, 73, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_61 :
    b6as_00a_odBoxOk 4
      ⟨73, 74, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_62 :
    b6as_00a_odBoxOk 4
      ⟨74, 75, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_63 :
    b6as_00a_odBoxOk 4
      ⟨75, 76, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_64 :
    b6as_00a_odBoxOk 4
      ⟨76, 77, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_65 :
    b6as_00a_odBoxOk 4
      ⟨77, 78, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_66 :
    b6as_00a_odBoxOk 4
      ⟨78, 79, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_67 :
    b6as_00a_odBoxOk 4
      ⟨79, 80, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_68 :
    b6as_00a_odBoxOk 4
      ⟨80, 81, 8, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_69 :
    b6as_00a_odBoxOk 4
      ⟨162, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_70 :
    b6as_00a_odBoxOk 4
      ⟨163, 164, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_71 :
    b6as_00a_odBoxOk 4
      ⟨164, 165, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_72 :
    b6as_00a_odBoxOk 4
      ⟨165, 166, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_73 :
    b6as_00a_odBoxOk 4
      ⟨166, 167, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_74 :
    b6as_00a_odBoxOk 4
      ⟨167, 168, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_75 :
    b6as_00a_odBoxOk 4
      ⟨168, 169, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_76 :
    b6as_00a_odBoxOk 4
      ⟨169, 170, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_77 :
    b6as_00a_odBoxOk 4
      ⟨170, 171, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_78 :
    b6as_00a_odBoxOk 4
      ⟨171, 172, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_79 :
    b6as_00a_odBoxOk 4
      ⟨172, 173, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_80 :
    b6as_00a_odBoxOk 4
      ⟨346, 347, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_81 :
    b6as_00a_odBoxOk 4
      ⟨347, 348, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_82 :
    b6as_00a_odBoxOk 4
      ⟨348, 349, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_83 :
    b6as_00a_odBoxOk 4
      ⟨349, 350, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_84 :
    b6as_00a_odBoxOk 4
      ⟨350, 351, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_85 :
    b6as_00a_odBoxOk 4
      ⟨351, 352, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_86 :
    b6as_00a_odBoxOk 4
      ⟨352, 353, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_87 :
    b6as_00a_odBoxOk 4
      ⟨353, 354, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_88 :
    b6as_00a_odBoxOk 4
      ⟨354, 355, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_89 :
    b6as_00a_odBoxOk 4
      ⟨355, 356, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_90 :
    b6as_00a_odBoxOk 4
      ⟨178, 179, 16, 37, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_91 :
    b6as_00a_odBoxOk 4
      ⟨179, 180, 16, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_92 :
    b6as_00a_odBoxOk 4
      ⟨180, 181, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_93 :
    b6as_00a_odBoxOk 4
      ⟨181, 182, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_94 :
    b6as_00a_odBoxOk 4
      ⟨182, 183, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_95 :
    b6as_00a_odBoxOk 4
      ⟨183, 184, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_96 :
    b6as_00a_odBoxOk 4
      ⟨184, 185, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_97 :
    b6as_00a_odBoxOk 4
      ⟨185, 186, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_98 :
    b6as_00a_odBoxOk 4
      ⟨186, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_99 :
    b6as_00a_odBoxOk 4
      ⟨187, 189, 16, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_100 :
    b6as_00a_odBoxOk 4
      ⟨189, 191, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_101 :
    b6as_00a_odBoxOk 4
      ⟨191, 193, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_102 :
    b6as_00a_odBoxOk 4
      ⟨193, 195, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_103 :
    b6as_00a_odBoxOk 4
      ⟨195, 197, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_104 :
    b6as_00a_odBoxOk 4
      ⟨197, 199, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_105 :
    b6as_00a_odBoxOk 4
      ⟨199, 201, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_106 :
    b6as_00a_odBoxOk 4
      ⟨201, 203, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_107 :
    b6as_00a_odBoxOk 4
      ⟨203, 205, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_108 :
    b6as_00a_odBoxOk 4
      ⟨205, 207, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_109 :
    b6as_00a_odBoxOk 4
      ⟨207, 211, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_110 :
    b6as_00a_odBoxOk 4
      ⟨211, 215, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_111 :
    b6as_00a_odBoxOk 4
      ⟨215, 219, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_112 :
    b6as_00a_odBoxOk 4
      ⟨219, 223, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_113 :
    b6as_00a_odBoxOk 4
      ⟨223, 227, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_114 :
    b6as_00a_odBoxOk 4
      ⟨227, 231, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_115 :
    b6as_00a_odBoxOk 4
      ⟨231, 235, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_116 :
    b6as_00a_odBoxOk 4
      ⟨235, 239, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_117 :
    b6as_00a_odBoxOk 4
      ⟨239, 243, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_118 :
    b6as_00a_odBoxOk 4
      ⟨243, 247, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_119 :
    b6as_00a_odBoxOk 4
      ⟨247, 251, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_120 :
    b6as_00a_odBoxOk 4
      ⟨251, 255, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_121 :
    b6as_00a_odBoxOk 4
      ⟨255, 263, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_122 :
    b6as_00a_odBoxOk 4
      ⟨263, 271, 16, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_123 :
    b6as_00a_odBoxOk 4
      ⟨271, 279, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_124 :
    b6as_00a_odBoxOk 4
      ⟨279, 287, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_125 :
    b6as_00a_odBoxOk 4
      ⟨287, 295, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_126 :
    b6as_00a_odBoxOk 4
      ⟨295, 303, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_127 :
    b6as_00a_odBoxOk 4
      ⟨303, 311, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_128 :
    b6as_00a_odBoxOk 4
      ⟨311, 319, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_129 :
    b6as_00a_odBoxOk 4
      ⟨319, 327, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_130 :
    b6as_00a_odBoxOk 4
      ⟨327, 335, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_131 :
    b6as_00a_odBoxOk 4
      ⟨335, 343, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_132 :
    b6as_00a_odBoxOk 4
      ⟨343, 351, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_133 :
    b6as_00a_odBoxOk 4
      ⟨351, 359, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_134 :
    b6as_00a_odBoxOk 4
      ⟨359, 375, 16, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_135 :
    b6as_00a_odBoxOk 4
      ⟨375, 391, 16, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_136 :
    b6as_00a_odBoxOk 4
      ⟨391, 407, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_137 :
    b6as_00a_odBoxOk 4
      ⟨407, 423, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_138 :
    b6as_00a_odBoxOk 4
      ⟨423, 439, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_139 :
    b6as_00a_odBoxOk 4
      ⟨439, 455, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_140 :
    b6as_00a_odBoxOk 4
      ⟨455, 471, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_141 :
    b6as_00a_odBoxOk 4
      ⟨471, 487, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_142 :
    b6as_00a_odBoxOk 4
      ⟨487, 503, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_143 :
    b6as_00a_odBoxOk 4
      ⟨503, 519, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_144 :
    b6as_00a_odBoxOk 4
      ⟨519, 535, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_145 :
    b6as_00a_odBoxOk 4
      ⟨535, 551, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_146 :
    b6as_00a_odBoxOk 4
      ⟨551, 567, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_147 :
    b6as_00a_odBoxOk 4
      ⟨567, 583, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_148 :
    b6as_00a_odBoxOk 4
      ⟨583, 615, 16, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_149 :
    b6as_00a_odBoxOk 4
      ⟨615, 647, 16, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_150 :
    b6as_00a_odBoxOk 4
      ⟨647, 679, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_151 :
    b6as_00a_odBoxOk 4
      ⟨679, 711, 16, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_152 :
    b6as_00a_odBoxOk 4
      ⟨1422, 1479, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_153 :
    b6as_00a_odBoxOk 4
      ⟨1479, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00a_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00a_pPos b6as_00a_pNeg b6as_00a_pPosCol b6as_00a_pNegCol
      10354 10361 27840 27850 20000 4
      48 1
      72 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00a_pPos b6as_00a_pNeg b6as_00a_pPosCol b6as_00a_pNegCol
      10354 10361 27840 27850 20000 4
      48 1
      5 1 (b6as_00a_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_59 <|
  hr
private theorem b6as_00a_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00a_pPos b6as_00a_pNeg b6as_00a_pPosCol b6as_00a_pNegCol
      10354 10361 27840 27850 20000 4
      48 1
      251 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00a_pPos b6as_00a_pNeg b6as_00a_pPosCol b6as_00a_pNegCol
      10354 10361 27840 27850 20000 4
      48 1
      72 8 (b6as_00a_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_119 <|
  hr
private theorem b6as_00a_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00a_pPos b6as_00a_pNeg b6as_00a_pPosCol b6as_00a_pNegCol
      10354 10361 27840 27850 20000 4
      48 1
      251 16 b6as_00a_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00a_od4_153 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6as_00a_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00a_pPos b6as_00a_pNeg b6as_00a_pPosCol b6as_00a_pNegCol
      10354 10361 27840 27850 20000 4
      48 1
      5 1 b6as_00a_od4_boxes = true :=
  b6as_00a_od4_ok_s0 <|
  b6as_00a_od4_ok_s1 <|
  b6as_00a_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
