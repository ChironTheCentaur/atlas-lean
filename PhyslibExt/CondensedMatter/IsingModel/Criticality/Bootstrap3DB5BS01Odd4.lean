/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BS01Core

/-!
# Mixed Odd Chunk 4 for `[0.5177,0.5184]x[1.3915,1.392]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b5bs_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bs_01_od4_0 :
    b5bs_01_odBoxOk 4
      ⟨160, 161, 32, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_1 :
    b5bs_01_odBoxOk 4
      ⟨161, 163, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_2 :
    b5bs_01_odBoxOk 4
      ⟨163, 165, 32, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_3 :
    b5bs_01_odBoxOk 4
      ⟨165, 169, 32, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_4 :
    b5bs_01_odBoxOk 4
      ⟨169, 173, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_5 :
    b5bs_01_odBoxOk 4
      ⟨173, 177, 32, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_6 :
    b5bs_01_odBoxOk 4
      ⟨177, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_7 :
    b5bs_01_odBoxOk 4
      ⟨179, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_8 :
    b5bs_01_odBoxOk 4
      ⟨181, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_9 :
    b5bs_01_odBoxOk 4
      ⟨183, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_10 :
    b5bs_01_odBoxOk 4
      ⟨185, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_11 :
    b5bs_01_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_12 :
    b5bs_01_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_13 :
    b5bs_01_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_14 :
    b5bs_01_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_15 :
    b5bs_01_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_16 :
    b5bs_01_odBoxOk 4
      ⟨192, 193, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_17 :
    b5bs_01_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_18 :
    b5bs_01_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_19 :
    b5bs_01_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_20 :
    b5bs_01_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_21 :
    b5bs_01_odBoxOk 4
      ⟨390, 391, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_22 :
    b5bs_01_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_23 :
    b5bs_01_odBoxOk 4
      ⟨783, 784, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_24 :
    b5bs_01_odBoxOk 4
      ⟨784, 785, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_25 :
    b5bs_01_odBoxOk 4
      ⟨785, 786, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_26 :
    b5bs_01_odBoxOk 4
      ⟨786, 787, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_27 :
    b5bs_01_odBoxOk 4
      ⟨787, 788, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_28 :
    b5bs_01_odBoxOk 4
      ⟨394, 395, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_29 :
    b5bs_01_odBoxOk 4
      ⟨395, 396, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_30 :
    b5bs_01_odBoxOk 4
      ⟨396, 397, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_31 :
    b5bs_01_odBoxOk 4
      ⟨397, 398, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_32 :
    b5bs_01_odBoxOk 4
      ⟨199, 200, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_33 :
    b5bs_01_odBoxOk 4
      ⟨200, 201, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_34 :
    b5bs_01_odBoxOk 4
      ⟨201, 202, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_35 :
    b5bs_01_odBoxOk 4
      ⟨202, 203, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_36 :
    b5bs_01_odBoxOk 4
      ⟨203, 204, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_37 :
    b5bs_01_odBoxOk 4
      ⟨102, 103, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_38 :
    b5bs_01_odBoxOk 4
      ⟨103, 104, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_39 :
    b5bs_01_odBoxOk 4
      ⟨104, 105, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_40 :
    b5bs_01_odBoxOk 4
      ⟨105, 106, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_41 :
    b5bs_01_odBoxOk 4
      ⟨106, 107, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_42 :
    b5bs_01_odBoxOk 4
      ⟨107, 108, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_43 :
    b5bs_01_odBoxOk 4
      ⟨108, 109, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_44 :
    b5bs_01_odBoxOk 4
      ⟨109, 110, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_45 :
    b5bs_01_odBoxOk 4
      ⟨55, 56, 8, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_46 :
    b5bs_01_odBoxOk 4
      ⟨56, 57, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_47 :
    b5bs_01_odBoxOk 4
      ⟨57, 58, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_48 :
    b5bs_01_odBoxOk 4
      ⟨58, 59, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_49 :
    b5bs_01_odBoxOk 4
      ⟨59, 60, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_50 :
    b5bs_01_odBoxOk 4
      ⟨60, 61, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_51 :
    b5bs_01_odBoxOk 4
      ⟨61, 62, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_52 :
    b5bs_01_odBoxOk 4
      ⟨62, 63, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_53 :
    b5bs_01_odBoxOk 4
      ⟨63, 64, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_54 :
    b5bs_01_odBoxOk 4
      ⟨64, 65, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_55 :
    b5bs_01_odBoxOk 4
      ⟨65, 66, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_56 :
    b5bs_01_odBoxOk 4
      ⟨66, 67, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_57 :
    b5bs_01_odBoxOk 4
      ⟨67, 68, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_58 :
    b5bs_01_odBoxOk 4
      ⟨68, 69, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_59 :
    b5bs_01_odBoxOk 4
      ⟨69, 70, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_60 :
    b5bs_01_odBoxOk 4
      ⟨70, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_61 :
    b5bs_01_odBoxOk 4
      ⟨71, 72, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_62 :
    b5bs_01_odBoxOk 4
      ⟨72, 73, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_63 :
    b5bs_01_odBoxOk 4
      ⟨73, 74, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_64 :
    b5bs_01_odBoxOk 4
      ⟨74, 75, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_65 :
    b5bs_01_odBoxOk 4
      ⟨75, 76, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_66 :
    b5bs_01_odBoxOk 4
      ⟨76, 77, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_67 :
    b5bs_01_odBoxOk 4
      ⟨77, 78, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_68 :
    b5bs_01_odBoxOk 4
      ⟨78, 79, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_69 :
    b5bs_01_odBoxOk 4
      ⟨79, 80, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_70 :
    b5bs_01_odBoxOk 4
      ⟨80, 81, 8, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_71 :
    b5bs_01_odBoxOk 4
      ⟨162, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_72 :
    b5bs_01_odBoxOk 4
      ⟨163, 164, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_73 :
    b5bs_01_odBoxOk 4
      ⟨164, 165, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_74 :
    b5bs_01_odBoxOk 4
      ⟨165, 166, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_75 :
    b5bs_01_odBoxOk 4
      ⟨166, 167, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_76 :
    b5bs_01_odBoxOk 4
      ⟨167, 168, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_77 :
    b5bs_01_odBoxOk 4
      ⟨168, 169, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_78 :
    b5bs_01_odBoxOk 4
      ⟨169, 170, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_79 :
    b5bs_01_odBoxOk 4
      ⟨170, 171, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_80 :
    b5bs_01_odBoxOk 4
      ⟨171, 172, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_81 :
    b5bs_01_odBoxOk 4
      ⟨172, 173, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_82 :
    b5bs_01_odBoxOk 4
      ⟨173, 174, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_83 :
    b5bs_01_odBoxOk 4
      ⟨174, 175, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_84 :
    b5bs_01_odBoxOk 4
      ⟨175, 176, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_85 :
    b5bs_01_odBoxOk 4
      ⟨176, 177, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_86 :
    b5bs_01_odBoxOk 4
      ⟨177, 178, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_87 :
    b5bs_01_odBoxOk 4
      ⟨178, 179, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_88 :
    b5bs_01_odBoxOk 4
      ⟨179, 180, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_89 :
    b5bs_01_odBoxOk 4
      ⟨180, 181, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_90 :
    b5bs_01_odBoxOk 4
      ⟨181, 182, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_91 :
    b5bs_01_odBoxOk 4
      ⟨182, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_92 :
    b5bs_01_odBoxOk 4
      ⟨183, 185, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_93 :
    b5bs_01_odBoxOk 4
      ⟨185, 187, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_94 :
    b5bs_01_odBoxOk 4
      ⟨187, 189, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_95 :
    b5bs_01_odBoxOk 4
      ⟨189, 191, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_96 :
    b5bs_01_odBoxOk 4
      ⟨191, 193, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_97 :
    b5bs_01_odBoxOk 4
      ⟨193, 195, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_98 :
    b5bs_01_odBoxOk 4
      ⟨195, 197, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_99 :
    b5bs_01_odBoxOk 4
      ⟨197, 199, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_100 :
    b5bs_01_odBoxOk 4
      ⟨199, 201, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_101 :
    b5bs_01_odBoxOk 4
      ⟨201, 205, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_102 :
    b5bs_01_odBoxOk 4
      ⟨205, 209, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_103 :
    b5bs_01_odBoxOk 4
      ⟨209, 213, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_104 :
    b5bs_01_odBoxOk 4
      ⟨213, 217, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_105 :
    b5bs_01_odBoxOk 4
      ⟨217, 221, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_106 :
    b5bs_01_odBoxOk 4
      ⟨221, 225, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_107 :
    b5bs_01_odBoxOk 4
      ⟨225, 229, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_108 :
    b5bs_01_odBoxOk 4
      ⟨229, 233, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_109 :
    b5bs_01_odBoxOk 4
      ⟨233, 237, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_110 :
    b5bs_01_odBoxOk 4
      ⟨237, 245, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_111 :
    b5bs_01_odBoxOk 4
      ⟨245, 253, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_112 :
    b5bs_01_odBoxOk 4
      ⟨253, 261, 16, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_113 :
    b5bs_01_odBoxOk 4
      ⟨261, 269, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_114 :
    b5bs_01_odBoxOk 4
      ⟨269, 277, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_115 :
    b5bs_01_odBoxOk 4
      ⟨277, 285, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_116 :
    b5bs_01_odBoxOk 4
      ⟨285, 293, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_117 :
    b5bs_01_odBoxOk 4
      ⟨293, 301, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_118 :
    b5bs_01_odBoxOk 4
      ⟨301, 309, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_119 :
    b5bs_01_odBoxOk 4
      ⟨309, 317, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_120 :
    b5bs_01_odBoxOk 4
      ⟨317, 325, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_121 :
    b5bs_01_odBoxOk 4
      ⟨325, 341, 16, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_122 :
    b5bs_01_odBoxOk 4
      ⟨341, 357, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_123 :
    b5bs_01_odBoxOk 4
      ⟨357, 373, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_124 :
    b5bs_01_odBoxOk 4
      ⟨373, 389, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_125 :
    b5bs_01_odBoxOk 4
      ⟨389, 405, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_126 :
    b5bs_01_odBoxOk 4
      ⟨405, 421, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_127 :
    b5bs_01_odBoxOk 4
      ⟨421, 437, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_128 :
    b5bs_01_odBoxOk 4
      ⟨437, 453, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_129 :
    b5bs_01_odBoxOk 4
      ⟨453, 469, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_130 :
    b5bs_01_odBoxOk 4
      ⟨469, 485, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_131 :
    b5bs_01_odBoxOk 4
      ⟨485, 501, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_132 :
    b5bs_01_odBoxOk 4
      ⟨501, 533, 16, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_133 :
    b5bs_01_odBoxOk 4
      ⟨533, 565, 16, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_134 :
    b5bs_01_odBoxOk 4
      ⟨565, 597, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_135 :
    b5bs_01_odBoxOk 4
      ⟨597, 629, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_136 :
    b5bs_01_odBoxOk 4
      ⟨629, 661, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_137 :
    b5bs_01_odBoxOk 4
      ⟨661, 693, 16, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_138 :
    b5bs_01_odBoxOk 4
      ⟨693, 725, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_139 :
    b5bs_01_odBoxOk 4
      ⟨725, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_pPos b5bs_01_pNeg b5bs_01_pPosCol b5bs_01_pNegCol
      5177 5184 13915 13920 10000 4
      48 1
      70 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_pPos b5bs_01_pNeg b5bs_01_pPosCol b5bs_01_pNegCol
      5177 5184 13915 13920 10000 4
      48 1
      5 1 (b5bs_01_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_59 <|
  hr
private theorem b5bs_01_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_pPos b5bs_01_pNeg b5bs_01_pPosCol b5bs_01_pNegCol
      5177 5184 13915 13920 10000 4
      48 1
      317 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_pPos b5bs_01_pNeg b5bs_01_pPosCol b5bs_01_pNegCol
      5177 5184 13915 13920 10000 4
      48 1
      70 8 (b5bs_01_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_119 <|
  hr
private theorem b5bs_01_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_pPos b5bs_01_pNeg b5bs_01_pPosCol b5bs_01_pNegCol
      5177 5184 13915 13920 10000 4
      48 1
      317 16 b5bs_01_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od4_139 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bs_01_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_pPos b5bs_01_pNeg b5bs_01_pPosCol b5bs_01_pNegCol
      5177 5184 13915 13920 10000 4
      48 1
      5 1 b5bs_01_od4_boxes = true :=
  b5bs_01_od4_ok_s0 <|
  b5bs_01_od4_ok_s1 <|
  b5bs_01_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
