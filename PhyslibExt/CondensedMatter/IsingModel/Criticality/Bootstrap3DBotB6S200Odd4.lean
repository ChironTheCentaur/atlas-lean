/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S200Core

/-!
# Mixed Odd Chunk 4 for `[0.517,0.5177]x[1.394,1.3945]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b6s2_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s2_00_od4_0 :
    b6s2_00_odBoxOk 4
      ⟨320, 321, 64, 43, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_1 :
    b6s2_00_odBoxOk 4
      ⟨321, 323, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_2 :
    b6s2_00_odBoxOk 4
      ⟨323, 327, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_3 :
    b6s2_00_odBoxOk 4
      ⟨327, 331, 64, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_4 :
    b6s2_00_odBoxOk 4
      ⟨331, 339, 64, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_5 :
    b6s2_00_odBoxOk 4
      ⟨339, 347, 64, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_6 :
    b6s2_00_odBoxOk 4
      ⟨347, 355, 64, 43, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_7 :
    b6s2_00_odBoxOk 4
      ⟨355, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_8 :
    b6s2_00_odBoxOk 4
      ⟨359, 363, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_9 :
    b6s2_00_odBoxOk 4
      ⟨363, 367, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_10 :
    b6s2_00_odBoxOk 4
      ⟨367, 371, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_11 :
    b6s2_00_odBoxOk 4
      ⟨371, 375, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_12 :
    b6s2_00_odBoxOk 4
      ⟨375, 377, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_13 :
    b6s2_00_odBoxOk 4
      ⟨377, 379, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_14 :
    b6s2_00_odBoxOk 4
      ⟨379, 381, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_15 :
    b6s2_00_odBoxOk 4
      ⟨381, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_16 :
    b6s2_00_odBoxOk 4
      ⟨383, 385, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_17 :
    b6s2_00_odBoxOk 4
      ⟨385, 387, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_18 :
    b6s2_00_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_19 :
    b6s2_00_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_20 :
    b6s2_00_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_21 :
    b6s2_00_odBoxOk 4
      ⟨390, 391, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_22 :
    b6s2_00_odBoxOk 4
      ⟨391, 392, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_23 :
    b6s2_00_odBoxOk 4
      ⟨392, 393, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_24 :
    b6s2_00_odBoxOk 4
      ⟨393, 394, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_25 :
    b6s2_00_odBoxOk 4
      ⟨394, 395, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_26 :
    b6s2_00_odBoxOk 4
      ⟨395, 396, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_27 :
    b6s2_00_odBoxOk 4
      ⟨396, 397, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_28 :
    b6s2_00_odBoxOk 4
      ⟨397, 398, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_29 :
    b6s2_00_odBoxOk 4
      ⟨199, 200, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_30 :
    b6s2_00_odBoxOk 4
      ⟨200, 201, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_31 :
    b6s2_00_odBoxOk 4
      ⟨201, 202, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_32 :
    b6s2_00_odBoxOk 4
      ⟨202, 203, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_33 :
    b6s2_00_odBoxOk 4
      ⟨203, 204, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_34 :
    b6s2_00_odBoxOk 4
      ⟨102, 103, 16, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_35 :
    b6s2_00_odBoxOk 4
      ⟨103, 104, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_36 :
    b6s2_00_odBoxOk 4
      ⟨104, 105, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_37 :
    b6s2_00_odBoxOk 4
      ⟨105, 106, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_38 :
    b6s2_00_odBoxOk 4
      ⟨106, 107, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_39 :
    b6s2_00_odBoxOk 4
      ⟨107, 108, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_40 :
    b6s2_00_odBoxOk 4
      ⟨108, 109, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_41 :
    b6s2_00_odBoxOk 4
      ⟨109, 110, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_42 :
    b6s2_00_odBoxOk 4
      ⟨55, 56, 8, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_43 :
    b6s2_00_odBoxOk 4
      ⟨56, 57, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_44 :
    b6s2_00_odBoxOk 4
      ⟨57, 58, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_45 :
    b6s2_00_odBoxOk 4
      ⟨58, 59, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_46 :
    b6s2_00_odBoxOk 4
      ⟨59, 60, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_47 :
    b6s2_00_odBoxOk 4
      ⟨60, 61, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_48 :
    b6s2_00_odBoxOk 4
      ⟨61, 62, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_49 :
    b6s2_00_odBoxOk 4
      ⟨62, 63, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_50 :
    b6s2_00_odBoxOk 4
      ⟨63, 64, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_51 :
    b6s2_00_odBoxOk 4
      ⟨64, 65, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_52 :
    b6s2_00_odBoxOk 4
      ⟨65, 66, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_53 :
    b6s2_00_odBoxOk 4
      ⟨66, 67, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_54 :
    b6s2_00_odBoxOk 4
      ⟨67, 68, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_55 :
    b6s2_00_odBoxOk 4
      ⟨68, 69, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_56 :
    b6s2_00_odBoxOk 4
      ⟨69, 70, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_57 :
    b6s2_00_odBoxOk 4
      ⟨70, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_58 :
    b6s2_00_odBoxOk 4
      ⟨71, 72, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_59 :
    b6s2_00_odBoxOk 4
      ⟨72, 73, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_60 :
    b6s2_00_odBoxOk 4
      ⟨73, 74, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_61 :
    b6s2_00_odBoxOk 4
      ⟨74, 75, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_62 :
    b6s2_00_odBoxOk 4
      ⟨75, 76, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_63 :
    b6s2_00_odBoxOk 4
      ⟨76, 77, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_64 :
    b6s2_00_odBoxOk 4
      ⟨77, 78, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_65 :
    b6s2_00_odBoxOk 4
      ⟨78, 79, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_66 :
    b6s2_00_odBoxOk 4
      ⟨79, 80, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_67 :
    b6s2_00_odBoxOk 4
      ⟨80, 81, 8, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_68 :
    b6s2_00_odBoxOk 4
      ⟨162, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_69 :
    b6s2_00_odBoxOk 4
      ⟨163, 164, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_70 :
    b6s2_00_odBoxOk 4
      ⟨164, 165, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_71 :
    b6s2_00_odBoxOk 4
      ⟨165, 166, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_72 :
    b6s2_00_odBoxOk 4
      ⟨166, 167, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_73 :
    b6s2_00_odBoxOk 4
      ⟨167, 168, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_74 :
    b6s2_00_odBoxOk 4
      ⟨168, 169, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_75 :
    b6s2_00_odBoxOk 4
      ⟨169, 170, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_76 :
    b6s2_00_odBoxOk 4
      ⟨170, 171, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_77 :
    b6s2_00_odBoxOk 4
      ⟨171, 172, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_78 :
    b6s2_00_odBoxOk 4
      ⟨172, 173, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_79 :
    b6s2_00_odBoxOk 4
      ⟨173, 174, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_80 :
    b6s2_00_odBoxOk 4
      ⟨348, 349, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_81 :
    b6s2_00_odBoxOk 4
      ⟨349, 350, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_82 :
    b6s2_00_odBoxOk 4
      ⟨350, 351, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_83 :
    b6s2_00_odBoxOk 4
      ⟨351, 352, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_84 :
    b6s2_00_odBoxOk 4
      ⟨352, 353, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_85 :
    b6s2_00_odBoxOk 4
      ⟨353, 354, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_86 :
    b6s2_00_odBoxOk 4
      ⟨354, 355, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_87 :
    b6s2_00_odBoxOk 4
      ⟨355, 357, 32, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_88 :
    b6s2_00_odBoxOk 4
      ⟨357, 359, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_89 :
    b6s2_00_odBoxOk 4
      ⟨359, 361, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_90 :
    b6s2_00_odBoxOk 4
      ⟨361, 363, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_91 :
    b6s2_00_odBoxOk 4
      ⟨363, 365, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_92 :
    b6s2_00_odBoxOk 4
      ⟨365, 367, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_93 :
    b6s2_00_odBoxOk 4
      ⟨367, 369, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_94 :
    b6s2_00_odBoxOk 4
      ⟨369, 371, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_95 :
    b6s2_00_odBoxOk 4
      ⟨371, 373, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_96 :
    b6s2_00_odBoxOk 4
      ⟨373, 375, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_97 :
    b6s2_00_odBoxOk 4
      ⟨375, 379, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_98 :
    b6s2_00_odBoxOk 4
      ⟨379, 383, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_99 :
    b6s2_00_odBoxOk 4
      ⟨383, 387, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_100 :
    b6s2_00_odBoxOk 4
      ⟨387, 391, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_101 :
    b6s2_00_odBoxOk 4
      ⟨391, 395, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_102 :
    b6s2_00_odBoxOk 4
      ⟨395, 399, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_103 :
    b6s2_00_odBoxOk 4
      ⟨399, 403, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_104 :
    b6s2_00_odBoxOk 4
      ⟨403, 407, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_105 :
    b6s2_00_odBoxOk 4
      ⟨407, 411, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_106 :
    b6s2_00_odBoxOk 4
      ⟨411, 415, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_107 :
    b6s2_00_odBoxOk 4
      ⟨415, 423, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_108 :
    b6s2_00_odBoxOk 4
      ⟨423, 431, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_109 :
    b6s2_00_odBoxOk 4
      ⟨431, 439, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_110 :
    b6s2_00_odBoxOk 4
      ⟨439, 447, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_111 :
    b6s2_00_odBoxOk 4
      ⟨447, 455, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_112 :
    b6s2_00_odBoxOk 4
      ⟨455, 463, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_113 :
    b6s2_00_odBoxOk 4
      ⟨463, 471, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_114 :
    b6s2_00_odBoxOk 4
      ⟨471, 479, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_115 :
    b6s2_00_odBoxOk 4
      ⟨479, 487, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_116 :
    b6s2_00_odBoxOk 4
      ⟨487, 495, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_117 :
    b6s2_00_odBoxOk 4
      ⟨495, 503, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_118 :
    b6s2_00_odBoxOk 4
      ⟨503, 511, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_119 :
    b6s2_00_odBoxOk 4
      ⟨511, 527, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_120 :
    b6s2_00_odBoxOk 4
      ⟨527, 543, 32, 32, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_121 :
    b6s2_00_odBoxOk 4
      ⟨543, 559, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_122 :
    b6s2_00_odBoxOk 4
      ⟨559, 575, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_123 :
    b6s2_00_odBoxOk 4
      ⟨575, 591, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_124 :
    b6s2_00_odBoxOk 4
      ⟨591, 607, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_125 :
    b6s2_00_odBoxOk 4
      ⟨607, 623, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_126 :
    b6s2_00_odBoxOk 4
      ⟨623, 639, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_127 :
    b6s2_00_odBoxOk 4
      ⟨639, 655, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_128 :
    b6s2_00_odBoxOk 4
      ⟨655, 671, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_129 :
    b6s2_00_odBoxOk 4
      ⟨671, 687, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_130 :
    b6s2_00_odBoxOk 4
      ⟨687, 703, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_131 :
    b6s2_00_odBoxOk 4
      ⟨703, 719, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_132 :
    b6s2_00_odBoxOk 4
      ⟨719, 735, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_133 :
    b6s2_00_odBoxOk 4
      ⟨735, 767, 32, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_134 :
    b6s2_00_odBoxOk 4
      ⟨767, 799, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_135 :
    b6s2_00_odBoxOk 4
      ⟨799, 831, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_136 :
    b6s2_00_odBoxOk 4
      ⟨831, 863, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_137 :
    b6s2_00_odBoxOk 4
      ⟨863, 895, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_138 :
    b6s2_00_odBoxOk 4
      ⟨895, 927, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_139 :
    b6s2_00_odBoxOk 4
      ⟨927, 959, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_140 :
    b6s2_00_odBoxOk 4
      ⟨959, 991, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_141 :
    b6s2_00_odBoxOk 4
      ⟨991, 1023, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_142 :
    b6s2_00_odBoxOk 4
      ⟨1023, 1055, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_143 :
    b6s2_00_odBoxOk 4
      ⟨1055, 1087, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_144 :
    b6s2_00_odBoxOk 4
      ⟨1087, 1119, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_145 :
    b6s2_00_odBoxOk 4
      ⟨1119, 1151, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_146 :
    b6s2_00_odBoxOk 4
      ⟨1151, 1183, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_147 :
    b6s2_00_odBoxOk 4
      ⟨1183, 1247, 32, 12, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_148 :
    b6s2_00_odBoxOk 4
      ⟨1247, 1311, 32, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_149 :
    b6s2_00_odBoxOk 4
      ⟨1311, 1375, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_150 :
    b6s2_00_odBoxOk 4
      ⟨1375, 1439, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_151 :
    b6s2_00_odBoxOk 4
      ⟨2878, 2975, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_152 :
    b6s2_00_odBoxOk 4
      ⟨2975, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_00_pPos b6s2_00_pNeg b6s2_00_pPosCol b6s2_00_pNegCol
      5170 5177 13940 13945 10000 4
      48 1
      73 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_00_pPos b6s2_00_pNeg b6s2_00_pPosCol b6s2_00_pNegCol
      5170 5177 13940 13945 10000 4
      48 1
      5 1 (b6s2_00_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_59 <|
  hr
private theorem b6s2_00_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_00_pPos b6s2_00_pNeg b6s2_00_pPosCol b6s2_00_pNegCol
      5170 5177 13940 13945 10000 4
      48 1
      527 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_00_pPos b6s2_00_pNeg b6s2_00_pPosCol b6s2_00_pNegCol
      5170 5177 13940 13945 10000 4
      48 1
      73 8 (b6s2_00_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_119 <|
  hr
private theorem b6s2_00_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_00_pPos b6s2_00_pNeg b6s2_00_pPosCol b6s2_00_pNegCol
      5170 5177 13940 13945 10000 4
      48 1
      527 32 b6s2_00_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od4_152 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6s2_00_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_00_pPos b6s2_00_pNeg b6s2_00_pPosCol b6s2_00_pNegCol
      5170 5177 13940 13945 10000 4
      48 1
      5 1 b6s2_00_od4_boxes = true :=
  b6s2_00_od4_ok_s0 <|
  b6s2_00_od4_ok_s1 <|
  b6s2_00_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
