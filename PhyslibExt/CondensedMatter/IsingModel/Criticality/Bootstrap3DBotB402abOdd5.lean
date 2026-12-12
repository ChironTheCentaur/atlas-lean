/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB402abCore

/-!
# Mixed Odd Chunk 5 for `[0.5177,0.5184]x[1.33,1.3325]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b4_02ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_02ab_od5_0 :
    b4_02ab_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_1 :
    b4_02ab_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_2 :
    b4_02ab_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_3 :
    b4_02ab_odBoxOk 5
      ⟨198, 199, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_4 :
    b4_02ab_odBoxOk 5
      ⟨199, 200, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_5 :
    b4_02ab_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_6 :
    b4_02ab_odBoxOk 5
      ⟨201, 202, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_7 :
    b4_02ab_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_8 :
    b4_02ab_odBoxOk 5
      ⟨203, 204, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_9 :
    b4_02ab_odBoxOk 5
      ⟨204, 205, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_10 :
    b4_02ab_odBoxOk 5
      ⟨205, 206, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_11 :
    b4_02ab_odBoxOk 5
      ⟨412, 413, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_12 :
    b4_02ab_odBoxOk 5
      ⟨413, 414, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_13 :
    b4_02ab_odBoxOk 5
      ⟨414, 415, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_14 :
    b4_02ab_odBoxOk 5
      ⟨415, 416, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_15 :
    b4_02ab_odBoxOk 5
      ⟨416, 417, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_16 :
    b4_02ab_odBoxOk 5
      ⟨417, 418, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_17 :
    b4_02ab_odBoxOk 5
      ⟨418, 419, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_18 :
    b4_02ab_odBoxOk 5
      ⟨419, 420, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_19 :
    b4_02ab_odBoxOk 5
      ⟨420, 421, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_20 :
    b4_02ab_odBoxOk 5
      ⟨421, 422, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_21 :
    b4_02ab_odBoxOk 5
      ⟨422, 423, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_22 :
    b4_02ab_odBoxOk 5
      ⟨423, 424, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_23 :
    b4_02ab_odBoxOk 5
      ⟨424, 425, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_24 :
    b4_02ab_odBoxOk 5
      ⟨425, 426, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_25 :
    b4_02ab_odBoxOk 5
      ⟨426, 427, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_26 :
    b4_02ab_odBoxOk 5
      ⟨427, 428, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_27 :
    b4_02ab_odBoxOk 5
      ⟨214, 215, 32, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_28 :
    b4_02ab_odBoxOk 5
      ⟨215, 216, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_29 :
    b4_02ab_odBoxOk 5
      ⟨216, 217, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_30 :
    b4_02ab_odBoxOk 5
      ⟨217, 218, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_31 :
    b4_02ab_odBoxOk 5
      ⟨218, 219, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_32 :
    b4_02ab_odBoxOk 5
      ⟨219, 220, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_33 :
    b4_02ab_odBoxOk 5
      ⟨220, 221, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_34 :
    b4_02ab_odBoxOk 5
      ⟨221, 222, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_35 :
    b4_02ab_odBoxOk 5
      ⟨222, 223, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_36 :
    b4_02ab_odBoxOk 5
      ⟨223, 224, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_37 :
    b4_02ab_odBoxOk 5
      ⟨224, 225, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_38 :
    b4_02ab_odBoxOk 5
      ⟨225, 226, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_39 :
    b4_02ab_odBoxOk 5
      ⟨226, 227, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_40 :
    b4_02ab_odBoxOk 5
      ⟨227, 228, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_41 :
    b4_02ab_odBoxOk 5
      ⟨228, 229, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_42 :
    b4_02ab_odBoxOk 5
      ⟨229, 230, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_43 :
    b4_02ab_odBoxOk 5
      ⟨230, 231, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_44 :
    b4_02ab_odBoxOk 5
      ⟨231, 232, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_45 :
    b4_02ab_odBoxOk 5
      ⟨232, 233, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_46 :
    b4_02ab_odBoxOk 5
      ⟨233, 234, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_47 :
    b4_02ab_odBoxOk 5
      ⟨234, 235, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_48 :
    b4_02ab_odBoxOk 5
      ⟨235, 236, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_49 :
    b4_02ab_odBoxOk 5
      ⟨236, 237, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_50 :
    b4_02ab_odBoxOk 5
      ⟨237, 238, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_51 :
    b4_02ab_odBoxOk 5
      ⟨238, 239, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_52 :
    b4_02ab_odBoxOk 5
      ⟨239, 240, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_53 :
    b4_02ab_odBoxOk 5
      ⟨240, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_54 :
    b4_02ab_odBoxOk 5
      ⟨241, 242, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_55 :
    b4_02ab_odBoxOk 5
      ⟨242, 243, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_56 :
    b4_02ab_odBoxOk 5
      ⟨243, 244, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_57 :
    b4_02ab_odBoxOk 5
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_58 :
    b4_02ab_odBoxOk 5
      ⟨245, 246, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_59 :
    b4_02ab_odBoxOk 5
      ⟨123, 124, 16, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_60 :
    b4_02ab_odBoxOk 5
      ⟨124, 125, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_61 :
    b4_02ab_odBoxOk 5
      ⟨125, 126, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_62 :
    b4_02ab_odBoxOk 5
      ⟨126, 127, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_63 :
    b4_02ab_odBoxOk 5
      ⟨127, 128, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_64 :
    b4_02ab_odBoxOk 5
      ⟨128, 129, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_65 :
    b4_02ab_odBoxOk 5
      ⟨129, 130, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_66 :
    b4_02ab_odBoxOk 5
      ⟨130, 131, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_67 :
    b4_02ab_odBoxOk 5
      ⟨131, 132, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_68 :
    b4_02ab_odBoxOk 5
      ⟨132, 133, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_69 :
    b4_02ab_odBoxOk 5
      ⟨133, 134, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_70 :
    b4_02ab_odBoxOk 5
      ⟨134, 135, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_71 :
    b4_02ab_odBoxOk 5
      ⟨135, 136, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_72 :
    b4_02ab_odBoxOk 5
      ⟨136, 137, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_73 :
    b4_02ab_odBoxOk 5
      ⟨137, 139, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_74 :
    b4_02ab_odBoxOk 5
      ⟨139, 141, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_75 :
    b4_02ab_odBoxOk 5
      ⟨141, 143, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_76 :
    b4_02ab_odBoxOk 5
      ⟨143, 145, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_77 :
    b4_02ab_odBoxOk 5
      ⟨145, 147, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_78 :
    b4_02ab_odBoxOk 5
      ⟨147, 149, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_79 :
    b4_02ab_odBoxOk 5
      ⟨149, 151, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_80 :
    b4_02ab_odBoxOk 5
      ⟨151, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_81 :
    b4_02ab_odBoxOk 5
      ⟨153, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_82 :
    b4_02ab_odBoxOk 5
      ⟨155, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_83 :
    b4_02ab_odBoxOk 5
      ⟨157, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_84 :
    b4_02ab_odBoxOk 5
      ⟨159, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_85 :
    b4_02ab_odBoxOk 5
      ⟨161, 163, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_86 :
    b4_02ab_odBoxOk 5
      ⟨163, 165, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_87 :
    b4_02ab_odBoxOk 5
      ⟨165, 167, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_88 :
    b4_02ab_odBoxOk 5
      ⟨167, 171, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_89 :
    b4_02ab_odBoxOk 5
      ⟨171, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_90 :
    b4_02ab_odBoxOk 5
      ⟨175, 179, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_91 :
    b4_02ab_odBoxOk 5
      ⟨179, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_92 :
    b4_02ab_odBoxOk 5
      ⟨183, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_93 :
    b4_02ab_odBoxOk 5
      ⟨187, 191, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_94 :
    b4_02ab_odBoxOk 5
      ⟨191, 195, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_95 :
    b4_02ab_odBoxOk 5
      ⟨195, 199, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_96 :
    b4_02ab_odBoxOk 5
      ⟨199, 203, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_97 :
    b4_02ab_odBoxOk 5
      ⟨203, 207, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_98 :
    b4_02ab_odBoxOk 5
      ⟨207, 211, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_99 :
    b4_02ab_odBoxOk 5
      ⟨211, 215, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_100 :
    b4_02ab_odBoxOk 5
      ⟨215, 219, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_101 :
    b4_02ab_odBoxOk 5
      ⟨219, 227, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_102 :
    b4_02ab_odBoxOk 5
      ⟨227, 235, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_103 :
    b4_02ab_odBoxOk 5
      ⟨235, 243, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_104 :
    b4_02ab_odBoxOk 5
      ⟨243, 251, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_105 :
    b4_02ab_odBoxOk 5
      ⟨251, 259, 16, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_106 :
    b4_02ab_odBoxOk 5
      ⟨259, 267, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_107 :
    b4_02ab_odBoxOk 5
      ⟨267, 275, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_108 :
    b4_02ab_odBoxOk 5
      ⟨275, 283, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_109 :
    b4_02ab_odBoxOk 5
      ⟨283, 291, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_110 :
    b4_02ab_odBoxOk 5
      ⟨291, 299, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_111 :
    b4_02ab_odBoxOk 5
      ⟨299, 315, 16, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_112 :
    b4_02ab_odBoxOk 5
      ⟨315, 331, 16, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_113 :
    b4_02ab_odBoxOk 5
      ⟨331, 347, 16, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_114 :
    b4_02ab_odBoxOk 5
      ⟨347, 363, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_115 :
    b4_02ab_odBoxOk 5
      ⟨363, 379, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_116 :
    b4_02ab_odBoxOk 5
      ⟨379, 395, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_117 :
    b4_02ab_odBoxOk 5
      ⟨395, 411, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_118 :
    b4_02ab_odBoxOk 5
      ⟨411, 427, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_119 :
    b4_02ab_odBoxOk 5
      ⟨427, 443, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_120 :
    b4_02ab_odBoxOk 5
      ⟨443, 475, 16, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_121 :
    b4_02ab_odBoxOk 5
      ⟨475, 507, 16, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_122 :
    b4_02ab_odBoxOk 5
      ⟨507, 539, 16, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_123 :
    b4_02ab_odBoxOk 5
      ⟨539, 571, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_124 :
    b4_02ab_odBoxOk 5
      ⟨571, 603, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_125 :
    b4_02ab_odBoxOk 5
      ⟨603, 635, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_126 :
    b4_02ab_odBoxOk 5
      ⟨635, 667, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_127 :
    b4_02ab_odBoxOk 5
      ⟨667, 699, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_128 :
    b4_02ab_odBoxOk 5
      ⟨699, 731, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_129 :
    b4_02ab_odBoxOk 5
      ⟨731, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_02ab_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_02ab_pPos b4_02ab_pNeg b4_02ab_pPosCol b4_02ab_pNegCol
      5177 5184 13300 13325 10000 5
      48 1
      124 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_02ab_pPos b4_02ab_pNeg b4_02ab_pPosCol b4_02ab_pNegCol
      5177 5184 13300 13325 10000 5
      48 1
      6 1 (b4_02ab_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_59 <|
  hr
private theorem b4_02ab_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_02ab_pPos b4_02ab_pNeg b4_02ab_pPosCol b4_02ab_pNegCol
      5177 5184 13300 13325 10000 5
      48 1
      443 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_02ab_pPos b4_02ab_pNeg b4_02ab_pPosCol b4_02ab_pNegCol
      5177 5184 13300 13325 10000 5
      48 1
      124 16 (b4_02ab_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_119 <|
  hr
private theorem b4_02ab_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_02ab_pPos b4_02ab_pNeg b4_02ab_pPosCol b4_02ab_pNegCol
      5177 5184 13300 13325 10000 5
      48 1
      443 16 b4_02ab_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_02ab_od5_129 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_02ab_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_02ab_pPos b4_02ab_pNeg b4_02ab_pPosCol b4_02ab_pNegCol
      5177 5184 13300 13325 10000 5
      48 1
      6 1 b4_02ab_od5_boxes = true :=
  b4_02ab_od5_ok_s0 <|
  b4_02ab_od5_ok_s1 <|
  b4_02ab_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
