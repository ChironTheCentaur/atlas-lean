/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S107aCore

/-!
# Mixed Odd Chunk 4 for `[0.5177,0.51805]x[1.3935,1.394]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b6s1_07a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s1_07a_od4_0 :
    b6s1_07a_odBoxOk 4
      ⟨160, 161, 32, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_1 :
    b6s1_07a_odBoxOk 4
      ⟨161, 163, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_2 :
    b6s1_07a_odBoxOk 4
      ⟨163, 165, 32, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_3 :
    b6s1_07a_odBoxOk 4
      ⟨165, 169, 32, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_4 :
    b6s1_07a_odBoxOk 4
      ⟨169, 173, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_5 :
    b6s1_07a_odBoxOk 4
      ⟨173, 177, 32, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_6 :
    b6s1_07a_odBoxOk 4
      ⟨177, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_7 :
    b6s1_07a_odBoxOk 4
      ⟨179, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_8 :
    b6s1_07a_odBoxOk 4
      ⟨181, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_9 :
    b6s1_07a_odBoxOk 4
      ⟨183, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_10 :
    b6s1_07a_odBoxOk 4
      ⟨185, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_11 :
    b6s1_07a_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_12 :
    b6s1_07a_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_13 :
    b6s1_07a_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_14 :
    b6s1_07a_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_15 :
    b6s1_07a_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_16 :
    b6s1_07a_odBoxOk 4
      ⟨192, 193, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_17 :
    b6s1_07a_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_18 :
    b6s1_07a_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_19 :
    b6s1_07a_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_20 :
    b6s1_07a_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_21 :
    b6s1_07a_odBoxOk 4
      ⟨390, 391, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_22 :
    b6s1_07a_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_23 :
    b6s1_07a_odBoxOk 4
      ⟨783, 784, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_24 :
    b6s1_07a_odBoxOk 4
      ⟨784, 785, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_25 :
    b6s1_07a_odBoxOk 4
      ⟨785, 786, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_26 :
    b6s1_07a_odBoxOk 4
      ⟨786, 787, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_27 :
    b6s1_07a_odBoxOk 4
      ⟨787, 788, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_28 :
    b6s1_07a_odBoxOk 4
      ⟨394, 395, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_29 :
    b6s1_07a_odBoxOk 4
      ⟨395, 396, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_30 :
    b6s1_07a_odBoxOk 4
      ⟨396, 397, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_31 :
    b6s1_07a_odBoxOk 4
      ⟨397, 398, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_32 :
    b6s1_07a_odBoxOk 4
      ⟨199, 200, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_33 :
    b6s1_07a_odBoxOk 4
      ⟨200, 201, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_34 :
    b6s1_07a_odBoxOk 4
      ⟨201, 202, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_35 :
    b6s1_07a_odBoxOk 4
      ⟨202, 203, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_36 :
    b6s1_07a_odBoxOk 4
      ⟨203, 204, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_37 :
    b6s1_07a_odBoxOk 4
      ⟨102, 103, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_38 :
    b6s1_07a_odBoxOk 4
      ⟨103, 104, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_39 :
    b6s1_07a_odBoxOk 4
      ⟨104, 105, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_40 :
    b6s1_07a_odBoxOk 4
      ⟨105, 106, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_41 :
    b6s1_07a_odBoxOk 4
      ⟨106, 107, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_42 :
    b6s1_07a_odBoxOk 4
      ⟨107, 108, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_43 :
    b6s1_07a_odBoxOk 4
      ⟨108, 109, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_44 :
    b6s1_07a_odBoxOk 4
      ⟨109, 111, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_45 :
    b6s1_07a_odBoxOk 4
      ⟨111, 113, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_46 :
    b6s1_07a_odBoxOk 4
      ⟨113, 115, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_47 :
    b6s1_07a_odBoxOk 4
      ⟨115, 117, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_48 :
    b6s1_07a_odBoxOk 4
      ⟨117, 119, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_49 :
    b6s1_07a_odBoxOk 4
      ⟨119, 121, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_50 :
    b6s1_07a_odBoxOk 4
      ⟨121, 123, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_51 :
    b6s1_07a_odBoxOk 4
      ⟨123, 125, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_52 :
    b6s1_07a_odBoxOk 4
      ⟨125, 127, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_53 :
    b6s1_07a_odBoxOk 4
      ⟨127, 129, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_54 :
    b6s1_07a_odBoxOk 4
      ⟨129, 131, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_55 :
    b6s1_07a_odBoxOk 4
      ⟨131, 133, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_56 :
    b6s1_07a_odBoxOk 4
      ⟨133, 135, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_57 :
    b6s1_07a_odBoxOk 4
      ⟨135, 137, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_58 :
    b6s1_07a_odBoxOk 4
      ⟨137, 139, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_59 :
    b6s1_07a_odBoxOk 4
      ⟨139, 141, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_60 :
    b6s1_07a_odBoxOk 4
      ⟨141, 143, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_61 :
    b6s1_07a_odBoxOk 4
      ⟨143, 145, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_62 :
    b6s1_07a_odBoxOk 4
      ⟨145, 147, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_63 :
    b6s1_07a_odBoxOk 4
      ⟨147, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_64 :
    b6s1_07a_odBoxOk 4
      ⟨149, 151, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_65 :
    b6s1_07a_odBoxOk 4
      ⟨151, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_66 :
    b6s1_07a_odBoxOk 4
      ⟨153, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_67 :
    b6s1_07a_odBoxOk 4
      ⟨155, 157, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_68 :
    b6s1_07a_odBoxOk 4
      ⟨157, 159, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_69 :
    b6s1_07a_odBoxOk 4
      ⟨159, 161, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_70 :
    b6s1_07a_odBoxOk 4
      ⟨161, 163, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_71 :
    b6s1_07a_odBoxOk 4
      ⟨163, 164, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_72 :
    b6s1_07a_odBoxOk 4
      ⟨164, 165, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_73 :
    b6s1_07a_odBoxOk 4
      ⟨165, 166, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_74 :
    b6s1_07a_odBoxOk 4
      ⟨166, 167, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_75 :
    b6s1_07a_odBoxOk 4
      ⟨167, 168, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_76 :
    b6s1_07a_odBoxOk 4
      ⟨168, 169, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_77 :
    b6s1_07a_odBoxOk 4
      ⟨169, 170, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_78 :
    b6s1_07a_odBoxOk 4
      ⟨170, 171, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_79 :
    b6s1_07a_odBoxOk 4
      ⟨171, 172, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_80 :
    b6s1_07a_odBoxOk 4
      ⟨172, 173, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_81 :
    b6s1_07a_odBoxOk 4
      ⟨173, 174, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_82 :
    b6s1_07a_odBoxOk 4
      ⟨174, 175, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_83 :
    b6s1_07a_odBoxOk 4
      ⟨175, 176, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_84 :
    b6s1_07a_odBoxOk 4
      ⟨176, 177, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_85 :
    b6s1_07a_odBoxOk 4
      ⟨177, 178, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_86 :
    b6s1_07a_odBoxOk 4
      ⟨178, 179, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_87 :
    b6s1_07a_odBoxOk 4
      ⟨179, 180, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_88 :
    b6s1_07a_odBoxOk 4
      ⟨180, 181, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_89 :
    b6s1_07a_odBoxOk 4
      ⟨181, 182, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_90 :
    b6s1_07a_odBoxOk 4
      ⟨182, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_91 :
    b6s1_07a_odBoxOk 4
      ⟨183, 185, 16, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_92 :
    b6s1_07a_odBoxOk 4
      ⟨185, 187, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_93 :
    b6s1_07a_odBoxOk 4
      ⟨187, 189, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_94 :
    b6s1_07a_odBoxOk 4
      ⟨189, 191, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_95 :
    b6s1_07a_odBoxOk 4
      ⟨191, 193, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_96 :
    b6s1_07a_odBoxOk 4
      ⟨193, 195, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_97 :
    b6s1_07a_odBoxOk 4
      ⟨195, 197, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_98 :
    b6s1_07a_odBoxOk 4
      ⟨197, 199, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_99 :
    b6s1_07a_odBoxOk 4
      ⟨199, 201, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_100 :
    b6s1_07a_odBoxOk 4
      ⟨201, 205, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_101 :
    b6s1_07a_odBoxOk 4
      ⟨205, 209, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_102 :
    b6s1_07a_odBoxOk 4
      ⟨209, 213, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_103 :
    b6s1_07a_odBoxOk 4
      ⟨213, 217, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_104 :
    b6s1_07a_odBoxOk 4
      ⟨217, 221, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_105 :
    b6s1_07a_odBoxOk 4
      ⟨221, 225, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_106 :
    b6s1_07a_odBoxOk 4
      ⟨225, 229, 16, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_107 :
    b6s1_07a_odBoxOk 4
      ⟨229, 233, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_108 :
    b6s1_07a_odBoxOk 4
      ⟨233, 237, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_109 :
    b6s1_07a_odBoxOk 4
      ⟨237, 241, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_110 :
    b6s1_07a_odBoxOk 4
      ⟨241, 249, 16, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_111 :
    b6s1_07a_odBoxOk 4
      ⟨249, 257, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_112 :
    b6s1_07a_odBoxOk 4
      ⟨257, 265, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_113 :
    b6s1_07a_odBoxOk 4
      ⟨265, 273, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_114 :
    b6s1_07a_odBoxOk 4
      ⟨273, 281, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_115 :
    b6s1_07a_odBoxOk 4
      ⟨281, 289, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_116 :
    b6s1_07a_odBoxOk 4
      ⟨289, 297, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_117 :
    b6s1_07a_odBoxOk 4
      ⟨297, 305, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_118 :
    b6s1_07a_odBoxOk 4
      ⟨305, 313, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_119 :
    b6s1_07a_odBoxOk 4
      ⟨313, 321, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_120 :
    b6s1_07a_odBoxOk 4
      ⟨321, 329, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_121 :
    b6s1_07a_odBoxOk 4
      ⟨329, 337, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_122 :
    b6s1_07a_odBoxOk 4
      ⟨337, 353, 16, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_123 :
    b6s1_07a_odBoxOk 4
      ⟨353, 369, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_124 :
    b6s1_07a_odBoxOk 4
      ⟨369, 385, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_125 :
    b6s1_07a_odBoxOk 4
      ⟨385, 401, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_126 :
    b6s1_07a_odBoxOk 4
      ⟨401, 417, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_127 :
    b6s1_07a_odBoxOk 4
      ⟨417, 433, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_128 :
    b6s1_07a_odBoxOk 4
      ⟨433, 449, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_129 :
    b6s1_07a_odBoxOk 4
      ⟨449, 465, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_130 :
    b6s1_07a_odBoxOk 4
      ⟨465, 481, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_131 :
    b6s1_07a_odBoxOk 4
      ⟨481, 497, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_132 :
    b6s1_07a_odBoxOk 4
      ⟨497, 513, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_133 :
    b6s1_07a_odBoxOk 4
      ⟨513, 529, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_134 :
    b6s1_07a_odBoxOk 4
      ⟨529, 545, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_135 :
    b6s1_07a_odBoxOk 4
      ⟨545, 577, 16, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_136 :
    b6s1_07a_odBoxOk 4
      ⟨577, 609, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_137 :
    b6s1_07a_odBoxOk 4
      ⟨609, 641, 16, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_138 :
    b6s1_07a_odBoxOk 4
      ⟨641, 673, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_139 :
    b6s1_07a_odBoxOk 4
      ⟨673, 705, 16, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_140 :
    b6s1_07a_odBoxOk 4
      ⟨1410, 1473, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_141 :
    b6s1_07a_odBoxOk 4
      ⟨1473, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07a_pPos b6s1_07a_pNeg b6s1_07a_pPosCol b6s1_07a_pNegCol
      10354 10361 27870 27880 20000 4
      48 1
      141 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07a_pPos b6s1_07a_pNeg b6s1_07a_pPosCol b6s1_07a_pNegCol
      10354 10361 27870 27880 20000 4
      48 1
      5 1 (b6s1_07a_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_59 <|
  hr
private theorem b6s1_07a_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07a_pPos b6s1_07a_pNeg b6s1_07a_pPosCol b6s1_07a_pNegCol
      10354 10361 27870 27880 20000 4
      48 1
      321 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07a_pPos b6s1_07a_pNeg b6s1_07a_pPosCol b6s1_07a_pNegCol
      10354 10361 27870 27880 20000 4
      48 1
      141 16 (b6s1_07a_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_119 <|
  hr
private theorem b6s1_07a_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07a_pPos b6s1_07a_pNeg b6s1_07a_pPosCol b6s1_07a_pNegCol
      10354 10361 27870 27880 20000 4
      48 1
      321 16 b6s1_07a_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od4_141 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6s1_07a_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07a_pPos b6s1_07a_pNeg b6s1_07a_pPosCol b6s1_07a_pNegCol
      10354 10361 27870 27880 20000 4
      48 1
      5 1 b6s1_07a_od4_boxes = true :=
  b6s1_07a_od4_ok_s0 <|
  b6s1_07a_od4_ok_s1 <|
  b6s1_07a_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
