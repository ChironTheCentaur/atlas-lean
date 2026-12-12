/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B23aCore

/-!
# Mixed Odd Chunk 4 for `[0.516,0.517]x[1.315,1.3175]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m8b_23a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_23a_od4_0 :
    m8b_23a_odBoxOk 4
      ⟨80, 81, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_1 :
    m8b_23a_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_2 :
    m8b_23a_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_3 :
    m8b_23a_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_4 :
    m8b_23a_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_5 :
    m8b_23a_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_6 :
    m8b_23a_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_7 :
    m8b_23a_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_8 :
    m8b_23a_odBoxOk 4
      ⟨88, 89, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_9 :
    m8b_23a_odBoxOk 4
      ⟨89, 90, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_10 :
    m8b_23a_odBoxOk 4
      ⟨90, 91, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_11 :
    m8b_23a_odBoxOk 4
      ⟨182, 183, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_12 :
    m8b_23a_odBoxOk 4
      ⟨183, 184, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_13 :
    m8b_23a_odBoxOk 4
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_14 :
    m8b_23a_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_15 :
    m8b_23a_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_16 :
    m8b_23a_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_17 :
    m8b_23a_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_18 :
    m8b_23a_odBoxOk 4
      ⟨189, 190, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_19 :
    m8b_23a_odBoxOk 4
      ⟨380, 381, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_20 :
    m8b_23a_odBoxOk 4
      ⟨381, 382, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_21 :
    m8b_23a_odBoxOk 4
      ⟨382, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_22 :
    m8b_23a_odBoxOk 4
      ⟨383, 384, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_23 :
    m8b_23a_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_24 :
    m8b_23a_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_25 :
    m8b_23a_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_26 :
    m8b_23a_odBoxOk 4
      ⟨387, 388, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_27 :
    m8b_23a_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_28 :
    m8b_23a_odBoxOk 4
      ⟨389, 390, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_29 :
    m8b_23a_odBoxOk 4
      ⟨390, 391, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_30 :
    m8b_23a_odBoxOk 4
      ⟨391, 392, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_31 :
    m8b_23a_odBoxOk 4
      ⟨392, 393, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_32 :
    m8b_23a_odBoxOk 4
      ⟨393, 394, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_33 :
    m8b_23a_odBoxOk 4
      ⟨394, 395, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_34 :
    m8b_23a_odBoxOk 4
      ⟨395, 396, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_35 :
    m8b_23a_odBoxOk 4
      ⟨396, 397, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_36 :
    m8b_23a_odBoxOk 4
      ⟨397, 398, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_37 :
    m8b_23a_odBoxOk 4
      ⟨199, 200, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_38 :
    m8b_23a_odBoxOk 4
      ⟨200, 201, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_39 :
    m8b_23a_odBoxOk 4
      ⟨201, 202, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_40 :
    m8b_23a_odBoxOk 4
      ⟨202, 203, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_41 :
    m8b_23a_odBoxOk 4
      ⟨203, 204, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_42 :
    m8b_23a_odBoxOk 4
      ⟨204, 205, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_43 :
    m8b_23a_odBoxOk 4
      ⟨205, 206, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_44 :
    m8b_23a_odBoxOk 4
      ⟨206, 207, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_45 :
    m8b_23a_odBoxOk 4
      ⟨207, 208, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_46 :
    m8b_23a_odBoxOk 4
      ⟨208, 209, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_47 :
    m8b_23a_odBoxOk 4
      ⟨209, 211, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_48 :
    m8b_23a_odBoxOk 4
      ⟨211, 213, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_49 :
    m8b_23a_odBoxOk 4
      ⟨213, 215, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_50 :
    m8b_23a_odBoxOk 4
      ⟨215, 217, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_51 :
    m8b_23a_odBoxOk 4
      ⟨217, 219, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_52 :
    m8b_23a_odBoxOk 4
      ⟨219, 221, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_53 :
    m8b_23a_odBoxOk 4
      ⟨221, 223, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_54 :
    m8b_23a_odBoxOk 4
      ⟨223, 225, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_55 :
    m8b_23a_odBoxOk 4
      ⟨225, 227, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_56 :
    m8b_23a_odBoxOk 4
      ⟨227, 229, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_57 :
    m8b_23a_odBoxOk 4
      ⟨229, 231, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_58 :
    m8b_23a_odBoxOk 4
      ⟨231, 233, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_59 :
    m8b_23a_odBoxOk 4
      ⟨233, 235, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_60 :
    m8b_23a_odBoxOk 4
      ⟨235, 237, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_61 :
    m8b_23a_odBoxOk 4
      ⟨237, 239, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_62 :
    m8b_23a_odBoxOk 4
      ⟨239, 241, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_63 :
    m8b_23a_odBoxOk 4
      ⟨241, 243, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_64 :
    m8b_23a_odBoxOk 4
      ⟨243, 245, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_65 :
    m8b_23a_odBoxOk 4
      ⟨245, 247, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_66 :
    m8b_23a_odBoxOk 4
      ⟨247, 249, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_67 :
    m8b_23a_odBoxOk 4
      ⟨249, 251, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_68 :
    m8b_23a_odBoxOk 4
      ⟨251, 255, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_69 :
    m8b_23a_odBoxOk 4
      ⟨255, 259, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_70 :
    m8b_23a_odBoxOk 4
      ⟨259, 263, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_71 :
    m8b_23a_odBoxOk 4
      ⟨263, 267, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_72 :
    m8b_23a_odBoxOk 4
      ⟨267, 271, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_73 :
    m8b_23a_odBoxOk 4
      ⟨271, 275, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_74 :
    m8b_23a_odBoxOk 4
      ⟨275, 279, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_75 :
    m8b_23a_odBoxOk 4
      ⟨279, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_76 :
    m8b_23a_odBoxOk 4
      ⟨283, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_77 :
    m8b_23a_odBoxOk 4
      ⟨287, 291, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_78 :
    m8b_23a_odBoxOk 4
      ⟨291, 295, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_79 :
    m8b_23a_odBoxOk 4
      ⟨295, 299, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_80 :
    m8b_23a_odBoxOk 4
      ⟨299, 303, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_81 :
    m8b_23a_odBoxOk 4
      ⟨303, 307, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_82 :
    m8b_23a_odBoxOk 4
      ⟨307, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_83 :
    m8b_23a_odBoxOk 4
      ⟨311, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_84 :
    m8b_23a_odBoxOk 4
      ⟨315, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_85 :
    m8b_23a_odBoxOk 4
      ⟨319, 323, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_86 :
    m8b_23a_odBoxOk 4
      ⟨323, 327, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_87 :
    m8b_23a_odBoxOk 4
      ⟨327, 331, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_88 :
    m8b_23a_odBoxOk 4
      ⟨331, 335, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_89 :
    m8b_23a_odBoxOk 4
      ⟨335, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_90 :
    m8b_23a_odBoxOk 4
      ⟨339, 343, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_91 :
    m8b_23a_odBoxOk 4
      ⟨343, 347, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_92 :
    m8b_23a_odBoxOk 4
      ⟨347, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_93 :
    m8b_23a_odBoxOk 4
      ⟨351, 355, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_94 :
    m8b_23a_odBoxOk 4
      ⟨355, 359, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_95 :
    m8b_23a_odBoxOk 4
      ⟨359, 363, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_96 :
    m8b_23a_odBoxOk 4
      ⟨363, 367, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_97 :
    m8b_23a_odBoxOk 4
      ⟨367, 371, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_98 :
    m8b_23a_odBoxOk 4
      ⟨371, 375, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_99 :
    m8b_23a_odBoxOk 4
      ⟨375, 379, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_100 :
    m8b_23a_odBoxOk 4
      ⟨379, 383, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_101 :
    m8b_23a_odBoxOk 4
      ⟨383, 387, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_102 :
    m8b_23a_odBoxOk 4
      ⟨387, 391, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_103 :
    m8b_23a_odBoxOk 4
      ⟨391, 395, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_104 :
    m8b_23a_odBoxOk 4
      ⟨395, 399, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_105 :
    m8b_23a_odBoxOk 4
      ⟨399, 407, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_106 :
    m8b_23a_odBoxOk 4
      ⟨407, 415, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_107 :
    m8b_23a_odBoxOk 4
      ⟨415, 423, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_108 :
    m8b_23a_odBoxOk 4
      ⟨423, 431, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_109 :
    m8b_23a_odBoxOk 4
      ⟨431, 439, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_110 :
    m8b_23a_odBoxOk 4
      ⟨439, 447, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_111 :
    m8b_23a_odBoxOk 4
      ⟨447, 455, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_112 :
    m8b_23a_odBoxOk 4
      ⟨455, 463, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_113 :
    m8b_23a_odBoxOk 4
      ⟨463, 471, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_114 :
    m8b_23a_odBoxOk 4
      ⟨471, 479, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_115 :
    m8b_23a_odBoxOk 4
      ⟨479, 487, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_116 :
    m8b_23a_odBoxOk 4
      ⟨487, 495, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_117 :
    m8b_23a_odBoxOk 4
      ⟨495, 503, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_118 :
    m8b_23a_odBoxOk 4
      ⟨503, 511, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_119 :
    m8b_23a_odBoxOk 4
      ⟨511, 519, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_120 :
    m8b_23a_odBoxOk 4
      ⟨519, 527, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_121 :
    m8b_23a_odBoxOk 4
      ⟨527, 535, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_122 :
    m8b_23a_odBoxOk 4
      ⟨535, 551, 32, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_123 :
    m8b_23a_odBoxOk 4
      ⟨551, 567, 32, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_124 :
    m8b_23a_odBoxOk 4
      ⟨567, 583, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_125 :
    m8b_23a_odBoxOk 4
      ⟨583, 599, 32, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_126 :
    m8b_23a_odBoxOk 4
      ⟨599, 615, 32, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_127 :
    m8b_23a_odBoxOk 4
      ⟨615, 631, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_128 :
    m8b_23a_odBoxOk 4
      ⟨631, 647, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_129 :
    m8b_23a_odBoxOk 4
      ⟨647, 663, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_130 :
    m8b_23a_odBoxOk 4
      ⟨663, 679, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_131 :
    m8b_23a_odBoxOk 4
      ⟨679, 695, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_132 :
    m8b_23a_odBoxOk 4
      ⟨695, 711, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_133 :
    m8b_23a_odBoxOk 4
      ⟨711, 727, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_134 :
    m8b_23a_odBoxOk 4
      ⟨727, 743, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_135 :
    m8b_23a_odBoxOk 4
      ⟨743, 759, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_136 :
    m8b_23a_odBoxOk 4
      ⟨759, 775, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_137 :
    m8b_23a_odBoxOk 4
      ⟨775, 807, 32, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_138 :
    m8b_23a_odBoxOk 4
      ⟨807, 839, 32, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_139 :
    m8b_23a_odBoxOk 4
      ⟨839, 871, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_140 :
    m8b_23a_odBoxOk 4
      ⟨871, 903, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_141 :
    m8b_23a_odBoxOk 4
      ⟨903, 935, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_142 :
    m8b_23a_odBoxOk 4
      ⟨935, 967, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_143 :
    m8b_23a_odBoxOk 4
      ⟨967, 999, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_144 :
    m8b_23a_odBoxOk 4
      ⟨999, 1031, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_145 :
    m8b_23a_odBoxOk 4
      ⟨1031, 1063, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_146 :
    m8b_23a_odBoxOk 4
      ⟨1063, 1095, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_147 :
    m8b_23a_odBoxOk 4
      ⟨1095, 1127, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_148 :
    m8b_23a_odBoxOk 4
      ⟨1127, 1159, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_149 :
    m8b_23a_odBoxOk 4
      ⟨1159, 1191, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_150 :
    m8b_23a_odBoxOk 4
      ⟨1191, 1223, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_151 :
    m8b_23a_odBoxOk 4
      ⟨1223, 1255, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_152 :
    m8b_23a_odBoxOk 4
      ⟨1255, 1319, 32, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_153 :
    m8b_23a_odBoxOk 4
      ⟨1319, 1383, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_154 :
    m8b_23a_odBoxOk 4
      ⟨1383, 1447, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_155 :
    m8b_23a_odBoxOk 4
      ⟨2894, 2983, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_156 :
    m8b_23a_odBoxOk 4
      ⟨2983, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_23a_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_23a_pPos m8b_23a_pNeg m8b_23a_pPosCol m8b_23a_pNegCol
      1032 1034 2630 2635 2000 4
      48 1
      235 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_23a_pPos m8b_23a_pNeg m8b_23a_pPosCol m8b_23a_pNegCol
      1032 1034 2630 2635 2000 4
      48 1
      5 1 (m8b_23a_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_59 <|
  hr
private theorem m8b_23a_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_23a_pPos m8b_23a_pNeg m8b_23a_pPosCol m8b_23a_pNegCol
      1032 1034 2630 2635 2000 4
      48 1
      519 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_23a_pPos m8b_23a_pNeg m8b_23a_pPosCol m8b_23a_pNegCol
      1032 1034 2630 2635 2000 4
      48 1
      235 32 (m8b_23a_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_119 <|
  hr
private theorem m8b_23a_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_23a_pPos m8b_23a_pNeg m8b_23a_pPosCol m8b_23a_pNegCol
      1032 1034 2630 2635 2000 4
      48 1
      519 32 m8b_23a_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_23a_od4_156 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_23a_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_23a_pPos m8b_23a_pNeg m8b_23a_pPosCol m8b_23a_pNegCol
      1032 1034 2630 2635 2000 4
      48 1
      5 1 m8b_23a_od4_boxes = true :=
  m8b_23a_od4_ok_s0 <|
  m8b_23a_od4_ok_s1 <|
  m8b_23a_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
