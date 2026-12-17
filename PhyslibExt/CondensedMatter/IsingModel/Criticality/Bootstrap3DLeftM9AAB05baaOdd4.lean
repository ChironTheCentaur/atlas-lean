/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAB05baaCore

/-!
# Mixed Odd Chunk 4 for `[0.5165,0.51675]x[1.367813,1.368594]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9aab_05baa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aab_05baa_od4_0 :
    m9aab_05baa_odBoxOk 4
      ⟨80, 81, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_1 :
    m9aab_05baa_odBoxOk 4
      ⟨81, 82, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_2 :
    m9aab_05baa_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_3 :
    m9aab_05baa_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_4 :
    m9aab_05baa_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_5 :
    m9aab_05baa_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_6 :
    m9aab_05baa_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_7 :
    m9aab_05baa_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_8 :
    m9aab_05baa_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_9 :
    m9aab_05baa_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_10 :
    m9aab_05baa_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_11 :
    m9aab_05baa_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_12 :
    m9aab_05baa_odBoxOk 4
      ⟨184, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_13 :
    m9aab_05baa_odBoxOk 4
      ⟨185, 186, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_14 :
    m9aab_05baa_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_15 :
    m9aab_05baa_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_16 :
    m9aab_05baa_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_17 :
    m9aab_05baa_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_18 :
    m9aab_05baa_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_19 :
    m9aab_05baa_odBoxOk 4
      ⟨191, 192, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_20 :
    m9aab_05baa_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_21 :
    m9aab_05baa_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_22 :
    m9aab_05baa_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_23 :
    m9aab_05baa_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_24 :
    m9aab_05baa_odBoxOk 4
      ⟨776, 777, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_25 :
    m9aab_05baa_odBoxOk 4
      ⟨777, 778, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_26 :
    m9aab_05baa_odBoxOk 4
      ⟨778, 779, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_27 :
    m9aab_05baa_odBoxOk 4
      ⟨779, 780, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_28 :
    m9aab_05baa_odBoxOk 4
      ⟨780, 781, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_29 :
    m9aab_05baa_odBoxOk 4
      ⟨781, 782, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_30 :
    m9aab_05baa_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_31 :
    m9aab_05baa_odBoxOk 4
      ⟨783, 784, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_32 :
    m9aab_05baa_odBoxOk 4
      ⟨784, 785, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_33 :
    m9aab_05baa_odBoxOk 4
      ⟨785, 786, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_34 :
    m9aab_05baa_odBoxOk 4
      ⟨393, 394, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_35 :
    m9aab_05baa_odBoxOk 4
      ⟨394, 395, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_36 :
    m9aab_05baa_odBoxOk 4
      ⟨395, 396, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_37 :
    m9aab_05baa_odBoxOk 4
      ⟨396, 397, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_38 :
    m9aab_05baa_odBoxOk 4
      ⟨397, 398, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_39 :
    m9aab_05baa_odBoxOk 4
      ⟨199, 200, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_40 :
    m9aab_05baa_odBoxOk 4
      ⟨200, 201, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_41 :
    m9aab_05baa_odBoxOk 4
      ⟨201, 202, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_42 :
    m9aab_05baa_odBoxOk 4
      ⟨202, 203, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_43 :
    m9aab_05baa_odBoxOk 4
      ⟨203, 204, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_44 :
    m9aab_05baa_odBoxOk 4
      ⟨204, 205, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_45 :
    m9aab_05baa_odBoxOk 4
      ⟨205, 206, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_46 :
    m9aab_05baa_odBoxOk 4
      ⟨206, 207, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_47 :
    m9aab_05baa_odBoxOk 4
      ⟨207, 209, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_48 :
    m9aab_05baa_odBoxOk 4
      ⟨209, 211, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_49 :
    m9aab_05baa_odBoxOk 4
      ⟨211, 213, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_50 :
    m9aab_05baa_odBoxOk 4
      ⟨213, 215, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_51 :
    m9aab_05baa_odBoxOk 4
      ⟨215, 217, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_52 :
    m9aab_05baa_odBoxOk 4
      ⟨217, 219, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_53 :
    m9aab_05baa_odBoxOk 4
      ⟨219, 221, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_54 :
    m9aab_05baa_odBoxOk 4
      ⟨221, 223, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_55 :
    m9aab_05baa_odBoxOk 4
      ⟨223, 225, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_56 :
    m9aab_05baa_odBoxOk 4
      ⟨225, 227, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_57 :
    m9aab_05baa_odBoxOk 4
      ⟨227, 229, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_58 :
    m9aab_05baa_odBoxOk 4
      ⟨229, 231, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_59 :
    m9aab_05baa_odBoxOk 4
      ⟨231, 233, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_60 :
    m9aab_05baa_odBoxOk 4
      ⟨233, 235, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_61 :
    m9aab_05baa_odBoxOk 4
      ⟨235, 237, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_62 :
    m9aab_05baa_odBoxOk 4
      ⟨237, 239, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_63 :
    m9aab_05baa_odBoxOk 4
      ⟨239, 241, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_64 :
    m9aab_05baa_odBoxOk 4
      ⟨241, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_65 :
    m9aab_05baa_odBoxOk 4
      ⟨245, 249, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_66 :
    m9aab_05baa_odBoxOk 4
      ⟨249, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_67 :
    m9aab_05baa_odBoxOk 4
      ⟨253, 257, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_68 :
    m9aab_05baa_odBoxOk 4
      ⟨257, 261, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_69 :
    m9aab_05baa_odBoxOk 4
      ⟨261, 265, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_70 :
    m9aab_05baa_odBoxOk 4
      ⟨265, 269, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_71 :
    m9aab_05baa_odBoxOk 4
      ⟨269, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_72 :
    m9aab_05baa_odBoxOk 4
      ⟨273, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_73 :
    m9aab_05baa_odBoxOk 4
      ⟨277, 281, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_74 :
    m9aab_05baa_odBoxOk 4
      ⟨281, 285, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_75 :
    m9aab_05baa_odBoxOk 4
      ⟨285, 289, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_76 :
    m9aab_05baa_odBoxOk 4
      ⟨289, 293, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_77 :
    m9aab_05baa_odBoxOk 4
      ⟨293, 297, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_78 :
    m9aab_05baa_odBoxOk 4
      ⟨297, 299, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_79 :
    m9aab_05baa_odBoxOk 4
      ⟨299, 301, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_80 :
    m9aab_05baa_odBoxOk 4
      ⟨301, 303, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_81 :
    m9aab_05baa_odBoxOk 4
      ⟨303, 305, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_82 :
    m9aab_05baa_odBoxOk 4
      ⟨305, 307, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_83 :
    m9aab_05baa_odBoxOk 4
      ⟨307, 309, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_84 :
    m9aab_05baa_odBoxOk 4
      ⟨309, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_85 :
    m9aab_05baa_odBoxOk 4
      ⟨311, 313, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_86 :
    m9aab_05baa_odBoxOk 4
      ⟨313, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_87 :
    m9aab_05baa_odBoxOk 4
      ⟨315, 317, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_88 :
    m9aab_05baa_odBoxOk 4
      ⟨317, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_89 :
    m9aab_05baa_odBoxOk 4
      ⟨319, 321, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_90 :
    m9aab_05baa_odBoxOk 4
      ⟨321, 323, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_91 :
    m9aab_05baa_odBoxOk 4
      ⟨323, 325, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_92 :
    m9aab_05baa_odBoxOk 4
      ⟨325, 327, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_93 :
    m9aab_05baa_odBoxOk 4
      ⟨327, 329, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_94 :
    m9aab_05baa_odBoxOk 4
      ⟨329, 331, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_95 :
    m9aab_05baa_odBoxOk 4
      ⟨331, 333, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_96 :
    m9aab_05baa_odBoxOk 4
      ⟨333, 335, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_97 :
    m9aab_05baa_odBoxOk 4
      ⟨335, 337, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_98 :
    m9aab_05baa_odBoxOk 4
      ⟨337, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_99 :
    m9aab_05baa_odBoxOk 4
      ⟨339, 341, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_100 :
    m9aab_05baa_odBoxOk 4
      ⟨341, 343, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_101 :
    m9aab_05baa_odBoxOk 4
      ⟨343, 347, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_102 :
    m9aab_05baa_odBoxOk 4
      ⟨347, 351, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_103 :
    m9aab_05baa_odBoxOk 4
      ⟨351, 355, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_104 :
    m9aab_05baa_odBoxOk 4
      ⟨355, 359, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_105 :
    m9aab_05baa_odBoxOk 4
      ⟨359, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_106 :
    m9aab_05baa_odBoxOk 4
      ⟨363, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_107 :
    m9aab_05baa_odBoxOk 4
      ⟨367, 371, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_108 :
    m9aab_05baa_odBoxOk 4
      ⟨371, 375, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_109 :
    m9aab_05baa_odBoxOk 4
      ⟨375, 379, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_110 :
    m9aab_05baa_odBoxOk 4
      ⟨379, 383, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_111 :
    m9aab_05baa_odBoxOk 4
      ⟨383, 387, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_112 :
    m9aab_05baa_odBoxOk 4
      ⟨387, 391, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_113 :
    m9aab_05baa_odBoxOk 4
      ⟨391, 395, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_114 :
    m9aab_05baa_odBoxOk 4
      ⟨395, 399, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_115 :
    m9aab_05baa_odBoxOk 4
      ⟨399, 403, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_116 :
    m9aab_05baa_odBoxOk 4
      ⟨403, 407, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_117 :
    m9aab_05baa_odBoxOk 4
      ⟨407, 411, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_118 :
    m9aab_05baa_odBoxOk 4
      ⟨411, 415, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_119 :
    m9aab_05baa_odBoxOk 4
      ⟨415, 419, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_120 :
    m9aab_05baa_odBoxOk 4
      ⟨419, 427, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_121 :
    m9aab_05baa_odBoxOk 4
      ⟨427, 435, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_122 :
    m9aab_05baa_odBoxOk 4
      ⟨435, 443, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_123 :
    m9aab_05baa_odBoxOk 4
      ⟨443, 451, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_124 :
    m9aab_05baa_odBoxOk 4
      ⟨451, 459, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_125 :
    m9aab_05baa_odBoxOk 4
      ⟨459, 467, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_126 :
    m9aab_05baa_odBoxOk 4
      ⟨467, 475, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_127 :
    m9aab_05baa_odBoxOk 4
      ⟨475, 483, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_128 :
    m9aab_05baa_odBoxOk 4
      ⟨483, 491, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_129 :
    m9aab_05baa_odBoxOk 4
      ⟨491, 499, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_130 :
    m9aab_05baa_odBoxOk 4
      ⟨499, 507, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_131 :
    m9aab_05baa_odBoxOk 4
      ⟨507, 515, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_132 :
    m9aab_05baa_odBoxOk 4
      ⟨515, 523, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_133 :
    m9aab_05baa_odBoxOk 4
      ⟨523, 531, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_134 :
    m9aab_05baa_odBoxOk 4
      ⟨531, 539, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_135 :
    m9aab_05baa_odBoxOk 4
      ⟨539, 547, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_136 :
    m9aab_05baa_odBoxOk 4
      ⟨547, 555, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_137 :
    m9aab_05baa_odBoxOk 4
      ⟨555, 571, 32, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_138 :
    m9aab_05baa_odBoxOk 4
      ⟨571, 587, 32, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_139 :
    m9aab_05baa_odBoxOk 4
      ⟨587, 603, 32, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_140 :
    m9aab_05baa_odBoxOk 4
      ⟨603, 619, 32, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_141 :
    m9aab_05baa_odBoxOk 4
      ⟨619, 635, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_142 :
    m9aab_05baa_odBoxOk 4
      ⟨635, 651, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_143 :
    m9aab_05baa_odBoxOk 4
      ⟨651, 667, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_144 :
    m9aab_05baa_odBoxOk 4
      ⟨667, 683, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_145 :
    m9aab_05baa_odBoxOk 4
      ⟨683, 699, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_146 :
    m9aab_05baa_odBoxOk 4
      ⟨699, 715, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_147 :
    m9aab_05baa_odBoxOk 4
      ⟨715, 731, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_148 :
    m9aab_05baa_odBoxOk 4
      ⟨731, 747, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_149 :
    m9aab_05baa_odBoxOk 4
      ⟨747, 763, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_150 :
    m9aab_05baa_odBoxOk 4
      ⟨763, 779, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_151 :
    m9aab_05baa_odBoxOk 4
      ⟨779, 795, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_152 :
    m9aab_05baa_odBoxOk 4
      ⟨795, 811, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_153 :
    m9aab_05baa_odBoxOk 4
      ⟨811, 827, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_154 :
    m9aab_05baa_odBoxOk 4
      ⟨827, 843, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_155 :
    m9aab_05baa_odBoxOk 4
      ⟨843, 875, 32, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_156 :
    m9aab_05baa_odBoxOk 4
      ⟨875, 907, 32, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_157 :
    m9aab_05baa_odBoxOk 4
      ⟨907, 939, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_158 :
    m9aab_05baa_odBoxOk 4
      ⟨939, 971, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_159 :
    m9aab_05baa_odBoxOk 4
      ⟨971, 1003, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_160 :
    m9aab_05baa_odBoxOk 4
      ⟨1003, 1035, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_161 :
    m9aab_05baa_odBoxOk 4
      ⟨1035, 1067, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_162 :
    m9aab_05baa_odBoxOk 4
      ⟨1067, 1099, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_163 :
    m9aab_05baa_odBoxOk 4
      ⟨1099, 1131, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_164 :
    m9aab_05baa_odBoxOk 4
      ⟨1131, 1163, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_165 :
    m9aab_05baa_odBoxOk 4
      ⟨1163, 1195, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_166 :
    m9aab_05baa_odBoxOk 4
      ⟨1195, 1227, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_167 :
    m9aab_05baa_odBoxOk 4
      ⟨1227, 1259, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_168 :
    m9aab_05baa_odBoxOk 4
      ⟨1259, 1291, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_169 :
    m9aab_05baa_odBoxOk 4
      ⟨1291, 1323, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_170 :
    m9aab_05baa_odBoxOk 4
      ⟨1323, 1355, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_171 :
    m9aab_05baa_odBoxOk 4
      ⟨1355, 1387, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_172 :
    m9aab_05baa_odBoxOk 4
      ⟨1387, 1419, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_173 :
    m9aab_05baa_odBoxOk 4
      ⟨1419, 1483, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_174 :
    m9aab_05baa_odBoxOk 4
      ⟨1483, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05baa_pPos m9aab_05baa_pNeg m9aab_05baa_pPosCol m9aab_05baa_pNegCol
      16528 16536 43770 43795 32000 4
      48 1
      233 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05baa_pPos m9aab_05baa_pNeg m9aab_05baa_pPosCol m9aab_05baa_pNegCol
      16528 16536 43770 43795 32000 4
      48 1
      5 1 (m9aab_05baa_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_59 <|
  hr
private theorem m9aab_05baa_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05baa_pPos m9aab_05baa_pNeg m9aab_05baa_pPosCol m9aab_05baa_pNegCol
      16528 16536 43770 43795 32000 4
      48 1
      419 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05baa_pPos m9aab_05baa_pNeg m9aab_05baa_pPosCol m9aab_05baa_pNegCol
      16528 16536 43770 43795 32000 4
      48 1
      233 32 (m9aab_05baa_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_119 <|
  hr
private theorem m9aab_05baa_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05baa_pPos m9aab_05baa_pNeg m9aab_05baa_pPosCol m9aab_05baa_pNegCol
      16528 16536 43770 43795 32000 4
      48 1
      419 32 m9aab_05baa_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od4_174 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aab_05baa_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05baa_pPos m9aab_05baa_pNeg m9aab_05baa_pPosCol m9aab_05baa_pNegCol
      16528 16536 43770 43795 32000 4
      48 1
      5 1 m9aab_05baa_od4_boxes = true :=
  m9aab_05baa_od4_ok_s0 <|
  m9aab_05baa_od4_ok_s1 <|
  m9aab_05baa_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
