/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0500aaaabCore

/-!
# Mixed Odd Chunk 4 for `[0.515,0.515125]x[1.392125,1.39225]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9t05_00aaaab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t05_00aaaab_od4_0 :
    m9t05_00aaaab_odBoxOk 4
      ⟨160, 161, 32, 43, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_1 :
    m9t05_00aaaab_odBoxOk 4
      ⟨161, 163, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_2 :
    m9t05_00aaaab_odBoxOk 4
      ⟨163, 165, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_3 :
    m9t05_00aaaab_odBoxOk 4
      ⟨165, 169, 32, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_4 :
    m9t05_00aaaab_odBoxOk 4
      ⟨169, 173, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_5 :
    m9t05_00aaaab_odBoxOk 4
      ⟨173, 177, 32, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_6 :
    m9t05_00aaaab_odBoxOk 4
      ⟨177, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_7 :
    m9t05_00aaaab_odBoxOk 4
      ⟨179, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_8 :
    m9t05_00aaaab_odBoxOk 4
      ⟨181, 183, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_9 :
    m9t05_00aaaab_odBoxOk 4
      ⟨183, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_10 :
    m9t05_00aaaab_odBoxOk 4
      ⟨185, 187, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_11 :
    m9t05_00aaaab_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_12 :
    m9t05_00aaaab_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_13 :
    m9t05_00aaaab_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_14 :
    m9t05_00aaaab_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_15 :
    m9t05_00aaaab_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_16 :
    m9t05_00aaaab_odBoxOk 4
      ⟨192, 193, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_17 :
    m9t05_00aaaab_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_18 :
    m9t05_00aaaab_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_19 :
    m9t05_00aaaab_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_20 :
    m9t05_00aaaab_odBoxOk 4
      ⟨389, 390, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_21 :
    m9t05_00aaaab_odBoxOk 4
      ⟨390, 391, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_22 :
    m9t05_00aaaab_odBoxOk 4
      ⟨391, 392, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_23 :
    m9t05_00aaaab_odBoxOk 4
      ⟨392, 393, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_24 :
    m9t05_00aaaab_odBoxOk 4
      ⟨393, 394, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_25 :
    m9t05_00aaaab_odBoxOk 4
      ⟨394, 395, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_26 :
    m9t05_00aaaab_odBoxOk 4
      ⟨395, 396, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_27 :
    m9t05_00aaaab_odBoxOk 4
      ⟨198, 199, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_28 :
    m9t05_00aaaab_odBoxOk 4
      ⟨199, 200, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_29 :
    m9t05_00aaaab_odBoxOk 4
      ⟨200, 201, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_30 :
    m9t05_00aaaab_odBoxOk 4
      ⟨201, 202, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_31 :
    m9t05_00aaaab_odBoxOk 4
      ⟨202, 203, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_32 :
    m9t05_00aaaab_odBoxOk 4
      ⟨203, 205, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_33 :
    m9t05_00aaaab_odBoxOk 4
      ⟨205, 207, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_34 :
    m9t05_00aaaab_odBoxOk 4
      ⟨207, 209, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_35 :
    m9t05_00aaaab_odBoxOk 4
      ⟨209, 211, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_36 :
    m9t05_00aaaab_odBoxOk 4
      ⟨211, 213, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_37 :
    m9t05_00aaaab_odBoxOk 4
      ⟨213, 215, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_38 :
    m9t05_00aaaab_odBoxOk 4
      ⟨215, 217, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_39 :
    m9t05_00aaaab_odBoxOk 4
      ⟨217, 221, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_40 :
    m9t05_00aaaab_odBoxOk 4
      ⟨221, 225, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_41 :
    m9t05_00aaaab_odBoxOk 4
      ⟨225, 229, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_42 :
    m9t05_00aaaab_odBoxOk 4
      ⟨229, 233, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_43 :
    m9t05_00aaaab_odBoxOk 4
      ⟨233, 237, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_44 :
    m9t05_00aaaab_odBoxOk 4
      ⟨237, 241, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_45 :
    m9t05_00aaaab_odBoxOk 4
      ⟨241, 245, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_46 :
    m9t05_00aaaab_odBoxOk 4
      ⟨245, 249, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_47 :
    m9t05_00aaaab_odBoxOk 4
      ⟨249, 253, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_48 :
    m9t05_00aaaab_odBoxOk 4
      ⟨253, 257, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_49 :
    m9t05_00aaaab_odBoxOk 4
      ⟨257, 261, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_50 :
    m9t05_00aaaab_odBoxOk 4
      ⟨261, 265, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_51 :
    m9t05_00aaaab_odBoxOk 4
      ⟨265, 269, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_52 :
    m9t05_00aaaab_odBoxOk 4
      ⟨269, 273, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_53 :
    m9t05_00aaaab_odBoxOk 4
      ⟨273, 277, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_54 :
    m9t05_00aaaab_odBoxOk 4
      ⟨277, 281, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_55 :
    m9t05_00aaaab_odBoxOk 4
      ⟨281, 285, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_56 :
    m9t05_00aaaab_odBoxOk 4
      ⟨285, 289, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_57 :
    m9t05_00aaaab_odBoxOk 4
      ⟨289, 293, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_58 :
    m9t05_00aaaab_odBoxOk 4
      ⟨293, 297, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_59 :
    m9t05_00aaaab_odBoxOk 4
      ⟨297, 301, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_60 :
    m9t05_00aaaab_odBoxOk 4
      ⟨301, 305, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_61 :
    m9t05_00aaaab_odBoxOk 4
      ⟨305, 309, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_62 :
    m9t05_00aaaab_odBoxOk 4
      ⟨309, 313, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_63 :
    m9t05_00aaaab_odBoxOk 4
      ⟨313, 317, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_64 :
    m9t05_00aaaab_odBoxOk 4
      ⟨317, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_65 :
    m9t05_00aaaab_odBoxOk 4
      ⟨319, 321, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_66 :
    m9t05_00aaaab_odBoxOk 4
      ⟨321, 323, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_67 :
    m9t05_00aaaab_odBoxOk 4
      ⟨323, 325, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_68 :
    m9t05_00aaaab_odBoxOk 4
      ⟨325, 327, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_69 :
    m9t05_00aaaab_odBoxOk 4
      ⟨327, 329, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_70 :
    m9t05_00aaaab_odBoxOk 4
      ⟨329, 331, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_71 :
    m9t05_00aaaab_odBoxOk 4
      ⟨331, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_72 :
    m9t05_00aaaab_odBoxOk 4
      ⟨333, 335, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_73 :
    m9t05_00aaaab_odBoxOk 4
      ⟨335, 336, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_74 :
    m9t05_00aaaab_odBoxOk 4
      ⟨336, 337, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_75 :
    m9t05_00aaaab_odBoxOk 4
      ⟨337, 338, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_76 :
    m9t05_00aaaab_odBoxOk 4
      ⟨338, 339, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_77 :
    m9t05_00aaaab_odBoxOk 4
      ⟨339, 340, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_78 :
    m9t05_00aaaab_odBoxOk 4
      ⟨340, 341, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_79 :
    m9t05_00aaaab_odBoxOk 4
      ⟨341, 342, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_80 :
    m9t05_00aaaab_odBoxOk 4
      ⟨342, 343, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_81 :
    m9t05_00aaaab_odBoxOk 4
      ⟨343, 344, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_82 :
    m9t05_00aaaab_odBoxOk 4
      ⟨344, 345, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_83 :
    m9t05_00aaaab_odBoxOk 4
      ⟨345, 346, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_84 :
    m9t05_00aaaab_odBoxOk 4
      ⟨173, 174, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_85 :
    m9t05_00aaaab_odBoxOk 4
      ⟨174, 175, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_86 :
    m9t05_00aaaab_odBoxOk 4
      ⟨175, 176, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_87 :
    m9t05_00aaaab_odBoxOk 4
      ⟨176, 177, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_88 :
    m9t05_00aaaab_odBoxOk 4
      ⟨177, 178, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_89 :
    m9t05_00aaaab_odBoxOk 4
      ⟨178, 179, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_90 :
    m9t05_00aaaab_odBoxOk 4
      ⟨179, 180, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_91 :
    m9t05_00aaaab_odBoxOk 4
      ⟨180, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_92 :
    m9t05_00aaaab_odBoxOk 4
      ⟨181, 183, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_93 :
    m9t05_00aaaab_odBoxOk 4
      ⟨183, 185, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_94 :
    m9t05_00aaaab_odBoxOk 4
      ⟨185, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_95 :
    m9t05_00aaaab_odBoxOk 4
      ⟨187, 189, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_96 :
    m9t05_00aaaab_odBoxOk 4
      ⟨189, 191, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_97 :
    m9t05_00aaaab_odBoxOk 4
      ⟨191, 193, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_98 :
    m9t05_00aaaab_odBoxOk 4
      ⟨193, 195, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_99 :
    m9t05_00aaaab_odBoxOk 4
      ⟨195, 197, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_100 :
    m9t05_00aaaab_odBoxOk 4
      ⟨197, 199, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_101 :
    m9t05_00aaaab_odBoxOk 4
      ⟨199, 203, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_102 :
    m9t05_00aaaab_odBoxOk 4
      ⟨203, 207, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_103 :
    m9t05_00aaaab_odBoxOk 4
      ⟨207, 211, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_104 :
    m9t05_00aaaab_odBoxOk 4
      ⟨211, 215, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_105 :
    m9t05_00aaaab_odBoxOk 4
      ⟨215, 219, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_106 :
    m9t05_00aaaab_odBoxOk 4
      ⟨219, 223, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_107 :
    m9t05_00aaaab_odBoxOk 4
      ⟨223, 227, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_108 :
    m9t05_00aaaab_odBoxOk 4
      ⟨227, 231, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_109 :
    m9t05_00aaaab_odBoxOk 4
      ⟨231, 235, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_110 :
    m9t05_00aaaab_odBoxOk 4
      ⟨235, 239, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_111 :
    m9t05_00aaaab_odBoxOk 4
      ⟨239, 247, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_112 :
    m9t05_00aaaab_odBoxOk 4
      ⟨247, 255, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_113 :
    m9t05_00aaaab_odBoxOk 4
      ⟨255, 263, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_114 :
    m9t05_00aaaab_odBoxOk 4
      ⟨263, 271, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_115 :
    m9t05_00aaaab_odBoxOk 4
      ⟨271, 279, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_116 :
    m9t05_00aaaab_odBoxOk 4
      ⟨279, 287, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_117 :
    m9t05_00aaaab_odBoxOk 4
      ⟨287, 295, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_118 :
    m9t05_00aaaab_odBoxOk 4
      ⟨295, 303, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_119 :
    m9t05_00aaaab_odBoxOk 4
      ⟨303, 311, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_120 :
    m9t05_00aaaab_odBoxOk 4
      ⟨311, 319, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_121 :
    m9t05_00aaaab_odBoxOk 4
      ⟨319, 327, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_122 :
    m9t05_00aaaab_odBoxOk 4
      ⟨327, 335, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_123 :
    m9t05_00aaaab_odBoxOk 4
      ⟨335, 343, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_124 :
    m9t05_00aaaab_odBoxOk 4
      ⟨343, 359, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_125 :
    m9t05_00aaaab_odBoxOk 4
      ⟨359, 375, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_126 :
    m9t05_00aaaab_odBoxOk 4
      ⟨375, 391, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_127 :
    m9t05_00aaaab_odBoxOk 4
      ⟨391, 407, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_128 :
    m9t05_00aaaab_odBoxOk 4
      ⟨407, 423, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_129 :
    m9t05_00aaaab_odBoxOk 4
      ⟨423, 439, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_130 :
    m9t05_00aaaab_odBoxOk 4
      ⟨439, 455, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_131 :
    m9t05_00aaaab_odBoxOk 4
      ⟨455, 471, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_132 :
    m9t05_00aaaab_odBoxOk 4
      ⟨471, 487, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_133 :
    m9t05_00aaaab_odBoxOk 4
      ⟨487, 503, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_134 :
    m9t05_00aaaab_odBoxOk 4
      ⟨503, 519, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_135 :
    m9t05_00aaaab_odBoxOk 4
      ⟨519, 535, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_136 :
    m9t05_00aaaab_odBoxOk 4
      ⟨535, 551, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_137 :
    m9t05_00aaaab_odBoxOk 4
      ⟨551, 567, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_138 :
    m9t05_00aaaab_odBoxOk 4
      ⟨567, 599, 16, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_139 :
    m9t05_00aaaab_odBoxOk 4
      ⟨599, 631, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_140 :
    m9t05_00aaaab_odBoxOk 4
      ⟨631, 663, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_141 :
    m9t05_00aaaab_odBoxOk 4
      ⟨663, 695, 16, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_142 :
    m9t05_00aaaab_odBoxOk 4
      ⟨695, 727, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_143 :
    m9t05_00aaaab_odBoxOk 4
      ⟨727, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_00aaaab_pPos m9t05_00aaaab_pNeg m9t05_00aaaab_pPosCol m9t05_00aaaab_pNegCol
      4120 4121 11137 11138 8000 4
      48 1
      301 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_00aaaab_pPos m9t05_00aaaab_pNeg m9t05_00aaaab_pPosCol m9t05_00aaaab_pNegCol
      4120 4121 11137 11138 8000 4
      48 1
      5 1 (m9t05_00aaaab_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_59 <|
  hr
private theorem m9t05_00aaaab_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_00aaaab_pPos m9t05_00aaaab_pNeg m9t05_00aaaab_pPosCol m9t05_00aaaab_pNegCol
      4120 4121 11137 11138 8000 4
      48 1
      311 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_00aaaab_pPos m9t05_00aaaab_pNeg m9t05_00aaaab_pPosCol m9t05_00aaaab_pNegCol
      4120 4121 11137 11138 8000 4
      48 1
      301 32 (m9t05_00aaaab_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_119 <|
  hr
private theorem m9t05_00aaaab_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_00aaaab_pPos m9t05_00aaaab_pNeg m9t05_00aaaab_pPosCol m9t05_00aaaab_pNegCol
      4120 4121 11137 11138 8000 4
      48 1
      311 16 m9t05_00aaaab_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od4_143 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t05_00aaaab_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_00aaaab_pPos m9t05_00aaaab_pNeg m9t05_00aaaab_pPosCol m9t05_00aaaab_pNegCol
      4120 4121 11137 11138 8000 4
      48 1
      5 1 m9t05_00aaaab_od4_boxes = true :=
  m9t05_00aaaab_od4_ok_s0 <|
  m9t05_00aaaab_od4_ok_s1 <|
  m9t05_00aaaab_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
