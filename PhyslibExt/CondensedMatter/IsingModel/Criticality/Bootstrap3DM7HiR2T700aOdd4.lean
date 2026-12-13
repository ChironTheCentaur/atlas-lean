/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM7HiR2T700aCore

/-!
# Mixed Odd Chunk 4 for `[0.51425,0.514625]x[1.37325,1.3745]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m7hr2t7_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hr2t7_00a_od4_0 :
    m7hr2t7_00a_odBoxOk 4
      ⟨80, 81, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_1 :
    m7hr2t7_00a_odBoxOk 4
      ⟨81, 83, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_2 :
    m7hr2t7_00a_odBoxOk 4
      ⟨83, 85, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_3 :
    m7hr2t7_00a_odBoxOk 4
      ⟨85, 87, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_4 :
    m7hr2t7_00a_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_5 :
    m7hr2t7_00a_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_6 :
    m7hr2t7_00a_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_7 :
    m7hr2t7_00a_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_8 :
    m7hr2t7_00a_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_9 :
    m7hr2t7_00a_odBoxOk 4
      ⟨92, 93, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_10 :
    m7hr2t7_00a_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_11 :
    m7hr2t7_00a_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_12 :
    m7hr2t7_00a_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_13 :
    m7hr2t7_00a_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_14 :
    m7hr2t7_00a_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_15 :
    m7hr2t7_00a_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_16 :
    m7hr2t7_00a_odBoxOk 4
      ⟨192, 193, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_17 :
    m7hr2t7_00a_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_18 :
    m7hr2t7_00a_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_19 :
    m7hr2t7_00a_odBoxOk 4
      ⟨388, 389, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_20 :
    m7hr2t7_00a_odBoxOk 4
      ⟨389, 390, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_21 :
    m7hr2t7_00a_odBoxOk 4
      ⟨390, 391, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_22 :
    m7hr2t7_00a_odBoxOk 4
      ⟨391, 392, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_23 :
    m7hr2t7_00a_odBoxOk 4
      ⟨392, 393, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_24 :
    m7hr2t7_00a_odBoxOk 4
      ⟨393, 394, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_25 :
    m7hr2t7_00a_odBoxOk 4
      ⟨197, 198, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_26 :
    m7hr2t7_00a_odBoxOk 4
      ⟨198, 199, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_27 :
    m7hr2t7_00a_odBoxOk 4
      ⟨199, 200, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_28 :
    m7hr2t7_00a_odBoxOk 4
      ⟨200, 201, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_29 :
    m7hr2t7_00a_odBoxOk 4
      ⟨201, 202, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_30 :
    m7hr2t7_00a_odBoxOk 4
      ⟨202, 203, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_31 :
    m7hr2t7_00a_odBoxOk 4
      ⟨203, 205, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_32 :
    m7hr2t7_00a_odBoxOk 4
      ⟨205, 207, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_33 :
    m7hr2t7_00a_odBoxOk 4
      ⟨207, 209, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_34 :
    m7hr2t7_00a_odBoxOk 4
      ⟨209, 211, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_35 :
    m7hr2t7_00a_odBoxOk 4
      ⟨211, 213, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_36 :
    m7hr2t7_00a_odBoxOk 4
      ⟨213, 215, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_37 :
    m7hr2t7_00a_odBoxOk 4
      ⟨215, 217, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_38 :
    m7hr2t7_00a_odBoxOk 4
      ⟨217, 219, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_39 :
    m7hr2t7_00a_odBoxOk 4
      ⟨219, 221, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_40 :
    m7hr2t7_00a_odBoxOk 4
      ⟨221, 223, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_41 :
    m7hr2t7_00a_odBoxOk 4
      ⟨223, 227, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_42 :
    m7hr2t7_00a_odBoxOk 4
      ⟨227, 231, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_43 :
    m7hr2t7_00a_odBoxOk 4
      ⟨231, 235, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_44 :
    m7hr2t7_00a_odBoxOk 4
      ⟨235, 239, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_45 :
    m7hr2t7_00a_odBoxOk 4
      ⟨239, 243, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_46 :
    m7hr2t7_00a_odBoxOk 4
      ⟨243, 247, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_47 :
    m7hr2t7_00a_odBoxOk 4
      ⟨247, 251, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_48 :
    m7hr2t7_00a_odBoxOk 4
      ⟨251, 255, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_49 :
    m7hr2t7_00a_odBoxOk 4
      ⟨255, 259, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_50 :
    m7hr2t7_00a_odBoxOk 4
      ⟨259, 263, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_51 :
    m7hr2t7_00a_odBoxOk 4
      ⟨263, 267, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_52 :
    m7hr2t7_00a_odBoxOk 4
      ⟨267, 271, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_53 :
    m7hr2t7_00a_odBoxOk 4
      ⟨271, 275, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_54 :
    m7hr2t7_00a_odBoxOk 4
      ⟨275, 279, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_55 :
    m7hr2t7_00a_odBoxOk 4
      ⟨279, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_56 :
    m7hr2t7_00a_odBoxOk 4
      ⟨283, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_57 :
    m7hr2t7_00a_odBoxOk 4
      ⟨287, 291, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_58 :
    m7hr2t7_00a_odBoxOk 4
      ⟨291, 295, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_59 :
    m7hr2t7_00a_odBoxOk 4
      ⟨295, 299, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_60 :
    m7hr2t7_00a_odBoxOk 4
      ⟨299, 303, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_61 :
    m7hr2t7_00a_odBoxOk 4
      ⟨303, 307, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_62 :
    m7hr2t7_00a_odBoxOk 4
      ⟨307, 311, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_63 :
    m7hr2t7_00a_odBoxOk 4
      ⟨311, 315, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_64 :
    m7hr2t7_00a_odBoxOk 4
      ⟨315, 319, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_65 :
    m7hr2t7_00a_odBoxOk 4
      ⟨319, 323, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_66 :
    m7hr2t7_00a_odBoxOk 4
      ⟨323, 327, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_67 :
    m7hr2t7_00a_odBoxOk 4
      ⟨327, 331, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_68 :
    m7hr2t7_00a_odBoxOk 4
      ⟨331, 335, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_69 :
    m7hr2t7_00a_odBoxOk 4
      ⟨335, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_70 :
    m7hr2t7_00a_odBoxOk 4
      ⟨339, 343, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_71 :
    m7hr2t7_00a_odBoxOk 4
      ⟨343, 347, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_72 :
    m7hr2t7_00a_odBoxOk 4
      ⟨347, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_73 :
    m7hr2t7_00a_odBoxOk 4
      ⟨351, 355, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_74 :
    m7hr2t7_00a_odBoxOk 4
      ⟨355, 359, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_75 :
    m7hr2t7_00a_odBoxOk 4
      ⟨359, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_76 :
    m7hr2t7_00a_odBoxOk 4
      ⟨363, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_77 :
    m7hr2t7_00a_odBoxOk 4
      ⟨367, 371, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_78 :
    m7hr2t7_00a_odBoxOk 4
      ⟨371, 375, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_79 :
    m7hr2t7_00a_odBoxOk 4
      ⟨375, 383, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_80 :
    m7hr2t7_00a_odBoxOk 4
      ⟨383, 391, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_81 :
    m7hr2t7_00a_odBoxOk 4
      ⟨391, 399, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_82 :
    m7hr2t7_00a_odBoxOk 4
      ⟨399, 407, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_83 :
    m7hr2t7_00a_odBoxOk 4
      ⟨407, 415, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_84 :
    m7hr2t7_00a_odBoxOk 4
      ⟨415, 423, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_85 :
    m7hr2t7_00a_odBoxOk 4
      ⟨423, 431, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_86 :
    m7hr2t7_00a_odBoxOk 4
      ⟨431, 439, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_87 :
    m7hr2t7_00a_odBoxOk 4
      ⟨439, 447, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_88 :
    m7hr2t7_00a_odBoxOk 4
      ⟨447, 455, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_89 :
    m7hr2t7_00a_odBoxOk 4
      ⟨455, 471, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_90 :
    m7hr2t7_00a_odBoxOk 4
      ⟨471, 487, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_91 :
    m7hr2t7_00a_odBoxOk 4
      ⟨487, 503, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_92 :
    m7hr2t7_00a_odBoxOk 4
      ⟨503, 519, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_93 :
    m7hr2t7_00a_odBoxOk 4
      ⟨519, 535, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_94 :
    m7hr2t7_00a_odBoxOk 4
      ⟨535, 551, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_95 :
    m7hr2t7_00a_odBoxOk 4
      ⟨551, 567, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_96 :
    m7hr2t7_00a_odBoxOk 4
      ⟨567, 583, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_97 :
    m7hr2t7_00a_odBoxOk 4
      ⟨583, 599, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_98 :
    m7hr2t7_00a_odBoxOk 4
      ⟨599, 631, 32, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_99 :
    m7hr2t7_00a_odBoxOk 4
      ⟨631, 663, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_100 :
    m7hr2t7_00a_odBoxOk 4
      ⟨663, 695, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_101 :
    m7hr2t7_00a_odBoxOk 4
      ⟨695, 727, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_102 :
    m7hr2t7_00a_odBoxOk 4
      ⟨727, 759, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_103 :
    m7hr2t7_00a_odBoxOk 4
      ⟨759, 791, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_104 :
    m7hr2t7_00a_odBoxOk 4
      ⟨791, 823, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_105 :
    m7hr2t7_00a_odBoxOk 4
      ⟨823, 855, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_106 :
    m7hr2t7_00a_odBoxOk 4
      ⟨855, 887, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_107 :
    m7hr2t7_00a_odBoxOk 4
      ⟨887, 951, 32, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_108 :
    m7hr2t7_00a_odBoxOk 4
      ⟨951, 1015, 32, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_109 :
    m7hr2t7_00a_odBoxOk 4
      ⟨1015, 1079, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_110 :
    m7hr2t7_00a_odBoxOk 4
      ⟨1079, 1143, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_111 :
    m7hr2t7_00a_odBoxOk 4
      ⟨1143, 1207, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_112 :
    m7hr2t7_00a_odBoxOk 4
      ⟨1207, 1271, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_113 :
    m7hr2t7_00a_odBoxOk 4
      ⟨1271, 1335, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_114 :
    m7hr2t7_00a_odBoxOk 4
      ⟨1335, 1399, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_115 :
    m7hr2t7_00a_odBoxOk 4
      ⟨1399, 1463, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_116 :
    m7hr2t7_00a_odBoxOk 4
      ⟨1463, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00a_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00a_pPos m7hr2t7_00a_pNeg m7hr2t7_00a_pPosCol m7hr2t7_00a_pNegCol
      4114 4117 10986 10996 8000 4
      48 1
      299 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00a_pPos m7hr2t7_00a_pNeg m7hr2t7_00a_pPosCol m7hr2t7_00a_pNegCol
      4114 4117 10986 10996 8000 4
      48 1
      5 1 (m7hr2t7_00a_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_59 <|
  hr
private theorem m7hr2t7_00a_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00a_pPos m7hr2t7_00a_pNeg m7hr2t7_00a_pPosCol m7hr2t7_00a_pNegCol
      4114 4117 10986 10996 8000 4
      48 1
      299 32 m7hr2t7_00a_od4_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00a_od4_116 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hr2t7_00a_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00a_pPos m7hr2t7_00a_pNeg m7hr2t7_00a_pPosCol m7hr2t7_00a_pNegCol
      4114 4117 10986 10996 8000 4
      48 1
      5 1 m7hr2t7_00a_od4_boxes = true :=
  m7hr2t7_00a_od4_ok_s0 <|
  m7hr2t7_00a_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
