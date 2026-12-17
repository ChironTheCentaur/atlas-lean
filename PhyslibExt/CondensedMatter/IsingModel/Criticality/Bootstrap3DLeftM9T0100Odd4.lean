/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0100Core

/-!
# Mixed Odd Chunk 4 for `[0.515,0.516]x[1.383,1.3835]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9t01_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t01_00_od4_0 :
    m9t01_00_odBoxOk 4
      ⟨80, 81, 16, 43, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_1 :
    m9t01_00_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_2 :
    m9t01_00_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_3 :
    m9t01_00_odBoxOk 4
      ⟨83, 85, 16, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_4 :
    m9t01_00_odBoxOk 4
      ⟨85, 87, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_5 :
    m9t01_00_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_6 :
    m9t01_00_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_7 :
    m9t01_00_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_8 :
    m9t01_00_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_9 :
    m9t01_00_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_10 :
    m9t01_00_odBoxOk 4
      ⟨92, 93, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_11 :
    m9t01_00_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_12 :
    m9t01_00_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_13 :
    m9t01_00_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_14 :
    m9t01_00_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_15 :
    m9t01_00_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_16 :
    m9t01_00_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_17 :
    m9t01_00_odBoxOk 4
      ⟨192, 193, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_18 :
    m9t01_00_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_19 :
    m9t01_00_odBoxOk 4
      ⟨387, 388, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_20 :
    m9t01_00_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_21 :
    m9t01_00_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_22 :
    m9t01_00_odBoxOk 4
      ⟨390, 391, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_23 :
    m9t01_00_odBoxOk 4
      ⟨391, 392, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_24 :
    m9t01_00_odBoxOk 4
      ⟨392, 393, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_25 :
    m9t01_00_odBoxOk 4
      ⟨393, 394, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_26 :
    m9t01_00_odBoxOk 4
      ⟨394, 395, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_27 :
    m9t01_00_odBoxOk 4
      ⟨395, 396, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_28 :
    m9t01_00_odBoxOk 4
      ⟨198, 199, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_29 :
    m9t01_00_odBoxOk 4
      ⟨199, 200, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_30 :
    m9t01_00_odBoxOk 4
      ⟨200, 201, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_31 :
    m9t01_00_odBoxOk 4
      ⟨201, 202, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_32 :
    m9t01_00_odBoxOk 4
      ⟨202, 203, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_33 :
    m9t01_00_odBoxOk 4
      ⟨203, 205, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_34 :
    m9t01_00_odBoxOk 4
      ⟨205, 207, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_35 :
    m9t01_00_odBoxOk 4
      ⟨207, 209, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_36 :
    m9t01_00_odBoxOk 4
      ⟨209, 211, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_37 :
    m9t01_00_odBoxOk 4
      ⟨211, 213, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_38 :
    m9t01_00_odBoxOk 4
      ⟨213, 215, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_39 :
    m9t01_00_odBoxOk 4
      ⟨215, 217, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_40 :
    m9t01_00_odBoxOk 4
      ⟨217, 219, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_41 :
    m9t01_00_odBoxOk 4
      ⟨219, 223, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_42 :
    m9t01_00_odBoxOk 4
      ⟨223, 227, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_43 :
    m9t01_00_odBoxOk 4
      ⟨227, 231, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_44 :
    m9t01_00_odBoxOk 4
      ⟨231, 235, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_45 :
    m9t01_00_odBoxOk 4
      ⟨235, 239, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_46 :
    m9t01_00_odBoxOk 4
      ⟨239, 243, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_47 :
    m9t01_00_odBoxOk 4
      ⟨243, 247, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_48 :
    m9t01_00_odBoxOk 4
      ⟨247, 251, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_49 :
    m9t01_00_odBoxOk 4
      ⟨251, 255, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_50 :
    m9t01_00_odBoxOk 4
      ⟨255, 259, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_51 :
    m9t01_00_odBoxOk 4
      ⟨259, 263, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_52 :
    m9t01_00_odBoxOk 4
      ⟨263, 267, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_53 :
    m9t01_00_odBoxOk 4
      ⟨267, 271, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_54 :
    m9t01_00_odBoxOk 4
      ⟨271, 275, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_55 :
    m9t01_00_odBoxOk 4
      ⟨275, 279, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_56 :
    m9t01_00_odBoxOk 4
      ⟨279, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_57 :
    m9t01_00_odBoxOk 4
      ⟨283, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_58 :
    m9t01_00_odBoxOk 4
      ⟨287, 291, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_59 :
    m9t01_00_odBoxOk 4
      ⟨291, 295, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_60 :
    m9t01_00_odBoxOk 4
      ⟨295, 299, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_61 :
    m9t01_00_odBoxOk 4
      ⟨299, 303, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_62 :
    m9t01_00_odBoxOk 4
      ⟨303, 307, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_63 :
    m9t01_00_odBoxOk 4
      ⟨307, 311, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_64 :
    m9t01_00_odBoxOk 4
      ⟨311, 315, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_65 :
    m9t01_00_odBoxOk 4
      ⟨315, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_66 :
    m9t01_00_odBoxOk 4
      ⟨319, 323, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_67 :
    m9t01_00_odBoxOk 4
      ⟨323, 327, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_68 :
    m9t01_00_odBoxOk 4
      ⟨327, 329, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_69 :
    m9t01_00_odBoxOk 4
      ⟨329, 331, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_70 :
    m9t01_00_odBoxOk 4
      ⟨331, 333, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_71 :
    m9t01_00_odBoxOk 4
      ⟨333, 335, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_72 :
    m9t01_00_odBoxOk 4
      ⟨335, 337, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_73 :
    m9t01_00_odBoxOk 4
      ⟨337, 339, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_74 :
    m9t01_00_odBoxOk 4
      ⟨339, 341, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_75 :
    m9t01_00_odBoxOk 4
      ⟨341, 343, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_76 :
    m9t01_00_odBoxOk 4
      ⟨343, 345, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_77 :
    m9t01_00_odBoxOk 4
      ⟨345, 347, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_78 :
    m9t01_00_odBoxOk 4
      ⟨347, 349, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_79 :
    m9t01_00_odBoxOk 4
      ⟨349, 351, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_80 :
    m9t01_00_odBoxOk 4
      ⟨351, 353, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_81 :
    m9t01_00_odBoxOk 4
      ⟨353, 355, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_82 :
    m9t01_00_odBoxOk 4
      ⟨355, 357, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_83 :
    m9t01_00_odBoxOk 4
      ⟨357, 359, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_84 :
    m9t01_00_odBoxOk 4
      ⟨359, 361, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_85 :
    m9t01_00_odBoxOk 4
      ⟨361, 363, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_86 :
    m9t01_00_odBoxOk 4
      ⟨363, 365, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_87 :
    m9t01_00_odBoxOk 4
      ⟨365, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_88 :
    m9t01_00_odBoxOk 4
      ⟨367, 371, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_89 :
    m9t01_00_odBoxOk 4
      ⟨371, 375, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_90 :
    m9t01_00_odBoxOk 4
      ⟨375, 379, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_91 :
    m9t01_00_odBoxOk 4
      ⟨379, 383, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_92 :
    m9t01_00_odBoxOk 4
      ⟨383, 387, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_93 :
    m9t01_00_odBoxOk 4
      ⟨387, 391, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_94 :
    m9t01_00_odBoxOk 4
      ⟨391, 395, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_95 :
    m9t01_00_odBoxOk 4
      ⟨395, 399, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_96 :
    m9t01_00_odBoxOk 4
      ⟨399, 403, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_97 :
    m9t01_00_odBoxOk 4
      ⟨403, 411, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_98 :
    m9t01_00_odBoxOk 4
      ⟨411, 419, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_99 :
    m9t01_00_odBoxOk 4
      ⟨419, 427, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_100 :
    m9t01_00_odBoxOk 4
      ⟨427, 435, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_101 :
    m9t01_00_odBoxOk 4
      ⟨435, 443, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_102 :
    m9t01_00_odBoxOk 4
      ⟨443, 451, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_103 :
    m9t01_00_odBoxOk 4
      ⟨451, 459, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_104 :
    m9t01_00_odBoxOk 4
      ⟨459, 467, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_105 :
    m9t01_00_odBoxOk 4
      ⟨467, 475, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_106 :
    m9t01_00_odBoxOk 4
      ⟨475, 483, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_107 :
    m9t01_00_odBoxOk 4
      ⟨483, 499, 32, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_108 :
    m9t01_00_odBoxOk 4
      ⟨499, 515, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_109 :
    m9t01_00_odBoxOk 4
      ⟨515, 531, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_110 :
    m9t01_00_odBoxOk 4
      ⟨531, 547, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_111 :
    m9t01_00_odBoxOk 4
      ⟨547, 563, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_112 :
    m9t01_00_odBoxOk 4
      ⟨563, 579, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_113 :
    m9t01_00_odBoxOk 4
      ⟨579, 595, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_114 :
    m9t01_00_odBoxOk 4
      ⟨595, 611, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_115 :
    m9t01_00_odBoxOk 4
      ⟨611, 627, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_116 :
    m9t01_00_odBoxOk 4
      ⟨627, 643, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_117 :
    m9t01_00_odBoxOk 4
      ⟨643, 659, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_118 :
    m9t01_00_odBoxOk 4
      ⟨659, 675, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_119 :
    m9t01_00_odBoxOk 4
      ⟨675, 707, 32, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_120 :
    m9t01_00_odBoxOk 4
      ⟨707, 739, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_121 :
    m9t01_00_odBoxOk 4
      ⟨739, 771, 32, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_122 :
    m9t01_00_odBoxOk 4
      ⟨771, 803, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_123 :
    m9t01_00_odBoxOk 4
      ⟨803, 835, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_124 :
    m9t01_00_odBoxOk 4
      ⟨835, 867, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_125 :
    m9t01_00_odBoxOk 4
      ⟨867, 899, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_126 :
    m9t01_00_odBoxOk 4
      ⟨899, 931, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_127 :
    m9t01_00_odBoxOk 4
      ⟨931, 963, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_128 :
    m9t01_00_odBoxOk 4
      ⟨963, 995, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_129 :
    m9t01_00_odBoxOk 4
      ⟨995, 1027, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_130 :
    m9t01_00_odBoxOk 4
      ⟨1027, 1059, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_131 :
    m9t01_00_odBoxOk 4
      ⟨1059, 1123, 32, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_132 :
    m9t01_00_odBoxOk 4
      ⟨1123, 1187, 32, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_133 :
    m9t01_00_odBoxOk 4
      ⟨1187, 1251, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_134 :
    m9t01_00_odBoxOk 4
      ⟨1251, 1315, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_135 :
    m9t01_00_odBoxOk 4
      ⟨1315, 1379, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_136 :
    m9t01_00_odBoxOk 4
      ⟨1379, 1443, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_137 :
    m9t01_00_odBoxOk 4
      ⟨1443, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_00_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01_00_pPos m9t01_00_pNeg m9t01_00_pPosCol m9t01_00_pNegCol
      1030 1032 2766 2767 2000 4
      48 1
      295 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01_00_pPos m9t01_00_pNeg m9t01_00_pPosCol m9t01_00_pNegCol
      1030 1032 2766 2767 2000 4
      48 1
      5 1 (m9t01_00_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_59 <|
  hr
private theorem m9t01_00_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01_00_pPos m9t01_00_pNeg m9t01_00_pPosCol m9t01_00_pNegCol
      1030 1032 2766 2767 2000 4
      48 1
      707 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01_00_pPos m9t01_00_pNeg m9t01_00_pPosCol m9t01_00_pNegCol
      1030 1032 2766 2767 2000 4
      48 1
      295 32 (m9t01_00_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_119 <|
  hr
private theorem m9t01_00_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01_00_pPos m9t01_00_pNeg m9t01_00_pPosCol m9t01_00_pNegCol
      1030 1032 2766 2767 2000 4
      48 1
      707 32 m9t01_00_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_00_od4_137 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t01_00_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01_00_pPos m9t01_00_pNeg m9t01_00_pPosCol m9t01_00_pNegCol
      1030 1032 2766 2767 2000 4
      48 1
      5 1 m9t01_00_od4_boxes = true :=
  m9t01_00_od4_ok_s0 <|
  m9t01_00_od4_ok_s1 <|
  m9t01_00_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
