/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6P1D00bbaaCore

/-!
# Mixed Odd Chunk 4 for `[0.518225,0.518312]x[1.3935,1.39375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b6p1d_00bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6p1d_00bbaa_od4_0 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨320, 321, 64, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_1 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨321, 323, 64, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_2 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨323, 327, 64, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_3 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨327, 331, 64, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_4 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨331, 339, 64, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_5 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨339, 347, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_6 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨347, 355, 64, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_7 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨355, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_8 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨359, 363, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_9 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨363, 367, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_10 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨367, 371, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_11 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨371, 375, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_12 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨375, 377, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_13 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨377, 379, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_14 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨379, 381, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_15 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨381, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_16 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨383, 385, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_17 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨385, 387, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_18 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_19 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_20 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_21 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨390, 391, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_22 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_23 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨783, 784, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_24 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨784, 785, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_25 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨785, 786, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_26 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨786, 787, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_27 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨787, 788, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_28 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨394, 395, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_29 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨395, 396, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_30 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨396, 397, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_31 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨397, 398, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_32 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨199, 200, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_33 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨200, 201, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_34 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨201, 202, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_35 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨202, 203, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_36 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨203, 205, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_37 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨205, 207, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_38 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨207, 209, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_39 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨209, 211, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_40 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨211, 213, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_41 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨213, 215, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_42 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨215, 217, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_43 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨217, 221, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_44 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨221, 225, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_45 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨225, 229, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_46 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨229, 233, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_47 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨233, 237, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_48 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨237, 241, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_49 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨241, 245, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_50 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨245, 249, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_51 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨249, 253, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_52 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨253, 257, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_53 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨257, 261, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_54 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨261, 265, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_55 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨265, 269, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_56 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨269, 273, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_57 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨273, 277, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_58 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨277, 281, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_59 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨281, 285, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_60 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨285, 289, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_61 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨289, 293, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_62 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨293, 297, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_63 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨297, 301, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_64 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨301, 305, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_65 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨305, 309, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_66 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨309, 313, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_67 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨313, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_68 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨317, 321, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_69 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨321, 325, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_70 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨325, 327, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_71 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨327, 329, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_72 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨329, 331, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_73 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨331, 333, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_74 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨333, 335, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_75 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨335, 337, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_76 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨337, 339, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_77 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨339, 341, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_78 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨341, 343, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_79 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨343, 345, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_80 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨345, 347, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_81 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨347, 349, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_82 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨349, 351, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_83 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨351, 353, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_84 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨353, 355, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_85 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨355, 357, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_86 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨357, 359, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_87 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨359, 361, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_88 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨361, 363, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_89 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨363, 365, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_90 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨365, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_91 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨367, 371, 32, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_92 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨371, 375, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_93 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨375, 379, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_94 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨379, 383, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_95 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨383, 387, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_96 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨387, 391, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_97 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨391, 395, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_98 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨395, 399, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_99 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨399, 403, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_100 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨403, 407, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_101 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨407, 415, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_102 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨415, 423, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_103 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨423, 431, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_104 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨431, 439, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_105 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨439, 447, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_106 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨447, 455, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_107 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨455, 463, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_108 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨463, 471, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_109 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨471, 479, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_110 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨479, 487, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_111 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨487, 495, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_112 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨495, 511, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_113 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨511, 527, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_114 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨527, 543, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_115 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨543, 559, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_116 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨559, 575, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_117 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨575, 591, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_118 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨591, 607, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_119 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨607, 623, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_120 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨623, 639, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_121 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨639, 655, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_122 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨655, 671, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_123 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨671, 687, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_124 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨687, 703, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_125 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨703, 735, 32, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_126 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨735, 767, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_127 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨767, 799, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_128 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨799, 831, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_129 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨831, 863, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_130 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨863, 895, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_131 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨895, 927, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_132 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨927, 959, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_133 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨959, 991, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_134 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨991, 1023, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_135 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨1023, 1055, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_136 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨1055, 1087, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_137 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨1087, 1119, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_138 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨1119, 1151, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_139 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨1151, 1215, 32, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_140 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨1215, 1279, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_141 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨1279, 1343, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_142 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨1343, 1407, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_143 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨1407, 1471, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_144 :
    b6p1d_00bbaa_odBoxOk 4
      ⟨1471, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbaa_pPos b6p1d_00bbaa_pNeg b6p1d_00bbaa_pPosCol b6p1d_00bbaa_pNegCol
      41458 41465 111480 111500 80000 4
      48 1
      285 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbaa_pPos b6p1d_00bbaa_pNeg b6p1d_00bbaa_pPosCol b6p1d_00bbaa_pNegCol
      41458 41465 111480 111500 80000 4
      48 1
      5 1 (b6p1d_00bbaa_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_59 <|
  hr
private theorem b6p1d_00bbaa_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbaa_pPos b6p1d_00bbaa_pNeg b6p1d_00bbaa_pPosCol b6p1d_00bbaa_pNegCol
      41458 41465 111480 111500 80000 4
      48 1
      623 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbaa_pPos b6p1d_00bbaa_pNeg b6p1d_00bbaa_pPosCol b6p1d_00bbaa_pNegCol
      41458 41465 111480 111500 80000 4
      48 1
      285 32 (b6p1d_00bbaa_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_119 <|
  hr
private theorem b6p1d_00bbaa_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbaa_pPos b6p1d_00bbaa_pNeg b6p1d_00bbaa_pPosCol b6p1d_00bbaa_pNegCol
      41458 41465 111480 111500 80000 4
      48 1
      623 32 b6p1d_00bbaa_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od4_144 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6p1d_00bbaa_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbaa_pPos b6p1d_00bbaa_pNeg b6p1d_00bbaa_pPosCol b6p1d_00bbaa_pNegCol
      41458 41465 111480 111500 80000 4
      48 1
      5 1 b6p1d_00bbaa_od4_boxes = true :=
  b6p1d_00bbaa_od4_ok_s0 <|
  b6p1d_00bbaa_od4_ok_s1 <|
  b6p1d_00bbaa_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
