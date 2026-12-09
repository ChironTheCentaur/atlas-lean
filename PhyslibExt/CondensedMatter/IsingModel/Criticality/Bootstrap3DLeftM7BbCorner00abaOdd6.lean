/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner00abaCore

/-!
# Mixed Odd Chunk 6 for `[0.51425,0.515]x[1.35375,1.354688]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m7bbco_00aba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbco_00aba_od6_0 :
    m7bbco_00aba_odBoxOk 6
      ⟨56, 57, 8, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_1 :
    m7bbco_00aba_odBoxOk 6
      ⟨57, 58, 8, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_2 :
    m7bbco_00aba_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_3 :
    m7bbco_00aba_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_4 :
    m7bbco_00aba_odBoxOk 6
      ⟨118, 119, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_5 :
    m7bbco_00aba_odBoxOk 6
      ⟨119, 120, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_6 :
    m7bbco_00aba_odBoxOk 6
      ⟨240, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_7 :
    m7bbco_00aba_odBoxOk 6
      ⟨241, 242, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_8 :
    m7bbco_00aba_odBoxOk 6
      ⟨242, 243, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_9 :
    m7bbco_00aba_odBoxOk 6
      ⟨486, 487, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_10 :
    m7bbco_00aba_odBoxOk 6
      ⟨487, 488, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_11 :
    m7bbco_00aba_odBoxOk 6
      ⟨488, 489, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_12 :
    m7bbco_00aba_odBoxOk 6
      ⟨978, 979, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_13 :
    m7bbco_00aba_odBoxOk 6
      ⟨979, 980, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_14 :
    m7bbco_00aba_odBoxOk 6
      ⟨980, 981, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_15 :
    m7bbco_00aba_odBoxOk 6
      ⟨981, 982, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_16 :
    m7bbco_00aba_odBoxOk 6
      ⟨982, 983, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_17 :
    m7bbco_00aba_odBoxOk 6
      ⟨983, 984, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_18 :
    m7bbco_00aba_odBoxOk 6
      ⟨984, 985, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_19 :
    m7bbco_00aba_odBoxOk 6
      ⟨985, 986, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_20 :
    m7bbco_00aba_odBoxOk 6
      ⟨493, 494, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_21 :
    m7bbco_00aba_odBoxOk 6
      ⟨494, 495, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_22 :
    m7bbco_00aba_odBoxOk 6
      ⟨495, 496, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_23 :
    m7bbco_00aba_odBoxOk 6
      ⟨248, 249, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_24 :
    m7bbco_00aba_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_25 :
    m7bbco_00aba_odBoxOk 6
      ⟨250, 251, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_26 :
    m7bbco_00aba_odBoxOk 6
      ⟨251, 252, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_27 :
    m7bbco_00aba_odBoxOk 6
      ⟨252, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_28 :
    m7bbco_00aba_odBoxOk 6
      ⟨253, 255, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_29 :
    m7bbco_00aba_odBoxOk 6
      ⟨255, 257, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_30 :
    m7bbco_00aba_odBoxOk 6
      ⟨257, 259, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_31 :
    m7bbco_00aba_odBoxOk 6
      ⟨259, 261, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_32 :
    m7bbco_00aba_odBoxOk 6
      ⟨261, 263, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_33 :
    m7bbco_00aba_odBoxOk 6
      ⟨263, 265, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_34 :
    m7bbco_00aba_odBoxOk 6
      ⟨265, 267, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_35 :
    m7bbco_00aba_odBoxOk 6
      ⟨267, 271, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_36 :
    m7bbco_00aba_odBoxOk 6
      ⟨271, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_37 :
    m7bbco_00aba_odBoxOk 6
      ⟨275, 279, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_38 :
    m7bbco_00aba_odBoxOk 6
      ⟨279, 283, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_39 :
    m7bbco_00aba_odBoxOk 6
      ⟨283, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_40 :
    m7bbco_00aba_odBoxOk 6
      ⟨287, 291, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_41 :
    m7bbco_00aba_odBoxOk 6
      ⟨291, 295, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_42 :
    m7bbco_00aba_odBoxOk 6
      ⟨295, 299, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_43 :
    m7bbco_00aba_odBoxOk 6
      ⟨299, 303, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_44 :
    m7bbco_00aba_odBoxOk 6
      ⟨303, 307, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_45 :
    m7bbco_00aba_odBoxOk 6
      ⟨307, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_46 :
    m7bbco_00aba_odBoxOk 6
      ⟨311, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_47 :
    m7bbco_00aba_odBoxOk 6
      ⟨315, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_48 :
    m7bbco_00aba_odBoxOk 6
      ⟨319, 323, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_49 :
    m7bbco_00aba_odBoxOk 6
      ⟨323, 327, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_50 :
    m7bbco_00aba_odBoxOk 6
      ⟨327, 331, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_51 :
    m7bbco_00aba_odBoxOk 6
      ⟨331, 335, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_52 :
    m7bbco_00aba_odBoxOk 6
      ⟨335, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_53 :
    m7bbco_00aba_odBoxOk 6
      ⟨339, 343, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_54 :
    m7bbco_00aba_odBoxOk 6
      ⟨343, 347, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_55 :
    m7bbco_00aba_odBoxOk 6
      ⟨347, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_56 :
    m7bbco_00aba_odBoxOk 6
      ⟨351, 355, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_57 :
    m7bbco_00aba_odBoxOk 6
      ⟨355, 359, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_58 :
    m7bbco_00aba_odBoxOk 6
      ⟨359, 363, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_59 :
    m7bbco_00aba_odBoxOk 6
      ⟨363, 367, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_60 :
    m7bbco_00aba_odBoxOk 6
      ⟨367, 369, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_61 :
    m7bbco_00aba_odBoxOk 6
      ⟨369, 371, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_62 :
    m7bbco_00aba_odBoxOk 6
      ⟨371, 373, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_63 :
    m7bbco_00aba_odBoxOk 6
      ⟨373, 375, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_64 :
    m7bbco_00aba_odBoxOk 6
      ⟨375, 377, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_65 :
    m7bbco_00aba_odBoxOk 6
      ⟨377, 379, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_66 :
    m7bbco_00aba_odBoxOk 6
      ⟨379, 381, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_67 :
    m7bbco_00aba_odBoxOk 6
      ⟨381, 383, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_68 :
    m7bbco_00aba_odBoxOk 6
      ⟨383, 385, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_69 :
    m7bbco_00aba_odBoxOk 6
      ⟨385, 387, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_70 :
    m7bbco_00aba_odBoxOk 6
      ⟨387, 389, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_71 :
    m7bbco_00aba_odBoxOk 6
      ⟨389, 391, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_72 :
    m7bbco_00aba_odBoxOk 6
      ⟨391, 393, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_73 :
    m7bbco_00aba_odBoxOk 6
      ⟨393, 395, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_74 :
    m7bbco_00aba_odBoxOk 6
      ⟨395, 399, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_75 :
    m7bbco_00aba_odBoxOk 6
      ⟨399, 403, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_76 :
    m7bbco_00aba_odBoxOk 6
      ⟨403, 407, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_77 :
    m7bbco_00aba_odBoxOk 6
      ⟨407, 411, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_78 :
    m7bbco_00aba_odBoxOk 6
      ⟨411, 415, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_79 :
    m7bbco_00aba_odBoxOk 6
      ⟨415, 419, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_80 :
    m7bbco_00aba_odBoxOk 6
      ⟨419, 423, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_81 :
    m7bbco_00aba_odBoxOk 6
      ⟨423, 427, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_82 :
    m7bbco_00aba_odBoxOk 6
      ⟨427, 431, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_83 :
    m7bbco_00aba_odBoxOk 6
      ⟨431, 439, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_84 :
    m7bbco_00aba_odBoxOk 6
      ⟨439, 447, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_85 :
    m7bbco_00aba_odBoxOk 6
      ⟨447, 455, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_86 :
    m7bbco_00aba_odBoxOk 6
      ⟨455, 463, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_87 :
    m7bbco_00aba_odBoxOk 6
      ⟨463, 471, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_88 :
    m7bbco_00aba_odBoxOk 6
      ⟨471, 479, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_89 :
    m7bbco_00aba_odBoxOk 6
      ⟨479, 487, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_90 :
    m7bbco_00aba_odBoxOk 6
      ⟨487, 495, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_91 :
    m7bbco_00aba_odBoxOk 6
      ⟨495, 503, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_92 :
    m7bbco_00aba_odBoxOk 6
      ⟨503, 519, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_93 :
    m7bbco_00aba_odBoxOk 6
      ⟨519, 535, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_94 :
    m7bbco_00aba_odBoxOk 6
      ⟨535, 551, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_95 :
    m7bbco_00aba_odBoxOk 6
      ⟨551, 567, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_96 :
    m7bbco_00aba_odBoxOk 6
      ⟨567, 583, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_97 :
    m7bbco_00aba_odBoxOk 6
      ⟨583, 599, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_98 :
    m7bbco_00aba_odBoxOk 6
      ⟨599, 615, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_99 :
    m7bbco_00aba_odBoxOk 6
      ⟨615, 631, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_100 :
    m7bbco_00aba_odBoxOk 6
      ⟨631, 647, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_101 :
    m7bbco_00aba_odBoxOk 6
      ⟨647, 679, 32, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_102 :
    m7bbco_00aba_odBoxOk 6
      ⟨679, 711, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_103 :
    m7bbco_00aba_odBoxOk 6
      ⟨711, 743, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_104 :
    m7bbco_00aba_odBoxOk 6
      ⟨743, 775, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_105 :
    m7bbco_00aba_odBoxOk 6
      ⟨775, 807, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_106 :
    m7bbco_00aba_odBoxOk 6
      ⟨807, 839, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_107 :
    m7bbco_00aba_odBoxOk 6
      ⟨839, 871, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_108 :
    m7bbco_00aba_odBoxOk 6
      ⟨871, 903, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_109 :
    m7bbco_00aba_odBoxOk 6
      ⟨903, 935, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_110 :
    m7bbco_00aba_odBoxOk 6
      ⟨935, 999, 32, 19, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_111 :
    m7bbco_00aba_odBoxOk 6
      ⟨999, 1063, 32, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_112 :
    m7bbco_00aba_odBoxOk 6
      ⟨1063, 1127, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_113 :
    m7bbco_00aba_odBoxOk 6
      ⟨1127, 1191, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_114 :
    m7bbco_00aba_odBoxOk 6
      ⟨1191, 1255, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_115 :
    m7bbco_00aba_odBoxOk 6
      ⟨1255, 1319, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_116 :
    m7bbco_00aba_odBoxOk 6
      ⟨1319, 1383, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_117 :
    m7bbco_00aba_odBoxOk 6
      ⟨1383, 1447, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_118 :
    m7bbco_00aba_odBoxOk 6
      ⟨1447, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_pPos m7bbco_00aba_pNeg m7bbco_00aba_pPosCol m7bbco_00aba_pNegCol
      8228 8240 21660 21675 16000 6
      48 1
      367 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_pPos m7bbco_00aba_pNeg m7bbco_00aba_pPosCol m7bbco_00aba_pNegCol
      8228 8240 21660 21675 16000 6
      48 1
      7 1 (m7bbco_00aba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_59 <|
  hr
private theorem m7bbco_00aba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_pPos m7bbco_00aba_pNeg m7bbco_00aba_pPosCol m7bbco_00aba_pNegCol
      8228 8240 21660 21675 16000 6
      48 1
      367 32 m7bbco_00aba_od6_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od6_118 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbco_00aba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_pPos m7bbco_00aba_pNeg m7bbco_00aba_pPosCol m7bbco_00aba_pNegCol
      8228 8240 21660 21675 16000 6
      48 1
      7 1 m7bbco_00aba_od6_boxes = true :=
  m7bbco_00aba_od6_ok_s0 <|
  m7bbco_00aba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
