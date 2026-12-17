/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiB02bCore

/-!
# Mixed Odd Chunk 6 for `[0.512,0.5135]x[1.378125,1.38]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m7bbhb_02b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbhb_02b_od6_0 :
    m7bbhb_02b_odBoxOk 6
      ⟨56, 57, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_1 :
    m7bbhb_02b_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_2 :
    m7bbhb_02b_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_3 :
    m7bbhb_02b_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_4 :
    m7bbhb_02b_odBoxOk 6
      ⟨117, 118, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_5 :
    m7bbhb_02b_odBoxOk 6
      ⟨118, 119, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_6 :
    m7bbhb_02b_odBoxOk 6
      ⟨119, 120, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_7 :
    m7bbhb_02b_odBoxOk 6
      ⟨240, 241, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_8 :
    m7bbhb_02b_odBoxOk 6
      ⟨241, 242, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_9 :
    m7bbhb_02b_odBoxOk 6
      ⟨242, 243, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_10 :
    m7bbhb_02b_odBoxOk 6
      ⟨243, 244, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_11 :
    m7bbhb_02b_odBoxOk 6
      ⟨244, 245, 32, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_12 :
    m7bbhb_02b_odBoxOk 6
      ⟨490, 491, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_13 :
    m7bbhb_02b_odBoxOk 6
      ⟨491, 492, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_14 :
    m7bbhb_02b_odBoxOk 6
      ⟨246, 247, 32, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_15 :
    m7bbhb_02b_odBoxOk 6
      ⟨247, 248, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_16 :
    m7bbhb_02b_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_17 :
    m7bbhb_02b_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_18 :
    m7bbhb_02b_odBoxOk 6
      ⟨250, 251, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_19 :
    m7bbhb_02b_odBoxOk 6
      ⟨251, 252, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_20 :
    m7bbhb_02b_odBoxOk 6
      ⟨252, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_21 :
    m7bbhb_02b_odBoxOk 6
      ⟨253, 255, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_22 :
    m7bbhb_02b_odBoxOk 6
      ⟨255, 257, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_23 :
    m7bbhb_02b_odBoxOk 6
      ⟨257, 259, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_24 :
    m7bbhb_02b_odBoxOk 6
      ⟨259, 261, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_25 :
    m7bbhb_02b_odBoxOk 6
      ⟨261, 263, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_26 :
    m7bbhb_02b_odBoxOk 6
      ⟨263, 265, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_27 :
    m7bbhb_02b_odBoxOk 6
      ⟨265, 267, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_28 :
    m7bbhb_02b_odBoxOk 6
      ⟨267, 269, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_29 :
    m7bbhb_02b_odBoxOk 6
      ⟨269, 271, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_30 :
    m7bbhb_02b_odBoxOk 6
      ⟨271, 275, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_31 :
    m7bbhb_02b_odBoxOk 6
      ⟨275, 279, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_32 :
    m7bbhb_02b_odBoxOk 6
      ⟨279, 283, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_33 :
    m7bbhb_02b_odBoxOk 6
      ⟨283, 287, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_34 :
    m7bbhb_02b_odBoxOk 6
      ⟨287, 291, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_35 :
    m7bbhb_02b_odBoxOk 6
      ⟨291, 295, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_36 :
    m7bbhb_02b_odBoxOk 6
      ⟨295, 299, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_37 :
    m7bbhb_02b_odBoxOk 6
      ⟨299, 303, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_38 :
    m7bbhb_02b_odBoxOk 6
      ⟨303, 307, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_39 :
    m7bbhb_02b_odBoxOk 6
      ⟨307, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_40 :
    m7bbhb_02b_odBoxOk 6
      ⟨311, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_41 :
    m7bbhb_02b_odBoxOk 6
      ⟨315, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_42 :
    m7bbhb_02b_odBoxOk 6
      ⟨319, 323, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_43 :
    m7bbhb_02b_odBoxOk 6
      ⟨323, 327, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_44 :
    m7bbhb_02b_odBoxOk 6
      ⟨327, 331, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_45 :
    m7bbhb_02b_odBoxOk 6
      ⟨331, 335, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_46 :
    m7bbhb_02b_odBoxOk 6
      ⟨335, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_47 :
    m7bbhb_02b_odBoxOk 6
      ⟨339, 343, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_48 :
    m7bbhb_02b_odBoxOk 6
      ⟨343, 347, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_49 :
    m7bbhb_02b_odBoxOk 6
      ⟨347, 351, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_50 :
    m7bbhb_02b_odBoxOk 6
      ⟨351, 355, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_51 :
    m7bbhb_02b_odBoxOk 6
      ⟨355, 359, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_52 :
    m7bbhb_02b_odBoxOk 6
      ⟨359, 363, 32, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_53 :
    m7bbhb_02b_odBoxOk 6
      ⟨363, 365, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_54 :
    m7bbhb_02b_odBoxOk 6
      ⟨365, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_55 :
    m7bbhb_02b_odBoxOk 6
      ⟨367, 369, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_56 :
    m7bbhb_02b_odBoxOk 6
      ⟨369, 371, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_57 :
    m7bbhb_02b_odBoxOk 6
      ⟨371, 373, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_58 :
    m7bbhb_02b_odBoxOk 6
      ⟨373, 375, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_59 :
    m7bbhb_02b_odBoxOk 6
      ⟨375, 377, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_60 :
    m7bbhb_02b_odBoxOk 6
      ⟨377, 379, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_61 :
    m7bbhb_02b_odBoxOk 6
      ⟨379, 381, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_62 :
    m7bbhb_02b_odBoxOk 6
      ⟨381, 383, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_63 :
    m7bbhb_02b_odBoxOk 6
      ⟨383, 385, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_64 :
    m7bbhb_02b_odBoxOk 6
      ⟨385, 387, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_65 :
    m7bbhb_02b_odBoxOk 6
      ⟨387, 389, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_66 :
    m7bbhb_02b_odBoxOk 6
      ⟨389, 391, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_67 :
    m7bbhb_02b_odBoxOk 6
      ⟨391, 393, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_68 :
    m7bbhb_02b_odBoxOk 6
      ⟨393, 395, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_69 :
    m7bbhb_02b_odBoxOk 6
      ⟨395, 397, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_70 :
    m7bbhb_02b_odBoxOk 6
      ⟨397, 399, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_71 :
    m7bbhb_02b_odBoxOk 6
      ⟨399, 401, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_72 :
    m7bbhb_02b_odBoxOk 6
      ⟨401, 403, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_73 :
    m7bbhb_02b_odBoxOk 6
      ⟨403, 407, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_74 :
    m7bbhb_02b_odBoxOk 6
      ⟨407, 411, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_75 :
    m7bbhb_02b_odBoxOk 6
      ⟨411, 415, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_76 :
    m7bbhb_02b_odBoxOk 6
      ⟨415, 419, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_77 :
    m7bbhb_02b_odBoxOk 6
      ⟨419, 423, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_78 :
    m7bbhb_02b_odBoxOk 6
      ⟨423, 427, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_79 :
    m7bbhb_02b_odBoxOk 6
      ⟨427, 431, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_80 :
    m7bbhb_02b_odBoxOk 6
      ⟨431, 435, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_81 :
    m7bbhb_02b_odBoxOk 6
      ⟨435, 439, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_82 :
    m7bbhb_02b_odBoxOk 6
      ⟨439, 443, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_83 :
    m7bbhb_02b_odBoxOk 6
      ⟨443, 447, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_84 :
    m7bbhb_02b_odBoxOk 6
      ⟨447, 455, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_85 :
    m7bbhb_02b_odBoxOk 6
      ⟨455, 463, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_86 :
    m7bbhb_02b_odBoxOk 6
      ⟨463, 471, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_87 :
    m7bbhb_02b_odBoxOk 6
      ⟨471, 479, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_88 :
    m7bbhb_02b_odBoxOk 6
      ⟨479, 487, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_89 :
    m7bbhb_02b_odBoxOk 6
      ⟨487, 495, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_90 :
    m7bbhb_02b_odBoxOk 6
      ⟨495, 503, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_91 :
    m7bbhb_02b_odBoxOk 6
      ⟨503, 511, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_92 :
    m7bbhb_02b_odBoxOk 6
      ⟨511, 519, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_93 :
    m7bbhb_02b_odBoxOk 6
      ⟨519, 527, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_94 :
    m7bbhb_02b_odBoxOk 6
      ⟨527, 535, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_95 :
    m7bbhb_02b_odBoxOk 6
      ⟨535, 551, 32, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_96 :
    m7bbhb_02b_odBoxOk 6
      ⟨551, 567, 32, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_97 :
    m7bbhb_02b_odBoxOk 6
      ⟨567, 583, 32, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_98 :
    m7bbhb_02b_odBoxOk 6
      ⟨583, 599, 32, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_99 :
    m7bbhb_02b_odBoxOk 6
      ⟨599, 615, 32, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_100 :
    m7bbhb_02b_odBoxOk 6
      ⟨615, 631, 32, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_101 :
    m7bbhb_02b_odBoxOk 6
      ⟨631, 647, 32, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_102 :
    m7bbhb_02b_odBoxOk 6
      ⟨647, 663, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_103 :
    m7bbhb_02b_odBoxOk 6
      ⟨663, 679, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_104 :
    m7bbhb_02b_odBoxOk 6
      ⟨679, 695, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_105 :
    m7bbhb_02b_odBoxOk 6
      ⟨695, 711, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_106 :
    m7bbhb_02b_odBoxOk 6
      ⟨711, 727, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_107 :
    m7bbhb_02b_odBoxOk 6
      ⟨727, 759, 32, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_108 :
    m7bbhb_02b_odBoxOk 6
      ⟨759, 791, 32, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_109 :
    m7bbhb_02b_odBoxOk 6
      ⟨791, 823, 32, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_110 :
    m7bbhb_02b_odBoxOk 6
      ⟨823, 855, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_111 :
    m7bbhb_02b_odBoxOk 6
      ⟨855, 887, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_112 :
    m7bbhb_02b_odBoxOk 6
      ⟨887, 919, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_113 :
    m7bbhb_02b_odBoxOk 6
      ⟨919, 951, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_114 :
    m7bbhb_02b_odBoxOk 6
      ⟨951, 983, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_115 :
    m7bbhb_02b_odBoxOk 6
      ⟨983, 1015, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_116 :
    m7bbhb_02b_odBoxOk 6
      ⟨1015, 1047, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_117 :
    m7bbhb_02b_odBoxOk 6
      ⟨1047, 1079, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_118 :
    m7bbhb_02b_odBoxOk 6
      ⟨1079, 1111, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_119 :
    m7bbhb_02b_odBoxOk 6
      ⟨1111, 1175, 32, 14, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_120 :
    m7bbhb_02b_odBoxOk 6
      ⟨1175, 1239, 32, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_121 :
    m7bbhb_02b_odBoxOk 6
      ⟨1239, 1303, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_122 :
    m7bbhb_02b_odBoxOk 6
      ⟨1303, 1367, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_123 :
    m7bbhb_02b_odBoxOk 6
      ⟨1367, 1431, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_124 :
    m7bbhb_02b_odBoxOk 6
      ⟨2862, 2967, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_125 :
    m7bbhb_02b_odBoxOk 6
      ⟨2967, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_pPos m7bbhb_02b_pNeg m7bbhb_02b_pPosCol m7bbhb_02b_pNegCol
      4096 4108 11025 11040 8000 6
      48 1
      377 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_pPos m7bbhb_02b_pNeg m7bbhb_02b_pPosCol m7bbhb_02b_pNegCol
      4096 4108 11025 11040 8000 6
      48 1
      7 1 (m7bbhb_02b_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_59 <|
  hr
private theorem m7bbhb_02b_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_pPos m7bbhb_02b_pNeg m7bbhb_02b_pPosCol m7bbhb_02b_pNegCol
      4096 4108 11025 11040 8000 6
      48 1
      1175 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_pPos m7bbhb_02b_pNeg m7bbhb_02b_pPosCol m7bbhb_02b_pNegCol
      4096 4108 11025 11040 8000 6
      48 1
      377 32 (m7bbhb_02b_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_119 <|
  hr
private theorem m7bbhb_02b_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_pPos m7bbhb_02b_pNeg m7bbhb_02b_pPosCol m7bbhb_02b_pNegCol
      4096 4108 11025 11040 8000 6
      48 1
      1175 32 m7bbhb_02b_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od6_125 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbhb_02b_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_pPos m7bbhb_02b_pNeg m7bbhb_02b_pPosCol m7bbhb_02b_pNegCol
      4096 4108 11025 11040 8000 6
      48 1
      7 1 m7bbhb_02b_od6_boxes = true :=
  m7bbhb_02b_od6_ok_s0 <|
  m7bbhb_02b_od6_ok_s1 <|
  m7bbhb_02b_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
