/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3B07Core

/-!
# Mixed Odd Chunk 6 for `[0.51805,0.5184]x[1.39875,1.399]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b6r3b_07` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r3b_07_od6_0 :
    b6r3b_07_odBoxOk 6
      ⟨56, 57, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_1 :
    b6r3b_07_odBoxOk 6
      ⟨57, 58, 8, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_2 :
    b6r3b_07_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_3 :
    b6r3b_07_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_4 :
    b6r3b_07_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_5 :
    b6r3b_07_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_6 :
    b6r3b_07_odBoxOk 6
      ⟨120, 121, 16, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_7 :
    b6r3b_07_odBoxOk 6
      ⟨242, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_8 :
    b6r3b_07_odBoxOk 6
      ⟨243, 244, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_9 :
    b6r3b_07_odBoxOk 6
      ⟨244, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_10 :
    b6r3b_07_odBoxOk 6
      ⟨245, 246, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_11 :
    b6r3b_07_odBoxOk 6
      ⟨246, 247, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_12 :
    b6r3b_07_odBoxOk 6
      ⟨247, 248, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_13 :
    b6r3b_07_odBoxOk 6
      ⟨496, 497, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_14 :
    b6r3b_07_odBoxOk 6
      ⟨497, 498, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_15 :
    b6r3b_07_odBoxOk 6
      ⟨498, 499, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_16 :
    b6r3b_07_odBoxOk 6
      ⟨499, 500, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_17 :
    b6r3b_07_odBoxOk 6
      ⟨1000, 1001, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_18 :
    b6r3b_07_odBoxOk 6
      ⟨1001, 1002, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_19 :
    b6r3b_07_odBoxOk 6
      ⟨1002, 1003, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_20 :
    b6r3b_07_odBoxOk 6
      ⟨1003, 1004, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_21 :
    b6r3b_07_odBoxOk 6
      ⟨502, 503, 64, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_22 :
    b6r3b_07_odBoxOk 6
      ⟨503, 504, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_23 :
    b6r3b_07_odBoxOk 6
      ⟨504, 505, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_24 :
    b6r3b_07_odBoxOk 6
      ⟨505, 506, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_25 :
    b6r3b_07_odBoxOk 6
      ⟨253, 254, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_26 :
    b6r3b_07_odBoxOk 6
      ⟨254, 255, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_27 :
    b6r3b_07_odBoxOk 6
      ⟨255, 256, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_28 :
    b6r3b_07_odBoxOk 6
      ⟨256, 257, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_29 :
    b6r3b_07_odBoxOk 6
      ⟨257, 259, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_30 :
    b6r3b_07_odBoxOk 6
      ⟨259, 261, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_31 :
    b6r3b_07_odBoxOk 6
      ⟨261, 263, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_32 :
    b6r3b_07_odBoxOk 6
      ⟨263, 265, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_33 :
    b6r3b_07_odBoxOk 6
      ⟨265, 267, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_34 :
    b6r3b_07_odBoxOk 6
      ⟨267, 269, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_35 :
    b6r3b_07_odBoxOk 6
      ⟨269, 271, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_36 :
    b6r3b_07_odBoxOk 6
      ⟨271, 275, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_37 :
    b6r3b_07_odBoxOk 6
      ⟨275, 279, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_38 :
    b6r3b_07_odBoxOk 6
      ⟨279, 283, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_39 :
    b6r3b_07_odBoxOk 6
      ⟨283, 287, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_40 :
    b6r3b_07_odBoxOk 6
      ⟨287, 291, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_41 :
    b6r3b_07_odBoxOk 6
      ⟨291, 295, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_42 :
    b6r3b_07_odBoxOk 6
      ⟨295, 299, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_43 :
    b6r3b_07_odBoxOk 6
      ⟨299, 303, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_44 :
    b6r3b_07_odBoxOk 6
      ⟨303, 307, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_45 :
    b6r3b_07_odBoxOk 6
      ⟨307, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_46 :
    b6r3b_07_odBoxOk 6
      ⟨311, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_47 :
    b6r3b_07_odBoxOk 6
      ⟨315, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_48 :
    b6r3b_07_odBoxOk 6
      ⟨319, 323, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_49 :
    b6r3b_07_odBoxOk 6
      ⟨323, 327, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_50 :
    b6r3b_07_odBoxOk 6
      ⟨327, 331, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_51 :
    b6r3b_07_odBoxOk 6
      ⟨331, 335, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_52 :
    b6r3b_07_odBoxOk 6
      ⟨335, 339, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_53 :
    b6r3b_07_odBoxOk 6
      ⟨339, 343, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_54 :
    b6r3b_07_odBoxOk 6
      ⟨343, 347, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_55 :
    b6r3b_07_odBoxOk 6
      ⟨347, 351, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_56 :
    b6r3b_07_odBoxOk 6
      ⟨351, 355, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_57 :
    b6r3b_07_odBoxOk 6
      ⟨355, 359, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_58 :
    b6r3b_07_odBoxOk 6
      ⟨359, 363, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_59 :
    b6r3b_07_odBoxOk 6
      ⟨363, 365, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_60 :
    b6r3b_07_odBoxOk 6
      ⟨365, 367, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_61 :
    b6r3b_07_odBoxOk 6
      ⟨367, 369, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_62 :
    b6r3b_07_odBoxOk 6
      ⟨369, 371, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_63 :
    b6r3b_07_odBoxOk 6
      ⟨371, 373, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_64 :
    b6r3b_07_odBoxOk 6
      ⟨373, 375, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_65 :
    b6r3b_07_odBoxOk 6
      ⟨375, 377, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_66 :
    b6r3b_07_odBoxOk 6
      ⟨377, 379, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_67 :
    b6r3b_07_odBoxOk 6
      ⟨379, 381, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_68 :
    b6r3b_07_odBoxOk 6
      ⟨381, 383, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_69 :
    b6r3b_07_odBoxOk 6
      ⟨383, 385, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_70 :
    b6r3b_07_odBoxOk 6
      ⟨385, 387, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_71 :
    b6r3b_07_odBoxOk 6
      ⟨387, 389, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_72 :
    b6r3b_07_odBoxOk 6
      ⟨389, 391, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_73 :
    b6r3b_07_odBoxOk 6
      ⟨391, 395, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_74 :
    b6r3b_07_odBoxOk 6
      ⟨395, 399, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_75 :
    b6r3b_07_odBoxOk 6
      ⟨399, 403, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_76 :
    b6r3b_07_odBoxOk 6
      ⟨403, 407, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_77 :
    b6r3b_07_odBoxOk 6
      ⟨407, 411, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_78 :
    b6r3b_07_odBoxOk 6
      ⟨411, 415, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_79 :
    b6r3b_07_odBoxOk 6
      ⟨415, 419, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_80 :
    b6r3b_07_odBoxOk 6
      ⟨419, 423, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_81 :
    b6r3b_07_odBoxOk 6
      ⟨423, 431, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_82 :
    b6r3b_07_odBoxOk 6
      ⟨431, 439, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_83 :
    b6r3b_07_odBoxOk 6
      ⟨439, 447, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_84 :
    b6r3b_07_odBoxOk 6
      ⟨447, 455, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_85 :
    b6r3b_07_odBoxOk 6
      ⟨455, 463, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_86 :
    b6r3b_07_odBoxOk 6
      ⟨463, 471, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_87 :
    b6r3b_07_odBoxOk 6
      ⟨471, 479, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_88 :
    b6r3b_07_odBoxOk 6
      ⟨479, 487, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_89 :
    b6r3b_07_odBoxOk 6
      ⟨487, 503, 32, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_90 :
    b6r3b_07_odBoxOk 6
      ⟨503, 519, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_91 :
    b6r3b_07_odBoxOk 6
      ⟨519, 535, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_92 :
    b6r3b_07_odBoxOk 6
      ⟨535, 551, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_93 :
    b6r3b_07_odBoxOk 6
      ⟨551, 567, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_94 :
    b6r3b_07_odBoxOk 6
      ⟨567, 583, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_95 :
    b6r3b_07_odBoxOk 6
      ⟨583, 599, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_96 :
    b6r3b_07_odBoxOk 6
      ⟨599, 615, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_97 :
    b6r3b_07_odBoxOk 6
      ⟨615, 631, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_98 :
    b6r3b_07_odBoxOk 6
      ⟨631, 663, 32, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_99 :
    b6r3b_07_odBoxOk 6
      ⟨663, 695, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_100 :
    b6r3b_07_odBoxOk 6
      ⟨695, 727, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_101 :
    b6r3b_07_odBoxOk 6
      ⟨727, 759, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_102 :
    b6r3b_07_odBoxOk 6
      ⟨759, 791, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_103 :
    b6r3b_07_odBoxOk 6
      ⟨791, 823, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_104 :
    b6r3b_07_odBoxOk 6
      ⟨823, 855, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_105 :
    b6r3b_07_odBoxOk 6
      ⟨855, 887, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_106 :
    b6r3b_07_odBoxOk 6
      ⟨887, 919, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_107 :
    b6r3b_07_odBoxOk 6
      ⟨919, 951, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_108 :
    b6r3b_07_odBoxOk 6
      ⟨951, 1015, 32, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_109 :
    b6r3b_07_odBoxOk 6
      ⟨1015, 1079, 32, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_110 :
    b6r3b_07_odBoxOk 6
      ⟨1079, 1143, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_111 :
    b6r3b_07_odBoxOk 6
      ⟨1143, 1207, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_112 :
    b6r3b_07_odBoxOk 6
      ⟨1207, 1271, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_113 :
    b6r3b_07_odBoxOk 6
      ⟨1271, 1335, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_114 :
    b6r3b_07_odBoxOk 6
      ⟨1335, 1399, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_115 :
    b6r3b_07_odBoxOk 6
      ⟨1399, 1463, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_116 :
    b6r3b_07_odBoxOk 6
      ⟨1463, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3b_07_pPos b6r3b_07_pNeg b6r3b_07_pPosCol b6r3b_07_pNegCol
      10361 10368 27975 27980 20000 6
      48 1
      365 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3b_07_pPos b6r3b_07_pNeg b6r3b_07_pPosCol b6r3b_07_pNegCol
      10361 10368 27975 27980 20000 6
      48 1
      7 1 (b6r3b_07_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_59 <|
  hr
private theorem b6r3b_07_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3b_07_pPos b6r3b_07_pNeg b6r3b_07_pPosCol b6r3b_07_pNegCol
      10361 10368 27975 27980 20000 6
      48 1
      365 32 b6r3b_07_od6_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od6_116 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r3b_07_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3b_07_pPos b6r3b_07_pNeg b6r3b_07_pPosCol b6r3b_07_pNegCol
      10361 10368 27975 27980 20000 6
      48 1
      7 1 b6r3b_07_od6_boxes = true :=
  b6r3b_07_od6_ok_s0 <|
  b6r3b_07_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
