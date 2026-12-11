/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Core

/-!
# Mixed Odd Chunk 6 for `[0.515,0.5155]x[1.364688,1.36625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `sms3_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms3_00_od6_0 :
    sms3_00_odBoxOk 6
      ⟨56, 57, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_1 :
    sms3_00_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_2 :
    sms3_00_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_3 :
    sms3_00_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_4 :
    sms3_00_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_5 :
    sms3_00_odBoxOk 6
      ⟨118, 119, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_6 :
    sms3_00_odBoxOk 6
      ⟨238, 239, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_7 :
    sms3_00_odBoxOk 6
      ⟨239, 240, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_8 :
    sms3_00_odBoxOk 6
      ⟨240, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_9 :
    sms3_00_odBoxOk 6
      ⟨241, 242, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_10 :
    sms3_00_odBoxOk 6
      ⟨242, 243, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_11 :
    sms3_00_odBoxOk 6
      ⟨486, 487, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_12 :
    sms3_00_odBoxOk 6
      ⟨487, 488, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_13 :
    sms3_00_odBoxOk 6
      ⟨488, 489, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_14 :
    sms3_00_odBoxOk 6
      ⟨489, 490, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_15 :
    sms3_00_odBoxOk 6
      ⟨490, 491, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_16 :
    sms3_00_odBoxOk 6
      ⟨491, 492, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_17 :
    sms3_00_odBoxOk 6
      ⟨492, 493, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_18 :
    sms3_00_odBoxOk 6
      ⟨493, 494, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_19 :
    sms3_00_odBoxOk 6
      ⟨494, 495, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_20 :
    sms3_00_odBoxOk 6
      ⟨495, 496, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_21 :
    sms3_00_odBoxOk 6
      ⟨496, 497, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_22 :
    sms3_00_odBoxOk 6
      ⟨497, 498, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_23 :
    sms3_00_odBoxOk 6
      ⟨249, 250, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_24 :
    sms3_00_odBoxOk 6
      ⟨250, 251, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_25 :
    sms3_00_odBoxOk 6
      ⟨251, 252, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_26 :
    sms3_00_odBoxOk 6
      ⟨252, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_27 :
    sms3_00_odBoxOk 6
      ⟨253, 254, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_28 :
    sms3_00_odBoxOk 6
      ⟨254, 255, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_29 :
    sms3_00_odBoxOk 6
      ⟨255, 257, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_30 :
    sms3_00_odBoxOk 6
      ⟨257, 259, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_31 :
    sms3_00_odBoxOk 6
      ⟨259, 261, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_32 :
    sms3_00_odBoxOk 6
      ⟨261, 263, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_33 :
    sms3_00_odBoxOk 6
      ⟨263, 265, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_34 :
    sms3_00_odBoxOk 6
      ⟨265, 267, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_35 :
    sms3_00_odBoxOk 6
      ⟨267, 269, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_36 :
    sms3_00_odBoxOk 6
      ⟨269, 271, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_37 :
    sms3_00_odBoxOk 6
      ⟨271, 273, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_38 :
    sms3_00_odBoxOk 6
      ⟨273, 275, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_39 :
    sms3_00_odBoxOk 6
      ⟨275, 277, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_40 :
    sms3_00_odBoxOk 6
      ⟨277, 281, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_41 :
    sms3_00_odBoxOk 6
      ⟨281, 285, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_42 :
    sms3_00_odBoxOk 6
      ⟨285, 289, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_43 :
    sms3_00_odBoxOk 6
      ⟨289, 293, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_44 :
    sms3_00_odBoxOk 6
      ⟨293, 297, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_45 :
    sms3_00_odBoxOk 6
      ⟨297, 301, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_46 :
    sms3_00_odBoxOk 6
      ⟨301, 305, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_47 :
    sms3_00_odBoxOk 6
      ⟨305, 309, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_48 :
    sms3_00_odBoxOk 6
      ⟨309, 313, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_49 :
    sms3_00_odBoxOk 6
      ⟨313, 317, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_50 :
    sms3_00_odBoxOk 6
      ⟨317, 321, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_51 :
    sms3_00_odBoxOk 6
      ⟨321, 325, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_52 :
    sms3_00_odBoxOk 6
      ⟨325, 329, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_53 :
    sms3_00_odBoxOk 6
      ⟨329, 333, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_54 :
    sms3_00_odBoxOk 6
      ⟨333, 337, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_55 :
    sms3_00_odBoxOk 6
      ⟨337, 341, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_56 :
    sms3_00_odBoxOk 6
      ⟨341, 345, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_57 :
    sms3_00_odBoxOk 6
      ⟨345, 347, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_58 :
    sms3_00_odBoxOk 6
      ⟨347, 349, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_59 :
    sms3_00_odBoxOk 6
      ⟨349, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_60 :
    sms3_00_odBoxOk 6
      ⟨351, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_61 :
    sms3_00_odBoxOk 6
      ⟨353, 355, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_62 :
    sms3_00_odBoxOk 6
      ⟨355, 357, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_63 :
    sms3_00_odBoxOk 6
      ⟨357, 359, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_64 :
    sms3_00_odBoxOk 6
      ⟨359, 361, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_65 :
    sms3_00_odBoxOk 6
      ⟨361, 363, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_66 :
    sms3_00_odBoxOk 6
      ⟨363, 365, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_67 :
    sms3_00_odBoxOk 6
      ⟨365, 367, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_68 :
    sms3_00_odBoxOk 6
      ⟨367, 369, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_69 :
    sms3_00_odBoxOk 6
      ⟨369, 371, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_70 :
    sms3_00_odBoxOk 6
      ⟨371, 373, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_71 :
    sms3_00_odBoxOk 6
      ⟨373, 375, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_72 :
    sms3_00_odBoxOk 6
      ⟨375, 377, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_73 :
    sms3_00_odBoxOk 6
      ⟨377, 379, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_74 :
    sms3_00_odBoxOk 6
      ⟨379, 381, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_75 :
    sms3_00_odBoxOk 6
      ⟨381, 383, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_76 :
    sms3_00_odBoxOk 6
      ⟨383, 385, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_77 :
    sms3_00_odBoxOk 6
      ⟨385, 387, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_78 :
    sms3_00_odBoxOk 6
      ⟨387, 389, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_79 :
    sms3_00_odBoxOk 6
      ⟨389, 391, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_80 :
    sms3_00_odBoxOk 6
      ⟨391, 393, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_81 :
    sms3_00_odBoxOk 6
      ⟨393, 395, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_82 :
    sms3_00_odBoxOk 6
      ⟨395, 397, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_83 :
    sms3_00_odBoxOk 6
      ⟨397, 399, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_84 :
    sms3_00_odBoxOk 6
      ⟨399, 401, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_85 :
    sms3_00_odBoxOk 6
      ⟨401, 405, 32, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_86 :
    sms3_00_odBoxOk 6
      ⟨405, 409, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_87 :
    sms3_00_odBoxOk 6
      ⟨409, 413, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_88 :
    sms3_00_odBoxOk 6
      ⟨413, 417, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_89 :
    sms3_00_odBoxOk 6
      ⟨417, 421, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_90 :
    sms3_00_odBoxOk 6
      ⟨421, 425, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_91 :
    sms3_00_odBoxOk 6
      ⟨425, 429, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_92 :
    sms3_00_odBoxOk 6
      ⟨429, 433, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_93 :
    sms3_00_odBoxOk 6
      ⟨433, 437, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_94 :
    sms3_00_odBoxOk 6
      ⟨437, 441, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_95 :
    sms3_00_odBoxOk 6
      ⟨441, 445, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_96 :
    sms3_00_odBoxOk 6
      ⟨445, 453, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_97 :
    sms3_00_odBoxOk 6
      ⟨453, 461, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_98 :
    sms3_00_odBoxOk 6
      ⟨461, 469, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_99 :
    sms3_00_odBoxOk 6
      ⟨469, 477, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_100 :
    sms3_00_odBoxOk 6
      ⟨477, 485, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_101 :
    sms3_00_odBoxOk 6
      ⟨485, 493, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_102 :
    sms3_00_odBoxOk 6
      ⟨493, 501, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_103 :
    sms3_00_odBoxOk 6
      ⟨501, 509, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_104 :
    sms3_00_odBoxOk 6
      ⟨509, 517, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_105 :
    sms3_00_odBoxOk 6
      ⟨517, 525, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_106 :
    sms3_00_odBoxOk 6
      ⟨525, 533, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_107 :
    sms3_00_odBoxOk 6
      ⟨533, 541, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_108 :
    sms3_00_odBoxOk 6
      ⟨541, 557, 32, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_109 :
    sms3_00_odBoxOk 6
      ⟨557, 573, 32, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_110 :
    sms3_00_odBoxOk 6
      ⟨573, 589, 32, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_111 :
    sms3_00_odBoxOk 6
      ⟨589, 605, 32, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_112 :
    sms3_00_odBoxOk 6
      ⟨605, 621, 32, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_113 :
    sms3_00_odBoxOk 6
      ⟨621, 637, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_114 :
    sms3_00_odBoxOk 6
      ⟨637, 653, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_115 :
    sms3_00_odBoxOk 6
      ⟨653, 669, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_116 :
    sms3_00_odBoxOk 6
      ⟨669, 685, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_117 :
    sms3_00_odBoxOk 6
      ⟨685, 701, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_118 :
    sms3_00_odBoxOk 6
      ⟨701, 717, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_119 :
    sms3_00_odBoxOk 6
      ⟨717, 733, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_120 :
    sms3_00_odBoxOk 6
      ⟨733, 749, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_121 :
    sms3_00_odBoxOk 6
      ⟨749, 781, 32, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_122 :
    sms3_00_odBoxOk 6
      ⟨781, 813, 32, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_123 :
    sms3_00_odBoxOk 6
      ⟨813, 845, 32, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_124 :
    sms3_00_odBoxOk 6
      ⟨845, 877, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_125 :
    sms3_00_odBoxOk 6
      ⟨877, 909, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_126 :
    sms3_00_odBoxOk 6
      ⟨909, 941, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_127 :
    sms3_00_odBoxOk 6
      ⟨941, 973, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_128 :
    sms3_00_odBoxOk 6
      ⟨973, 1005, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_129 :
    sms3_00_odBoxOk 6
      ⟨1005, 1037, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_130 :
    sms3_00_odBoxOk 6
      ⟨1037, 1069, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_131 :
    sms3_00_odBoxOk 6
      ⟨1069, 1101, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_132 :
    sms3_00_odBoxOk 6
      ⟨1101, 1133, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_133 :
    sms3_00_odBoxOk 6
      ⟨1133, 1165, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_134 :
    sms3_00_odBoxOk 6
      ⟨1165, 1197, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_135 :
    sms3_00_odBoxOk 6
      ⟨1197, 1261, 32, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_136 :
    sms3_00_odBoxOk 6
      ⟨1261, 1325, 32, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_137 :
    sms3_00_odBoxOk 6
      ⟨1325, 1389, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_138 :
    sms3_00_odBoxOk 6
      ⟨1389, 1453, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_139 :
    sms3_00_odBoxOk 6
      ⟨1453, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 6
      48 1
      351 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 6
      48 1
      7 1 (sms3_00_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_59 <|
  hr
private theorem sms3_00_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 6
      48 1
      733 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 6
      48 1
      351 32 (sms3_00_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_119 <|
  hr
private theorem sms3_00_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 6
      48 1
      733 32 sms3_00_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od6_139 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem sms3_00_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 6
      48 1
      7 1 sms3_00_od6_boxes = true :=
  sms3_00_od6_ok_s0 <|
  sms3_00_od6_ok_s1 <|
  sms3_00_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
