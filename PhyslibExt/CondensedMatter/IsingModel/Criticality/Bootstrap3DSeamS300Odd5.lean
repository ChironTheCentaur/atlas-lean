/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Core

/-!
# Mixed Odd Chunk 5 for `[0.515,0.5155]x[1.364688,1.36625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `sms3_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms3_00_od5_0 :
    sms3_00_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_1 :
    sms3_00_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_2 :
    sms3_00_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_3 :
    sms3_00_odBoxOk 5
      ⟨197, 198, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_4 :
    sms3_00_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_5 :
    sms3_00_odBoxOk 5
      ⟨199, 200, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_6 :
    sms3_00_odBoxOk 5
      ⟨200, 201, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_7 :
    sms3_00_odBoxOk 5
      ⟨402, 403, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_8 :
    sms3_00_odBoxOk 5
      ⟨403, 404, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_9 :
    sms3_00_odBoxOk 5
      ⟨404, 405, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_10 :
    sms3_00_odBoxOk 5
      ⟨405, 406, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_11 :
    sms3_00_odBoxOk 5
      ⟨406, 407, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_12 :
    sms3_00_odBoxOk 5
      ⟨407, 408, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_13 :
    sms3_00_odBoxOk 5
      ⟨408, 409, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_14 :
    sms3_00_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_15 :
    sms3_00_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_16 :
    sms3_00_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_17 :
    sms3_00_odBoxOk 5
      ⟨412, 413, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_18 :
    sms3_00_odBoxOk 5
      ⟨413, 414, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_19 :
    sms3_00_odBoxOk 5
      ⟨207, 208, 32, 42, 15, 4, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_20 :
    sms3_00_odBoxOk 5
      ⟨416, 417, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_21 :
    sms3_00_odBoxOk 5
      ⟨417, 418, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_22 :
    sms3_00_odBoxOk 5
      ⟨418, 419, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_23 :
    sms3_00_odBoxOk 5
      ⟨419, 420, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_24 :
    sms3_00_odBoxOk 5
      ⟨210, 211, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_25 :
    sms3_00_odBoxOk 5
      ⟨211, 212, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_26 :
    sms3_00_odBoxOk 5
      ⟨212, 213, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_27 :
    sms3_00_odBoxOk 5
      ⟨213, 214, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_28 :
    sms3_00_odBoxOk 5
      ⟨214, 215, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_29 :
    sms3_00_odBoxOk 5
      ⟨215, 216, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_30 :
    sms3_00_odBoxOk 5
      ⟨216, 217, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_31 :
    sms3_00_odBoxOk 5
      ⟨217, 218, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_32 :
    sms3_00_odBoxOk 5
      ⟨218, 219, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_33 :
    sms3_00_odBoxOk 5
      ⟨438, 439, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_34 :
    sms3_00_odBoxOk 5
      ⟨439, 440, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_35 :
    sms3_00_odBoxOk 5
      ⟨440, 441, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_36 :
    sms3_00_odBoxOk 5
      ⟨441, 442, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_37 :
    sms3_00_odBoxOk 5
      ⟨442, 443, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_38 :
    sms3_00_odBoxOk 5
      ⟨443, 444, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_39 :
    sms3_00_odBoxOk 5
      ⟨444, 445, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_40 :
    sms3_00_odBoxOk 5
      ⟨445, 446, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_41 :
    sms3_00_odBoxOk 5
      ⟨446, 447, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_42 :
    sms3_00_odBoxOk 5
      ⟨447, 448, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_43 :
    sms3_00_odBoxOk 5
      ⟨448, 449, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_44 :
    sms3_00_odBoxOk 5
      ⟨449, 450, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_45 :
    sms3_00_odBoxOk 5
      ⟨450, 451, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_46 :
    sms3_00_odBoxOk 5
      ⟨451, 452, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_47 :
    sms3_00_odBoxOk 5
      ⟨452, 453, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_48 :
    sms3_00_odBoxOk 5
      ⟨453, 455, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_49 :
    sms3_00_odBoxOk 5
      ⟨455, 457, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_50 :
    sms3_00_odBoxOk 5
      ⟨457, 459, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_51 :
    sms3_00_odBoxOk 5
      ⟨459, 461, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_52 :
    sms3_00_odBoxOk 5
      ⟨461, 463, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_53 :
    sms3_00_odBoxOk 5
      ⟨463, 465, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_54 :
    sms3_00_odBoxOk 5
      ⟨465, 467, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_55 :
    sms3_00_odBoxOk 5
      ⟨467, 469, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_56 :
    sms3_00_odBoxOk 5
      ⟨469, 473, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_57 :
    sms3_00_odBoxOk 5
      ⟨473, 477, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_58 :
    sms3_00_odBoxOk 5
      ⟨477, 481, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_59 :
    sms3_00_odBoxOk 5
      ⟨481, 485, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_60 :
    sms3_00_odBoxOk 5
      ⟨485, 489, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_61 :
    sms3_00_odBoxOk 5
      ⟨489, 493, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_62 :
    sms3_00_odBoxOk 5
      ⟨493, 497, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_63 :
    sms3_00_odBoxOk 5
      ⟨497, 501, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_64 :
    sms3_00_odBoxOk 5
      ⟨501, 509, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_65 :
    sms3_00_odBoxOk 5
      ⟨509, 517, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_66 :
    sms3_00_odBoxOk 5
      ⟨517, 525, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_67 :
    sms3_00_odBoxOk 5
      ⟨525, 533, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_68 :
    sms3_00_odBoxOk 5
      ⟨533, 541, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_69 :
    sms3_00_odBoxOk 5
      ⟨541, 549, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_70 :
    sms3_00_odBoxOk 5
      ⟨549, 557, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_71 :
    sms3_00_odBoxOk 5
      ⟨557, 565, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_72 :
    sms3_00_odBoxOk 5
      ⟨565, 581, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_73 :
    sms3_00_odBoxOk 5
      ⟨581, 597, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_74 :
    sms3_00_odBoxOk 5
      ⟨597, 613, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_75 :
    sms3_00_odBoxOk 5
      ⟨613, 629, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_76 :
    sms3_00_odBoxOk 5
      ⟨629, 645, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_77 :
    sms3_00_odBoxOk 5
      ⟨645, 661, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_78 :
    sms3_00_odBoxOk 5
      ⟨661, 677, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_79 :
    sms3_00_odBoxOk 5
      ⟨677, 693, 64, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_80 :
    sms3_00_odBoxOk 5
      ⟨693, 709, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_81 :
    sms3_00_odBoxOk 5
      ⟨709, 725, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_82 :
    sms3_00_odBoxOk 5
      ⟨725, 741, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_83 :
    sms3_00_odBoxOk 5
      ⟨741, 773, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_84 :
    sms3_00_odBoxOk 5
      ⟨773, 805, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_85 :
    sms3_00_odBoxOk 5
      ⟨805, 837, 64, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_86 :
    sms3_00_odBoxOk 5
      ⟨837, 869, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_87 :
    sms3_00_odBoxOk 5
      ⟨869, 901, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_88 :
    sms3_00_odBoxOk 5
      ⟨901, 933, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_89 :
    sms3_00_odBoxOk 5
      ⟨933, 965, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_90 :
    sms3_00_odBoxOk 5
      ⟨965, 997, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_91 :
    sms3_00_odBoxOk 5
      ⟨997, 1029, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_92 :
    sms3_00_odBoxOk 5
      ⟨1029, 1061, 64, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_93 :
    sms3_00_odBoxOk 5
      ⟨1061, 1093, 64, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_94 :
    sms3_00_odBoxOk 5
      ⟨1093, 1125, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_95 :
    sms3_00_odBoxOk 5
      ⟨1125, 1157, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_96 :
    sms3_00_odBoxOk 5
      ⟨1157, 1189, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_97 :
    sms3_00_odBoxOk 5
      ⟨1189, 1253, 64, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_98 :
    sms3_00_odBoxOk 5
      ⟨1253, 1317, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_99 :
    sms3_00_odBoxOk 5
      ⟨1317, 1381, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_100 :
    sms3_00_odBoxOk 5
      ⟨1381, 1445, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_101 :
    sms3_00_odBoxOk 5
      ⟨1445, 1509, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_102 :
    sms3_00_odBoxOk 5
      ⟨1509, 1573, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_103 :
    sms3_00_odBoxOk 5
      ⟨1573, 1637, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_104 :
    sms3_00_odBoxOk 5
      ⟨1637, 1701, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_105 :
    sms3_00_odBoxOk 5
      ⟨1701, 1765, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_106 :
    sms3_00_odBoxOk 5
      ⟨1765, 1829, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_107 :
    sms3_00_odBoxOk 5
      ⟨1829, 1893, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_108 :
    sms3_00_odBoxOk 5
      ⟨1893, 1957, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_109 :
    sms3_00_odBoxOk 5
      ⟨1957, 2021, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_110 :
    sms3_00_odBoxOk 5
      ⟨2021, 2149, 64, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_111 :
    sms3_00_odBoxOk 5
      ⟨2149, 2277, 64, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_112 :
    sms3_00_odBoxOk 5
      ⟨2277, 2405, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_113 :
    sms3_00_odBoxOk 5
      ⟨2405, 2533, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_114 :
    sms3_00_odBoxOk 5
      ⟨2533, 2661, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_115 :
    sms3_00_odBoxOk 5
      ⟨2661, 2789, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_116 :
    sms3_00_odBoxOk 5
      ⟨2789, 2917, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_117 :
    sms3_00_odBoxOk 5
      ⟨2917, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 5
      48 1
      485 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 5
      48 1
      6 1 (sms3_00_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_59 <|
  hr
private theorem sms3_00_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 5
      48 1
      485 64 sms3_00_od5_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od5_117 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem sms3_00_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 5
      48 1
      6 1 sms3_00_od5_boxes = true :=
  sms3_00_od5_ok_s0 <|
  sms3_00_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
