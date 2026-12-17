/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAA02Core

/-!
# Mixed Odd Chunk 5 for `[0.515,0.516]x[1.363125,1.364688]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9aaa_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aaa_02_od5_0 :
    m9aaa_02_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_1 :
    m9aaa_02_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_2 :
    m9aaa_02_odBoxOk 5
      ⟨98, 99, 16, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_3 :
    m9aaa_02_odBoxOk 5
      ⟨198, 199, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_4 :
    m9aaa_02_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_5 :
    m9aaa_02_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_6 :
    m9aaa_02_odBoxOk 5
      ⟨201, 202, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_7 :
    m9aaa_02_odBoxOk 5
      ⟨202, 203, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_8 :
    m9aaa_02_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_9 :
    m9aaa_02_odBoxOk 5
      ⟨407, 408, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_10 :
    m9aaa_02_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_11 :
    m9aaa_02_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_12 :
    m9aaa_02_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_13 :
    m9aaa_02_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_14 :
    m9aaa_02_odBoxOk 5
      ⟨206, 207, 32, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_15 :
    m9aaa_02_odBoxOk 5
      ⟨207, 208, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_16 :
    m9aaa_02_odBoxOk 5
      ⟨416, 417, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_17 :
    m9aaa_02_odBoxOk 5
      ⟨417, 418, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_18 :
    m9aaa_02_odBoxOk 5
      ⟨209, 210, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_19 :
    m9aaa_02_odBoxOk 5
      ⟨210, 211, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_20 :
    m9aaa_02_odBoxOk 5
      ⟨211, 212, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_21 :
    m9aaa_02_odBoxOk 5
      ⟨212, 213, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_22 :
    m9aaa_02_odBoxOk 5
      ⟨213, 214, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_23 :
    m9aaa_02_odBoxOk 5
      ⟨214, 215, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_24 :
    m9aaa_02_odBoxOk 5
      ⟨215, 216, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_25 :
    m9aaa_02_odBoxOk 5
      ⟨216, 217, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_26 :
    m9aaa_02_odBoxOk 5
      ⟨217, 218, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_27 :
    m9aaa_02_odBoxOk 5
      ⟨218, 219, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_28 :
    m9aaa_02_odBoxOk 5
      ⟨219, 220, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_29 :
    m9aaa_02_odBoxOk 5
      ⟨220, 221, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_30 :
    m9aaa_02_odBoxOk 5
      ⟨221, 222, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_31 :
    m9aaa_02_odBoxOk 5
      ⟨222, 223, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_32 :
    m9aaa_02_odBoxOk 5
      ⟨223, 224, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_33 :
    m9aaa_02_odBoxOk 5
      ⟨448, 449, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_34 :
    m9aaa_02_odBoxOk 5
      ⟨449, 450, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_35 :
    m9aaa_02_odBoxOk 5
      ⟨450, 451, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_36 :
    m9aaa_02_odBoxOk 5
      ⟨451, 452, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_37 :
    m9aaa_02_odBoxOk 5
      ⟨452, 453, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_38 :
    m9aaa_02_odBoxOk 5
      ⟨453, 454, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_39 :
    m9aaa_02_odBoxOk 5
      ⟨454, 455, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_40 :
    m9aaa_02_odBoxOk 5
      ⟨455, 456, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_41 :
    m9aaa_02_odBoxOk 5
      ⟨456, 457, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_42 :
    m9aaa_02_odBoxOk 5
      ⟨457, 458, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_43 :
    m9aaa_02_odBoxOk 5
      ⟨458, 459, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_44 :
    m9aaa_02_odBoxOk 5
      ⟨459, 460, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_45 :
    m9aaa_02_odBoxOk 5
      ⟨460, 461, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_46 :
    m9aaa_02_odBoxOk 5
      ⟨461, 463, 64, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_47 :
    m9aaa_02_odBoxOk 5
      ⟨463, 465, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_48 :
    m9aaa_02_odBoxOk 5
      ⟨465, 467, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_49 :
    m9aaa_02_odBoxOk 5
      ⟨467, 469, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_50 :
    m9aaa_02_odBoxOk 5
      ⟨469, 471, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_51 :
    m9aaa_02_odBoxOk 5
      ⟨471, 473, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_52 :
    m9aaa_02_odBoxOk 5
      ⟨473, 475, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_53 :
    m9aaa_02_odBoxOk 5
      ⟨475, 477, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_54 :
    m9aaa_02_odBoxOk 5
      ⟨477, 481, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_55 :
    m9aaa_02_odBoxOk 5
      ⟨481, 485, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_56 :
    m9aaa_02_odBoxOk 5
      ⟨485, 489, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_57 :
    m9aaa_02_odBoxOk 5
      ⟨489, 493, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_58 :
    m9aaa_02_odBoxOk 5
      ⟨493, 497, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_59 :
    m9aaa_02_odBoxOk 5
      ⟨497, 501, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_60 :
    m9aaa_02_odBoxOk 5
      ⟨501, 505, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_61 :
    m9aaa_02_odBoxOk 5
      ⟨505, 509, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_62 :
    m9aaa_02_odBoxOk 5
      ⟨509, 517, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_63 :
    m9aaa_02_odBoxOk 5
      ⟨517, 525, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_64 :
    m9aaa_02_odBoxOk 5
      ⟨525, 533, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_65 :
    m9aaa_02_odBoxOk 5
      ⟨533, 541, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_66 :
    m9aaa_02_odBoxOk 5
      ⟨541, 549, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_67 :
    m9aaa_02_odBoxOk 5
      ⟨549, 557, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_68 :
    m9aaa_02_odBoxOk 5
      ⟨557, 565, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_69 :
    m9aaa_02_odBoxOk 5
      ⟨565, 573, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_70 :
    m9aaa_02_odBoxOk 5
      ⟨573, 581, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_71 :
    m9aaa_02_odBoxOk 5
      ⟨581, 589, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_72 :
    m9aaa_02_odBoxOk 5
      ⟨589, 605, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_73 :
    m9aaa_02_odBoxOk 5
      ⟨605, 621, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_74 :
    m9aaa_02_odBoxOk 5
      ⟨621, 637, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_75 :
    m9aaa_02_odBoxOk 5
      ⟨637, 653, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_76 :
    m9aaa_02_odBoxOk 5
      ⟨653, 669, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_77 :
    m9aaa_02_odBoxOk 5
      ⟨669, 685, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_78 :
    m9aaa_02_odBoxOk 5
      ⟨685, 701, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_79 :
    m9aaa_02_odBoxOk 5
      ⟨701, 717, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_80 :
    m9aaa_02_odBoxOk 5
      ⟨717, 733, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_81 :
    m9aaa_02_odBoxOk 5
      ⟨733, 749, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_82 :
    m9aaa_02_odBoxOk 5
      ⟨749, 765, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_83 :
    m9aaa_02_odBoxOk 5
      ⟨765, 781, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_84 :
    m9aaa_02_odBoxOk 5
      ⟨781, 797, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_85 :
    m9aaa_02_odBoxOk 5
      ⟨797, 813, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_86 :
    m9aaa_02_odBoxOk 5
      ⟨813, 845, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_87 :
    m9aaa_02_odBoxOk 5
      ⟨845, 877, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_88 :
    m9aaa_02_odBoxOk 5
      ⟨877, 909, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_89 :
    m9aaa_02_odBoxOk 5
      ⟨909, 941, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_90 :
    m9aaa_02_odBoxOk 5
      ⟨941, 973, 64, 34, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_91 :
    m9aaa_02_odBoxOk 5
      ⟨973, 1005, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_92 :
    m9aaa_02_odBoxOk 5
      ⟨1005, 1037, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_93 :
    m9aaa_02_odBoxOk 5
      ⟨1037, 1069, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_94 :
    m9aaa_02_odBoxOk 5
      ⟨1069, 1101, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_95 :
    m9aaa_02_odBoxOk 5
      ⟨1101, 1133, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_96 :
    m9aaa_02_odBoxOk 5
      ⟨1133, 1165, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_97 :
    m9aaa_02_odBoxOk 5
      ⟨1165, 1229, 64, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_98 :
    m9aaa_02_odBoxOk 5
      ⟨1229, 1293, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_99 :
    m9aaa_02_odBoxOk 5
      ⟨1293, 1357, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_100 :
    m9aaa_02_odBoxOk 5
      ⟨1357, 1421, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_101 :
    m9aaa_02_odBoxOk 5
      ⟨1421, 1485, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_102 :
    m9aaa_02_odBoxOk 5
      ⟨1485, 1549, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_103 :
    m9aaa_02_odBoxOk 5
      ⟨1549, 1613, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_104 :
    m9aaa_02_odBoxOk 5
      ⟨1613, 1677, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_105 :
    m9aaa_02_odBoxOk 5
      ⟨1677, 1805, 64, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_106 :
    m9aaa_02_odBoxOk 5
      ⟨1805, 1933, 64, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_107 :
    m9aaa_02_odBoxOk 5
      ⟨1933, 2061, 64, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_108 :
    m9aaa_02_odBoxOk 5
      ⟨2061, 2189, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_109 :
    m9aaa_02_odBoxOk 5
      ⟨2189, 2317, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_110 :
    m9aaa_02_odBoxOk 5
      ⟨2317, 2445, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_111 :
    m9aaa_02_odBoxOk 5
      ⟨2445, 2573, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_112 :
    m9aaa_02_odBoxOk 5
      ⟨2573, 2829, 64, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_113 :
    m9aaa_02_odBoxOk 5
      ⟨2829, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_02_pPos m9aaa_02_pNeg m9aaa_02_pPosCol m9aaa_02_pNegCol
      8240 8256 21810 21835 16000 5
      48 1
      501 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_02_pPos m9aaa_02_pNeg m9aaa_02_pPosCol m9aaa_02_pNegCol
      8240 8256 21810 21835 16000 5
      48 1
      6 1 (m9aaa_02_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_59 <|
  hr
private theorem m9aaa_02_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_02_pPos m9aaa_02_pNeg m9aaa_02_pPosCol m9aaa_02_pNegCol
      8240 8256 21810 21835 16000 5
      48 1
      501 64 m9aaa_02_od5_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od5_113 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aaa_02_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_02_pPos m9aaa_02_pNeg m9aaa_02_pPosCol m9aaa_02_pNegCol
      8240 8256 21810 21835 16000 5
      48 1
      6 1 m9aaa_02_od5_boxes = true :=
  m9aaa_02_od5_ok_s0 <|
  m9aaa_02_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
