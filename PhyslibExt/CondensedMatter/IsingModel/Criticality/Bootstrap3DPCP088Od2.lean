/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP088Core

/-!
# Parent Odd Continuum Chunk 2 for `[1027/2000,103/200]x[4311/3200,4329/3200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp088_od2_s0_0 :
    pcp088_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 4, true⟩ = true := by
  decide +kernel
theorem pcp088_od2_s0_1 :
    pcp088_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp088_od2_s0_2 :
    pcp088_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp088_od2_s0_3 :
    pcp088_odBoxOk 2
      ⟨52, 53, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp088_od2_s0_4 :
    pcp088_odBoxOk 2
      ⟨53, 54, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp088_od2_s0_5 :
    pcp088_odBoxOk 2
      ⟨108, 109, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp088_od2_s0_6 :
    pcp088_odBoxOk 2
      ⟨109, 110, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp088_od2_s0_7 :
    pcp088_odBoxOk 2
      ⟨110, 111, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp088_od2_s0_8 :
    pcp088_odBoxOk 2
      ⟨111, 112, 32, 45, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp088_od2_s0_9 :
    pcp088_odBoxOk 2
      ⟨448, 449, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s0_10 :
    pcp088_odBoxOk 2
      ⟨449, 450, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s0_11 :
    pcp088_odBoxOk 2
      ⟨450, 451, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s0_12 :
    pcp088_odBoxOk 2
      ⟨902, 903, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s0_13 :
    pcp088_odBoxOk 2
      ⟨903, 904, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s0_14 :
    pcp088_odBoxOk 2
      ⟨3616, 3617, 1024, 51, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s0_15 :
    pcp088_odBoxOk 2
      ⟨3617, 3618, 1024, 51, 18, 2, false⟩ = true := by
  decide +kernel
def pcp088_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 11, 4, true⟩, ⟨50, 51, 16, 45, 10, 1, true⟩, ⟨51, 52, 16, 45, 11, 1, true⟩,
   ⟨52, 53, 16, 45, 12, 1, true⟩, ⟨53, 54, 16, 45, 13, 1, true⟩, ⟨108, 109, 32, 45, 12, 1, true⟩,
   ⟨109, 110, 32, 45, 12, 1, true⟩, ⟨110, 111, 32, 45, 13, 1, true⟩,
   ⟨111, 112, 32, 45, 15, 1, true⟩, ⟨448, 449, 128, 45, 13, 1, false⟩,
   ⟨449, 450, 128, 45, 14, 1, false⟩, ⟨450, 451, 128, 45, 15, 1, false⟩,
   ⟨902, 903, 256, 51, 15, 1, false⟩, ⟨903, 904, 256, 51, 16, 1, false⟩,
   ⟨3616, 3617, 1024, 51, 17, 1, false⟩, ⟨3617, 3618, 1024, 51, 18, 2, false⟩]
theorem pcp088_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp088_pPos pcp088_pNeg pcp088_pPosCol pcp088_pNegCol
      8216 8240 21555 21645 16000 2 48 1 3618 1024 24 8 pcp088_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp088_od2_s0 :
    OnRect 8216 8240 21555 21645 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp088_alpha 48 1 2
        24 8 3618 1024) :=
  pcp088_oddSeg 2 24 8 (by decide) 3618 1024 (by decide)
    pcp088_od2_s0_boxes rfl pcp088_od2_s0_ok

theorem pcp088_od2_s1_0 :
    pcp088_odBoxOk 2
      ⟨2417, 2418, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_1 :
    pcp088_odBoxOk 2
      ⟨1209, 1210, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_2 :
    pcp088_odBoxOk 2
      ⟨605, 606, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_3 :
    pcp088_odBoxOk 2
      ⟨303, 304, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_4 :
    pcp088_odBoxOk 2
      ⟨304, 305, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_5 :
    pcp088_odBoxOk 2
      ⟨305, 306, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_6 :
    pcp088_odBoxOk 2
      ⟨306, 307, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_7 :
    pcp088_odBoxOk 2
      ⟨307, 309, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_8 :
    pcp088_odBoxOk 2
      ⟨309, 311, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_9 :
    pcp088_odBoxOk 2
      ⟨311, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_10 :
    pcp088_odBoxOk 2
      ⟨313, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_11 :
    pcp088_odBoxOk 2
      ⟨315, 317, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_12 :
    pcp088_odBoxOk 2
      ⟨317, 319, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_13 :
    pcp088_odBoxOk 2
      ⟨319, 321, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_14 :
    pcp088_odBoxOk 2
      ⟨321, 323, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_15 :
    pcp088_odBoxOk 2
      ⟨323, 325, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_16 :
    pcp088_odBoxOk 2
      ⟨325, 327, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_17 :
    pcp088_odBoxOk 2
      ⟨327, 329, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_18 :
    pcp088_odBoxOk 2
      ⟨329, 333, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_19 :
    pcp088_odBoxOk 2
      ⟨333, 337, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_20 :
    pcp088_odBoxOk 2
      ⟨337, 341, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_21 :
    pcp088_odBoxOk 2
      ⟨341, 345, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_22 :
    pcp088_odBoxOk 2
      ⟨345, 349, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_23 :
    pcp088_odBoxOk 2
      ⟨349, 353, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_24 :
    pcp088_odBoxOk 2
      ⟨353, 357, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_25 :
    pcp088_odBoxOk 2
      ⟨357, 361, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_26 :
    pcp088_odBoxOk 2
      ⟨361, 365, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_27 :
    pcp088_odBoxOk 2
      ⟨365, 369, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_28 :
    pcp088_odBoxOk 2
      ⟨369, 373, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_29 :
    pcp088_odBoxOk 2
      ⟨373, 377, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_30 :
    pcp088_odBoxOk 2
      ⟨377, 381, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_31 :
    pcp088_odBoxOk 2
      ⟨381, 385, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_32 :
    pcp088_odBoxOk 2
      ⟨385, 389, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_33 :
    pcp088_odBoxOk 2
      ⟨389, 393, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_34 :
    pcp088_odBoxOk 2
      ⟨393, 397, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_35 :
    pcp088_odBoxOk 2
      ⟨397, 401, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_36 :
    pcp088_odBoxOk 2
      ⟨401, 405, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_37 :
    pcp088_odBoxOk 2
      ⟨405, 409, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_38 :
    pcp088_odBoxOk 2
      ⟨409, 413, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_39 :
    pcp088_odBoxOk 2
      ⟨413, 417, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_40 :
    pcp088_odBoxOk 2
      ⟨417, 421, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_41 :
    pcp088_odBoxOk 2
      ⟨421, 425, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_42 :
    pcp088_odBoxOk 2
      ⟨425, 429, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_43 :
    pcp088_odBoxOk 2
      ⟨429, 433, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_44 :
    pcp088_odBoxOk 2
      ⟨433, 441, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_45 :
    pcp088_odBoxOk 2
      ⟨441, 449, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_46 :
    pcp088_odBoxOk 2
      ⟨449, 457, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_47 :
    pcp088_odBoxOk 2
      ⟨457, 465, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_48 :
    pcp088_odBoxOk 2
      ⟨465, 473, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_49 :
    pcp088_odBoxOk 2
      ⟨473, 481, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_50 :
    pcp088_odBoxOk 2
      ⟨481, 489, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_51 :
    pcp088_odBoxOk 2
      ⟨489, 497, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_52 :
    pcp088_odBoxOk 2
      ⟨497, 505, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_53 :
    pcp088_odBoxOk 2
      ⟨505, 513, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_54 :
    pcp088_odBoxOk 2
      ⟨513, 521, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_55 :
    pcp088_odBoxOk 2
      ⟨521, 529, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_56 :
    pcp088_odBoxOk 2
      ⟨529, 537, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_57 :
    pcp088_odBoxOk 2
      ⟨537, 545, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_58 :
    pcp088_odBoxOk 2
      ⟨545, 553, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_59 :
    pcp088_odBoxOk 2
      ⟨553, 561, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_60 :
    pcp088_odBoxOk 2
      ⟨561, 569, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_61 :
    pcp088_odBoxOk 2
      ⟨569, 577, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_62 :
    pcp088_odBoxOk 2
      ⟨577, 585, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_63 :
    pcp088_odBoxOk 2
      ⟨585, 593, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_64 :
    pcp088_odBoxOk 2
      ⟨593, 601, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_65 :
    pcp088_odBoxOk 2
      ⟨601, 609, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_66 :
    pcp088_odBoxOk 2
      ⟨609, 617, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_67 :
    pcp088_odBoxOk 2
      ⟨617, 625, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_68 :
    pcp088_odBoxOk 2
      ⟨625, 633, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_69 :
    pcp088_odBoxOk 2
      ⟨633, 641, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_70 :
    pcp088_odBoxOk 2
      ⟨641, 649, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_71 :
    pcp088_odBoxOk 2
      ⟨649, 665, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_72 :
    pcp088_odBoxOk 2
      ⟨665, 681, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_73 :
    pcp088_odBoxOk 2
      ⟨681, 697, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_74 :
    pcp088_odBoxOk 2
      ⟨697, 713, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_75 :
    pcp088_odBoxOk 2
      ⟨713, 729, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_76 :
    pcp088_odBoxOk 2
      ⟨729, 745, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_77 :
    pcp088_odBoxOk 2
      ⟨745, 761, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_78 :
    pcp088_odBoxOk 2
      ⟨761, 777, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_79 :
    pcp088_odBoxOk 2
      ⟨777, 793, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_80 :
    pcp088_odBoxOk 2
      ⟨793, 809, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_81 :
    pcp088_odBoxOk 2
      ⟨809, 825, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_82 :
    pcp088_odBoxOk 2
      ⟨825, 841, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_83 :
    pcp088_odBoxOk 2
      ⟨841, 857, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_84 :
    pcp088_odBoxOk 2
      ⟨857, 873, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_85 :
    pcp088_odBoxOk 2
      ⟨873, 905, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_86 :
    pcp088_odBoxOk 2
      ⟨905, 937, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_87 :
    pcp088_odBoxOk 2
      ⟨937, 969, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_88 :
    pcp088_odBoxOk 2
      ⟨969, 1001, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_89 :
    pcp088_odBoxOk 2
      ⟨1001, 1033, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_90 :
    pcp088_odBoxOk 2
      ⟨1033, 1065, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_91 :
    pcp088_odBoxOk 2
      ⟨1065, 1097, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_92 :
    pcp088_odBoxOk 2
      ⟨1097, 1129, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_93 :
    pcp088_odBoxOk 2
      ⟨1129, 1161, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_94 :
    pcp088_odBoxOk 2
      ⟨1161, 1193, 64, 30, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_95 :
    pcp088_odBoxOk 2
      ⟨1193, 1225, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_96 :
    pcp088_odBoxOk 2
      ⟨1225, 1257, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_97 :
    pcp088_odBoxOk 2
      ⟨1257, 1321, 64, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_98 :
    pcp088_odBoxOk 2
      ⟨1321, 1385, 64, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_99 :
    pcp088_odBoxOk 2
      ⟨1385, 1449, 64, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_100 :
    pcp088_odBoxOk 2
      ⟨1449, 1513, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_101 :
    pcp088_odBoxOk 2
      ⟨1513, 1577, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_102 :
    pcp088_odBoxOk 2
      ⟨1577, 1641, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_103 :
    pcp088_odBoxOk 2
      ⟨1641, 1705, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_104 :
    pcp088_odBoxOk 2
      ⟨1705, 1769, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_105 :
    pcp088_odBoxOk 2
      ⟨1769, 1833, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_106 :
    pcp088_odBoxOk 2
      ⟨1833, 1897, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_107 :
    pcp088_odBoxOk 2
      ⟨1897, 1961, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_108 :
    pcp088_odBoxOk 2
      ⟨1961, 2025, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_109 :
    pcp088_odBoxOk 2
      ⟨2025, 2153, 64, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_110 :
    pcp088_odBoxOk 2
      ⟨2153, 2281, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_111 :
    pcp088_odBoxOk 2
      ⟨2281, 2409, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_112 :
    pcp088_odBoxOk 2
      ⟨2409, 2537, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_113 :
    pcp088_odBoxOk 2
      ⟨2537, 2665, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_114 :
    pcp088_odBoxOk 2
      ⟨2665, 2793, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_115 :
    pcp088_odBoxOk 2
      ⟨2793, 2921, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od2_s1_116 :
    pcp088_odBoxOk 2
      ⟨2921, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp088_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨2417, 2418, 512, 50, 15, 1, false⟩, ⟨1209, 1210, 256, 50, 14, 1, false⟩,
   ⟨605, 606, 128, 44, 14, 1, false⟩, ⟨303, 304, 64, 44, 15, 1, false⟩,
   ⟨304, 305, 64, 44, 13, 1, false⟩, ⟨305, 306, 64, 44, 13, 1, false⟩,
   ⟨306, 307, 64, 44, 13, 1, false⟩, ⟨307, 309, 64, 44, 15, 1, false⟩,
   ⟨309, 311, 64, 44, 13, 1, false⟩, ⟨311, 313, 64, 44, 12, 1, false⟩,
   ⟨313, 315, 64, 44, 12, 1, false⟩, ⟨315, 317, 64, 44, 11, 1, false⟩,
   ⟨317, 319, 64, 44, 11, 1, false⟩, ⟨319, 321, 64, 44, 11, 1, false⟩,
   ⟨321, 323, 64, 43, 11, 1, false⟩, ⟨323, 325, 64, 43, 11, 1, false⟩,
   ⟨325, 327, 64, 43, 11, 1, false⟩, ⟨327, 329, 64, 43, 10, 1, false⟩,
   ⟨329, 333, 64, 43, 13, 1, false⟩, ⟨333, 337, 64, 43, 12, 1, false⟩,
   ⟨337, 341, 64, 43, 11, 1, false⟩, ⟨341, 345, 64, 43, 11, 1, false⟩,
   ⟨345, 349, 64, 43, 11, 1, false⟩, ⟨349, 353, 64, 43, 10, 1, false⟩,
   ⟨353, 357, 64, 43, 10, 1, false⟩, ⟨357, 361, 64, 43, 10, 1, false⟩,
   ⟨361, 365, 64, 43, 9, 1, false⟩, ⟨365, 369, 64, 43, 9, 1, false⟩,
   ⟨369, 373, 64, 43, 9, 1, false⟩, ⟨373, 377, 64, 43, 9, 1, false⟩,
   ⟨377, 381, 64, 43, 9, 1, false⟩, ⟨381, 385, 64, 43, 9, 1, false⟩,
   ⟨385, 389, 64, 42, 9, 1, false⟩, ⟨389, 393, 64, 42, 9, 1, false⟩,
   ⟨393, 397, 64, 42, 9, 1, false⟩, ⟨397, 401, 64, 42, 9, 1, false⟩,
   ⟨401, 405, 64, 42, 9, 1, false⟩, ⟨405, 409, 64, 42, 9, 1, false⟩,
   ⟨409, 413, 64, 42, 8, 1, false⟩, ⟨413, 417, 64, 42, 8, 1, false⟩,
   ⟨417, 421, 64, 42, 8, 1, false⟩, ⟨421, 425, 64, 42, 8, 1, false⟩,
   ⟨425, 429, 64, 42, 8, 1, false⟩, ⟨429, 433, 64, 42, 8, 1, false⟩,
   ⟨433, 441, 64, 42, 11, 1, false⟩, ⟨441, 449, 64, 42, 10, 1, false⟩,
   ⟨449, 457, 64, 41, 10, 1, false⟩, ⟨457, 465, 64, 41, 9, 1, false⟩,
   ⟨465, 473, 64, 41, 9, 1, false⟩, ⟨473, 481, 64, 41, 9, 1, false⟩,
   ⟨481, 489, 64, 41, 9, 1, false⟩, ⟨489, 497, 64, 41, 9, 1, false⟩,
   ⟨497, 505, 64, 41, 9, 1, false⟩, ⟨505, 513, 64, 41, 8, 1, false⟩,
   ⟨513, 521, 64, 40, 8, 1, false⟩, ⟨521, 529, 64, 40, 8, 1, false⟩,
   ⟨529, 537, 64, 40, 8, 1, false⟩, ⟨537, 545, 64, 40, 7, 1, false⟩,
   ⟨545, 553, 64, 40, 7, 1, false⟩, ⟨553, 561, 64, 40, 7, 1, false⟩]
def pcp088_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨561, 569, 64, 40, 7, 1, false⟩, ⟨569, 577, 64, 40, 7, 1, false⟩,
   ⟨577, 585, 64, 39, 7, 1, false⟩, ⟨585, 593, 64, 39, 7, 1, false⟩,
   ⟨593, 601, 64, 39, 7, 1, false⟩, ⟨601, 609, 64, 39, 7, 1, false⟩,
   ⟨609, 617, 64, 39, 7, 1, false⟩, ⟨617, 625, 64, 39, 7, 1, false⟩,
   ⟨625, 633, 64, 39, 6, 1, false⟩, ⟨633, 641, 64, 39, 6, 1, false⟩,
   ⟨641, 649, 64, 38, 6, 1, false⟩, ⟨649, 665, 64, 38, 9, 1, false⟩,
   ⟨665, 681, 64, 38, 7, 1, false⟩, ⟨681, 697, 64, 38, 7, 1, false⟩,
   ⟨697, 713, 64, 38, 7, 1, false⟩, ⟨713, 729, 64, 37, 7, 1, false⟩,
   ⟨729, 745, 64, 37, 6, 1, false⟩, ⟨745, 761, 64, 37, 6, 1, false⟩,
   ⟨761, 777, 64, 37, 5, 1, false⟩, ⟨777, 793, 64, 36, 5, 1, false⟩,
   ⟨793, 809, 64, 36, 5, 1, false⟩, ⟨809, 825, 64, 36, 5, 1, false⟩,
   ⟨825, 841, 64, 36, 5, 1, false⟩, ⟨841, 857, 64, 35, 5, 1, false⟩,
   ⟨857, 873, 64, 35, 5, 1, false⟩, ⟨873, 905, 64, 35, 8, 1, false⟩,
   ⟨905, 937, 64, 34, 7, 1, false⟩, ⟨937, 969, 64, 34, 6, 1, false⟩,
   ⟨969, 1001, 64, 33, 5, 1, false⟩, ⟨1001, 1033, 64, 33, 5, 1, false⟩,
   ⟨1033, 1065, 64, 32, 5, 1, false⟩, ⟨1065, 1097, 64, 32, 5, 1, false⟩,
   ⟨1097, 1129, 64, 31, 5, 1, false⟩, ⟨1129, 1161, 64, 31, 5, 1, false⟩,
   ⟨1161, 1193, 64, 30, 4, 1, false⟩, ⟨1193, 1225, 64, 30, 6, 0, false⟩,
   ⟨1225, 1257, 64, 29, 5, 0, false⟩, ⟨1257, 1321, 64, 29, 7, 1, false⟩,
   ⟨1321, 1385, 64, 28, 5, 1, false⟩, ⟨1385, 1449, 64, 27, 5, 1, false⟩,
   ⟨1449, 1513, 64, 26, 5, 0, false⟩, ⟨1513, 1577, 64, 25, 5, 0, false⟩,
   ⟨1577, 1641, 64, 24, 5, 0, false⟩, ⟨1641, 1705, 64, 23, 5, 0, false⟩,
   ⟨1705, 1769, 64, 22, 4, 0, false⟩, ⟨1769, 1833, 64, 21, 4, 0, false⟩,
   ⟨1833, 1897, 64, 20, 4, 0, false⟩, ⟨1897, 1961, 64, 19, 4, 0, false⟩,
   ⟨1961, 2025, 64, 18, 4, 0, false⟩, ⟨2025, 2153, 64, 17, 6, 1, false⟩,
   ⟨2153, 2281, 64, 15, 5, 0, false⟩, ⟨2281, 2409, 64, 13, 5, 0, false⟩,
   ⟨2409, 2537, 64, 11, 5, 0, false⟩, ⟨2537, 2665, 64, 9, 5, 0, false⟩,
   ⟨2665, 2793, 64, 7, 4, 0, false⟩, ⟨2793, 2921, 64, 5, 4, 0, false⟩,
   ⟨2921, 3072, 64, 3, 3, 0, false⟩]
def pcp088_od2_s1_boxes : List OddFastBox :=
  pcp088_od2_s1_boxes_c0 ++ pcp088_od2_s1_boxes_c1
private theorem pcp088_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp088_pPos pcp088_pNeg pcp088_pPosCol pcp088_pNegCol
      8216 8240 21555 21645 16000 2 48 1 3072 64
      561 64 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp088_pPos pcp088_pNeg pcp088_pPosCol pcp088_pNegCol
      8216 8240 21555 21645 16000 2 48 1 3072 64
      2417 512 (pcp088_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_59 <|
  hr
private theorem pcp088_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp088_pPos pcp088_pNeg pcp088_pPosCol pcp088_pNegCol
      8216 8240 21555 21645 16000 2 48 1 3072 64
      561 64 pcp088_od2_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od2_s1_116 <|
  checkOddSegFast_nil (by decide)
theorem pcp088_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp088_pPos pcp088_pNeg pcp088_pPosCol pcp088_pNegCol
      8216 8240 21555 21645 16000 2 48 1 3072 64
      2417 512 pcp088_od2_s1_boxes = true :=
  pcp088_od2_s1_ok_s0 <|
  pcp088_od2_s1_ok_last

theorem pcp088_od2_s1 :
    OnRect 8216 8240 21555 21645 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp088_alpha 48 1 2
        2417 512 3072 64) :=
  pcp088_oddSeg 2 2417 512 (by decide) 3072 64 (by decide)
    pcp088_od2_s1_boxes rfl pcp088_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
