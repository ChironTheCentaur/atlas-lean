/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP058Core

/-!
# Parent Odd Continuum Chunk 6 for `[103/200,517/1000]x[131/100,33/25]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp058_od6_s0_0 :
    pcp058_odBoxOk 6
      ⟨112, 113, 16, 41, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od6_s0_1 :
    pcp058_odBoxOk 6
      ⟨113, 114, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od6_s0_2 :
    pcp058_odBoxOk 6
      ⟨114, 115, 16, 41, 12, 2, true⟩ = true := by
  decide +kernel
theorem pcp058_od6_s0_3 :
    pcp058_odBoxOk 6
      ⟨230, 231, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od6_s0_4 :
    pcp058_odBoxOk 6
      ⟨231, 232, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od6_s0_5 :
    pcp058_odBoxOk 6
      ⟨232, 233, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od6_s0_6 :
    pcp058_odBoxOk 6
      ⟨233, 234, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od6_s0_7 :
    pcp058_odBoxOk 6
      ⟨234, 235, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od6_s0_8 :
    pcp058_odBoxOk 6
      ⟨235, 236, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od6_s0_9 :
    pcp058_odBoxOk 6
      ⟨236, 237, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od6_s0_10 :
    pcp058_odBoxOk 6
      ⟨237, 238, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od6_s0_11 :
    pcp058_odBoxOk 6
      ⟨476, 477, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od6_s0_12 :
    pcp058_odBoxOk 6
      ⟨477, 478, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od6_s0_13 :
    pcp058_odBoxOk 6
      ⟨478, 479, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od6_s0_14 :
    pcp058_odBoxOk 6
      ⟨479, 480, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od6_s0_15 :
    pcp058_odBoxOk 6
      ⟨480, 481, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s0_16 :
    pcp058_odBoxOk 6
      ⟨962, 963, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s0_17 :
    pcp058_odBoxOk 6
      ⟨963, 964, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s0_18 :
    pcp058_odBoxOk 6
      ⟨964, 965, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s0_19 :
    pcp058_odBoxOk 6
      ⟨965, 966, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s0_20 :
    pcp058_odBoxOk 6
      ⟨1932, 1933, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s0_21 :
    pcp058_odBoxOk 6
      ⟨1933, 1934, 256, 47, 20, 2, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s0_22 :
    pcp058_odBoxOk 6
      ⟨7736, 7737, 1024, 47, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s0_23 :
    pcp058_odBoxOk 6
      ⟨7737, 7738, 1024, 47, 21, 2, false⟩ = true := by
  decide +kernel
def pcp058_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 14, 1, true⟩, ⟨113, 114, 16, 41, 12, 1, true⟩,
   ⟨114, 115, 16, 41, 12, 2, true⟩, ⟨230, 231, 32, 41, 10, 1, true⟩,
   ⟨231, 232, 32, 41, 10, 1, true⟩, ⟨232, 233, 32, 41, 10, 1, true⟩,
   ⟨233, 234, 32, 41, 10, 1, true⟩, ⟨234, 235, 32, 41, 10, 1, true⟩,
   ⟨235, 236, 32, 41, 11, 1, true⟩, ⟨236, 237, 32, 41, 11, 1, true⟩,
   ⟨237, 238, 32, 41, 12, 1, true⟩, ⟨476, 477, 64, 41, 11, 1, true⟩,
   ⟨477, 478, 64, 41, 11, 1, true⟩, ⟨478, 479, 64, 41, 11, 1, true⟩,
   ⟨479, 480, 64, 41, 12, 1, true⟩, ⟨480, 481, 64, 41, 13, 1, false⟩,
   ⟨962, 963, 128, 41, 12, 1, false⟩, ⟨963, 964, 128, 41, 13, 1, false⟩,
   ⟨964, 965, 128, 41, 13, 1, false⟩, ⟨965, 966, 128, 41, 15, 1, false⟩,
   ⟨1932, 1933, 256, 47, 14, 1, false⟩, ⟨1933, 1934, 256, 47, 20, 2, false⟩,
   ⟨7736, 7737, 1024, 47, 15, 2, false⟩, ⟨7737, 7738, 1024, 47, 21, 2, false⟩]
theorem pcp058_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp058_pPos pcp058_pNeg pcp058_pPosCol pcp058_pNegCol
      515 517 1310 1320 1000 6 48 1 7738 1024 112 16 pcp058_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp058_od6_s0 :
    OnRect 515 517 1310 1320 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp058_alpha 48 1 6
        112 16 7738 1024) :=
  pcp058_oddSeg 6 112 16 (by decide) 7738 1024 (by decide)
    pcp058_od6_s0_boxes rfl pcp058_od6_s0_ok

theorem pcp058_od6_s1_0 :
    pcp058_odBoxOk 6
      ⟨3925, 3926, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_1 :
    pcp058_odBoxOk 6
      ⟨1963, 1964, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_2 :
    pcp058_odBoxOk 6
      ⟨982, 983, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_3 :
    pcp058_odBoxOk 6
      ⟨983, 984, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_4 :
    pcp058_odBoxOk 6
      ⟨492, 493, 64, 41, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_5 :
    pcp058_odBoxOk 6
      ⟨493, 494, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_6 :
    pcp058_odBoxOk 6
      ⟨494, 495, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_7 :
    pcp058_odBoxOk 6
      ⟨495, 496, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_8 :
    pcp058_odBoxOk 6
      ⟨496, 497, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_9 :
    pcp058_odBoxOk 6
      ⟨497, 498, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_10 :
    pcp058_odBoxOk 6
      ⟨249, 250, 32, 41, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_11 :
    pcp058_odBoxOk 6
      ⟨250, 251, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_12 :
    pcp058_odBoxOk 6
      ⟨251, 252, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_13 :
    pcp058_odBoxOk 6
      ⟨252, 253, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_14 :
    pcp058_odBoxOk 6
      ⟨253, 254, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_15 :
    pcp058_odBoxOk 6
      ⟨254, 255, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_16 :
    pcp058_odBoxOk 6
      ⟨255, 256, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_17 :
    pcp058_odBoxOk 6
      ⟨256, 257, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_18 :
    pcp058_odBoxOk 6
      ⟨257, 258, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_19 :
    pcp058_odBoxOk 6
      ⟨258, 259, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_20 :
    pcp058_odBoxOk 6
      ⟨259, 261, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_21 :
    pcp058_odBoxOk 6
      ⟨261, 263, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_22 :
    pcp058_odBoxOk 6
      ⟨263, 265, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_23 :
    pcp058_odBoxOk 6
      ⟨265, 267, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_24 :
    pcp058_odBoxOk 6
      ⟨267, 269, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_25 :
    pcp058_odBoxOk 6
      ⟨269, 271, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_26 :
    pcp058_odBoxOk 6
      ⟨271, 273, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_27 :
    pcp058_odBoxOk 6
      ⟨273, 275, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_28 :
    pcp058_odBoxOk 6
      ⟨275, 277, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_29 :
    pcp058_odBoxOk 6
      ⟨277, 279, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_30 :
    pcp058_odBoxOk 6
      ⟨279, 281, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_31 :
    pcp058_odBoxOk 6
      ⟨281, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_32 :
    pcp058_odBoxOk 6
      ⟨283, 285, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_33 :
    pcp058_odBoxOk 6
      ⟨285, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_34 :
    pcp058_odBoxOk 6
      ⟨287, 289, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_35 :
    pcp058_odBoxOk 6
      ⟨289, 291, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_36 :
    pcp058_odBoxOk 6
      ⟨291, 293, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_37 :
    pcp058_odBoxOk 6
      ⟨293, 295, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_38 :
    pcp058_odBoxOk 6
      ⟨295, 297, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_39 :
    pcp058_odBoxOk 6
      ⟨297, 299, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_40 :
    pcp058_odBoxOk 6
      ⟨299, 303, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_41 :
    pcp058_odBoxOk 6
      ⟨303, 307, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_42 :
    pcp058_odBoxOk 6
      ⟨307, 311, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_43 :
    pcp058_odBoxOk 6
      ⟨311, 315, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_44 :
    pcp058_odBoxOk 6
      ⟨315, 319, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_45 :
    pcp058_odBoxOk 6
      ⟨319, 323, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_46 :
    pcp058_odBoxOk 6
      ⟨323, 327, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_47 :
    pcp058_odBoxOk 6
      ⟨327, 331, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_48 :
    pcp058_odBoxOk 6
      ⟨331, 335, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_49 :
    pcp058_odBoxOk 6
      ⟨335, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_50 :
    pcp058_odBoxOk 6
      ⟨339, 343, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_51 :
    pcp058_odBoxOk 6
      ⟨343, 347, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_52 :
    pcp058_odBoxOk 6
      ⟨347, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_53 :
    pcp058_odBoxOk 6
      ⟨351, 355, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_54 :
    pcp058_odBoxOk 6
      ⟨355, 359, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_55 :
    pcp058_odBoxOk 6
      ⟨359, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_56 :
    pcp058_odBoxOk 6
      ⟨363, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_57 :
    pcp058_odBoxOk 6
      ⟨367, 371, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_58 :
    pcp058_odBoxOk 6
      ⟨371, 375, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_59 :
    pcp058_odBoxOk 6
      ⟨375, 379, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_60 :
    pcp058_odBoxOk 6
      ⟨379, 383, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_61 :
    pcp058_odBoxOk 6
      ⟨383, 387, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_62 :
    pcp058_odBoxOk 6
      ⟨387, 391, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_63 :
    pcp058_odBoxOk 6
      ⟨391, 395, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_64 :
    pcp058_odBoxOk 6
      ⟨395, 399, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_65 :
    pcp058_odBoxOk 6
      ⟨399, 403, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_66 :
    pcp058_odBoxOk 6
      ⟨403, 407, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_67 :
    pcp058_odBoxOk 6
      ⟨407, 411, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_68 :
    pcp058_odBoxOk 6
      ⟨411, 415, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_69 :
    pcp058_odBoxOk 6
      ⟨415, 419, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_70 :
    pcp058_odBoxOk 6
      ⟨419, 423, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_71 :
    pcp058_odBoxOk 6
      ⟨423, 427, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_72 :
    pcp058_odBoxOk 6
      ⟨427, 431, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_73 :
    pcp058_odBoxOk 6
      ⟨431, 435, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_74 :
    pcp058_odBoxOk 6
      ⟨435, 439, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_75 :
    pcp058_odBoxOk 6
      ⟨439, 447, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_76 :
    pcp058_odBoxOk 6
      ⟨447, 455, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_77 :
    pcp058_odBoxOk 6
      ⟨455, 463, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_78 :
    pcp058_odBoxOk 6
      ⟨463, 471, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_79 :
    pcp058_odBoxOk 6
      ⟨471, 479, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_80 :
    pcp058_odBoxOk 6
      ⟨479, 487, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_81 :
    pcp058_odBoxOk 6
      ⟨487, 495, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_82 :
    pcp058_odBoxOk 6
      ⟨495, 503, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_83 :
    pcp058_odBoxOk 6
      ⟨503, 511, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_84 :
    pcp058_odBoxOk 6
      ⟨511, 519, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_85 :
    pcp058_odBoxOk 6
      ⟨519, 527, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_86 :
    pcp058_odBoxOk 6
      ⟨527, 535, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_87 :
    pcp058_odBoxOk 6
      ⟨535, 543, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_88 :
    pcp058_odBoxOk 6
      ⟨543, 551, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_89 :
    pcp058_odBoxOk 6
      ⟨551, 559, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_90 :
    pcp058_odBoxOk 6
      ⟨559, 567, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_91 :
    pcp058_odBoxOk 6
      ⟨567, 575, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_92 :
    pcp058_odBoxOk 6
      ⟨575, 591, 32, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_93 :
    pcp058_odBoxOk 6
      ⟨591, 607, 32, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_94 :
    pcp058_odBoxOk 6
      ⟨607, 623, 32, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_95 :
    pcp058_odBoxOk 6
      ⟨623, 639, 32, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_96 :
    pcp058_odBoxOk 6
      ⟨639, 655, 32, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_97 :
    pcp058_odBoxOk 6
      ⟨655, 671, 32, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_98 :
    pcp058_odBoxOk 6
      ⟨671, 687, 32, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_99 :
    pcp058_odBoxOk 6
      ⟨687, 703, 32, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_100 :
    pcp058_odBoxOk 6
      ⟨703, 719, 32, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_101 :
    pcp058_odBoxOk 6
      ⟨719, 735, 32, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_102 :
    pcp058_odBoxOk 6
      ⟨735, 751, 32, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_103 :
    pcp058_odBoxOk 6
      ⟨751, 767, 32, 25, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_104 :
    pcp058_odBoxOk 6
      ⟨767, 783, 32, 25, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_105 :
    pcp058_odBoxOk 6
      ⟨783, 799, 32, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_106 :
    pcp058_odBoxOk 6
      ⟨799, 815, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_107 :
    pcp058_odBoxOk 6
      ⟨815, 847, 32, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_108 :
    pcp058_odBoxOk 6
      ⟨847, 879, 32, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_109 :
    pcp058_odBoxOk 6
      ⟨879, 911, 32, 21, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_110 :
    pcp058_odBoxOk 6
      ⟨911, 943, 32, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_111 :
    pcp058_odBoxOk 6
      ⟨943, 975, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_112 :
    pcp058_odBoxOk 6
      ⟨975, 1007, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_113 :
    pcp058_odBoxOk 6
      ⟨1007, 1039, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_114 :
    pcp058_odBoxOk 6
      ⟨1039, 1071, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_115 :
    pcp058_odBoxOk 6
      ⟨1071, 1103, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_116 :
    pcp058_odBoxOk 6
      ⟨1103, 1135, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_117 :
    pcp058_odBoxOk 6
      ⟨1135, 1167, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_118 :
    pcp058_odBoxOk 6
      ⟨1167, 1199, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_119 :
    pcp058_odBoxOk 6
      ⟨1199, 1231, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_120 :
    pcp058_odBoxOk 6
      ⟨1231, 1263, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_121 :
    pcp058_odBoxOk 6
      ⟨1263, 1327, 32, 9, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_122 :
    pcp058_odBoxOk 6
      ⟨1327, 1391, 32, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_123 :
    pcp058_odBoxOk 6
      ⟨1391, 1455, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_124 :
    pcp058_odBoxOk 6
      ⟨2910, 2991, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od6_s1_125 :
    pcp058_odBoxOk 6
      ⟨2991, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp058_od6_s1_boxes_c0 : List OddFastBox :=
  [⟨3925, 3926, 512, 47, 13, 1, false⟩, ⟨1963, 1964, 256, 47, 13, 1, false⟩,
   ⟨982, 983, 128, 41, 13, 1, false⟩, ⟨983, 984, 128, 41, 13, 1, false⟩,
   ⟨492, 493, 64, 41, 14, 2, false⟩, ⟨493, 494, 64, 41, 12, 1, false⟩,
   ⟨494, 495, 64, 41, 12, 1, false⟩, ⟨495, 496, 64, 41, 11, 1, false⟩,
   ⟨496, 497, 64, 41, 11, 1, false⟩, ⟨497, 498, 64, 41, 11, 1, false⟩,
   ⟨249, 250, 32, 41, 15, 1, false⟩, ⟨250, 251, 32, 41, 11, 1, false⟩,
   ⟨251, 252, 32, 41, 11, 1, false⟩, ⟨252, 253, 32, 41, 10, 1, false⟩,
   ⟨253, 254, 32, 41, 9, 1, false⟩, ⟨254, 255, 32, 41, 9, 1, false⟩,
   ⟨255, 256, 32, 41, 9, 1, false⟩, ⟨256, 257, 32, 40, 9, 1, false⟩,
   ⟨257, 258, 32, 40, 9, 1, false⟩, ⟨258, 259, 32, 40, 9, 1, false⟩,
   ⟨259, 261, 32, 40, 12, 1, false⟩, ⟨261, 263, 32, 40, 10, 1, false⟩,
   ⟨263, 265, 32, 40, 9, 1, false⟩, ⟨265, 267, 32, 40, 9, 1, false⟩,
   ⟨267, 269, 32, 40, 9, 1, false⟩, ⟨269, 271, 32, 40, 9, 1, false⟩,
   ⟨271, 273, 32, 40, 8, 1, false⟩, ⟨273, 275, 32, 40, 8, 1, false⟩,
   ⟨275, 277, 32, 40, 7, 1, false⟩, ⟨277, 279, 32, 40, 7, 1, false⟩,
   ⟨279, 281, 32, 40, 7, 1, false⟩, ⟨281, 283, 32, 40, 7, 1, false⟩,
   ⟨283, 285, 32, 40, 7, 1, false⟩, ⟨285, 287, 32, 40, 7, 1, false⟩,
   ⟨287, 289, 32, 40, 7, 1, false⟩, ⟨289, 291, 32, 39, 7, 1, false⟩,
   ⟨291, 293, 32, 39, 7, 1, false⟩, ⟨293, 295, 32, 39, 7, 1, false⟩,
   ⟨295, 297, 32, 39, 7, 1, false⟩, ⟨297, 299, 32, 39, 7, 1, false⟩,
   ⟨299, 303, 32, 39, 11, 1, false⟩, ⟨303, 307, 32, 39, 9, 1, false⟩,
   ⟨307, 311, 32, 39, 9, 1, false⟩, ⟨311, 315, 32, 39, 8, 1, false⟩,
   ⟨315, 319, 32, 39, 8, 1, false⟩, ⟨319, 323, 32, 39, 7, 1, false⟩,
   ⟨323, 327, 32, 38, 7, 1, false⟩, ⟨327, 331, 32, 38, 7, 1, false⟩,
   ⟨331, 335, 32, 38, 7, 1, false⟩, ⟨335, 339, 32, 38, 7, 1, false⟩,
   ⟨339, 343, 32, 38, 7, 1, false⟩, ⟨343, 347, 32, 38, 7, 1, false⟩,
   ⟨347, 351, 32, 38, 7, 1, false⟩, ⟨351, 355, 32, 38, 7, 1, false⟩,
   ⟨355, 359, 32, 37, 7, 1, false⟩, ⟨359, 363, 32, 37, 7, 1, false⟩,
   ⟨363, 367, 32, 37, 7, 1, false⟩, ⟨367, 371, 32, 37, 7, 1, false⟩,
   ⟨371, 375, 32, 37, 7, 1, false⟩, ⟨375, 379, 32, 37, 7, 1, false⟩]
def pcp058_od6_s1_boxes_c1 : List OddFastBox :=
  [⟨379, 383, 32, 37, 7, 1, false⟩, ⟨383, 387, 32, 37, 7, 1, false⟩,
   ⟨387, 391, 32, 36, 6, 1, false⟩, ⟨391, 395, 32, 36, 6, 1, false⟩,
   ⟨395, 399, 32, 36, 6, 1, false⟩, ⟨399, 403, 32, 36, 6, 1, false⟩,
   ⟨403, 407, 32, 36, 6, 1, false⟩, ⟨407, 411, 32, 36, 5, 1, false⟩,
   ⟨411, 415, 32, 36, 5, 1, false⟩, ⟨415, 419, 32, 36, 5, 1, false⟩,
   ⟨419, 423, 32, 35, 5, 1, false⟩, ⟨423, 427, 32, 35, 5, 1, false⟩,
   ⟨427, 431, 32, 35, 5, 1, false⟩, ⟨431, 435, 32, 35, 5, 1, false⟩,
   ⟨435, 439, 32, 35, 5, 1, false⟩, ⟨439, 447, 32, 35, 8, 1, false⟩,
   ⟨447, 455, 32, 35, 7, 1, false⟩, ⟨455, 463, 32, 34, 7, 1, false⟩,
   ⟨463, 471, 32, 34, 6, 1, false⟩, ⟨471, 479, 32, 34, 6, 1, false⟩,
   ⟨479, 487, 32, 34, 5, 1, false⟩, ⟨487, 495, 32, 33, 5, 1, false⟩,
   ⟨495, 503, 32, 33, 5, 1, false⟩, ⟨503, 511, 32, 33, 5, 1, false⟩,
   ⟨511, 519, 32, 33, 5, 1, false⟩, ⟨519, 527, 32, 32, 5, 1, false⟩,
   ⟨527, 535, 32, 32, 5, 1, false⟩, ⟨535, 543, 32, 32, 5, 1, false⟩,
   ⟨543, 551, 32, 32, 5, 1, false⟩, ⟨551, 559, 32, 31, 5, 1, false⟩,
   ⟨559, 567, 32, 31, 5, 1, false⟩, ⟨567, 575, 32, 31, 5, 1, false⟩,
   ⟨575, 591, 32, 31, 7, 1, false⟩, ⟨591, 607, 32, 30, 6, 1, false⟩,
   ⟨607, 623, 32, 30, 5, 1, false⟩, ⟨623, 639, 32, 29, 5, 1, false⟩,
   ⟨639, 655, 32, 29, 5, 1, false⟩, ⟨655, 671, 32, 28, 5, 1, false⟩,
   ⟨671, 687, 32, 28, 5, 1, false⟩, ⟨687, 703, 32, 27, 5, 1, false⟩,
   ⟨703, 719, 32, 27, 5, 1, false⟩, ⟨719, 735, 32, 26, 5, 1, false⟩,
   ⟨735, 751, 32, 26, 5, 1, false⟩, ⟨751, 767, 32, 25, 4, 1, false⟩,
   ⟨767, 783, 32, 25, 4, 1, false⟩, ⟨783, 799, 32, 24, 6, 0, false⟩,
   ⟨799, 815, 32, 24, 5, 0, false⟩, ⟨815, 847, 32, 23, 6, 1, false⟩,
   ⟨847, 879, 32, 22, 5, 1, false⟩, ⟨879, 911, 32, 21, 5, 1, false⟩,
   ⟨911, 943, 32, 20, 7, 0, false⟩, ⟨943, 975, 32, 19, 5, 0, false⟩,
   ⟨975, 1007, 32, 18, 5, 0, false⟩, ⟨1007, 1039, 32, 17, 5, 0, false⟩,
   ⟨1039, 1071, 32, 16, 5, 0, false⟩, ⟨1071, 1103, 32, 15, 5, 0, false⟩,
   ⟨1103, 1135, 32, 14, 5, 0, false⟩, ⟨1135, 1167, 32, 13, 4, 0, false⟩,
   ⟨1167, 1199, 32, 12, 4, 0, false⟩, ⟨1199, 1231, 32, 11, 4, 0, false⟩]
def pcp058_od6_s1_boxes_c2 : List OddFastBox :=
  [⟨1231, 1263, 32, 10, 4, 0, false⟩, ⟨1263, 1327, 32, 9, 7, 1, false⟩,
   ⟨1327, 1391, 32, 7, 6, 0, false⟩, ⟨1391, 1455, 32, 5, 5, 0, false⟩,
   ⟨2910, 2991, 64, 3, 3, 0, false⟩, ⟨2991, 3072, 64, 2, 2, 0, false⟩]
def pcp058_od6_s1_boxes : List OddFastBox :=
  pcp058_od6_s1_boxes_c0 ++ pcp058_od6_s1_boxes_c1 ++ pcp058_od6_s1_boxes_c2
private theorem pcp058_od6_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp058_pPos pcp058_pNeg pcp058_pPosCol pcp058_pNegCol
      515 517 1310 1320 1000 6 48 1 3072 64
      379 32 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp058_pPos pcp058_pNeg pcp058_pPosCol pcp058_pNegCol
      515 517 1310 1320 1000 6 48 1 3072 64
      3925 512 (pcp058_od6_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_59 <|
  hr
private theorem pcp058_od6_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp058_pPos pcp058_pNeg pcp058_pPosCol pcp058_pNegCol
      515 517 1310 1320 1000 6 48 1 3072 64
      1231 32 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp058_pPos pcp058_pNeg pcp058_pPosCol pcp058_pNegCol
      515 517 1310 1320 1000 6 48 1 3072 64
      379 32 (pcp058_od6_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_119 <|
  hr
private theorem pcp058_od6_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp058_pPos pcp058_pNeg pcp058_pPosCol pcp058_pNegCol
      515 517 1310 1320 1000 6 48 1 3072 64
      1231 32 pcp058_od6_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od6_s1_125 <|
  checkOddSegFast_nil (by decide)
theorem pcp058_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp058_pPos pcp058_pNeg pcp058_pPosCol pcp058_pNegCol
      515 517 1310 1320 1000 6 48 1 3072 64
      3925 512 pcp058_od6_s1_boxes = true :=
  pcp058_od6_s1_ok_s0 <|
  pcp058_od6_s1_ok_s1 <|
  pcp058_od6_s1_ok_last

theorem pcp058_od6_s1 :
    OnRect 515 517 1310 1320 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp058_alpha 48 1 6
        3925 512 3072 64) :=
  pcp058_oddSeg 6 3925 512 (by decide) 3072 64 (by decide)
    pcp058_od6_s1_boxes rfl pcp058_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
