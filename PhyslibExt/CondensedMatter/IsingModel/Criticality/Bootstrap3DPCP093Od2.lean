/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP093Core

/-!
# Parent Odd Continuum Chunk 2 for `[509/1000,1021/2000]x[31/25,5/4]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp093_od2_s0_0 :
    pcp093_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 4, true⟩ = true := by
  decide +kernel
theorem pcp093_od2_s0_1 :
    pcp093_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp093_od2_s0_2 :
    pcp093_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp093_od2_s0_3 :
    pcp093_odBoxOk 2
      ⟨52, 53, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp093_od2_s0_4 :
    pcp093_odBoxOk 2
      ⟨53, 54, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp093_od2_s0_5 :
    pcp093_odBoxOk 2
      ⟨54, 55, 16, 45, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp093_od2_s0_6 :
    pcp093_odBoxOk 2
      ⟨110, 111, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp093_od2_s0_7 :
    pcp093_odBoxOk 2
      ⟨111, 112, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp093_od2_s0_8 :
    pcp093_odBoxOk 2
      ⟨112, 113, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s0_9 :
    pcp093_odBoxOk 2
      ⟨113, 114, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s0_10 :
    pcp093_odBoxOk 2
      ⟨228, 229, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s0_11 :
    pcp093_odBoxOk 2
      ⟨229, 230, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s0_12 :
    pcp093_odBoxOk 2
      ⟨230, 231, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s0_13 :
    pcp093_odBoxOk 2
      ⟨231, 232, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s0_14 :
    pcp093_odBoxOk 2
      ⟨232, 233, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s0_15 :
    pcp093_odBoxOk 2
      ⟨233, 234, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s0_16 :
    pcp093_odBoxOk 2
      ⟨234, 235, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s0_17 :
    pcp093_odBoxOk 2
      ⟨235, 236, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s0_18 :
    pcp093_odBoxOk 2
      ⟨236, 237, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s0_19 :
    pcp093_odBoxOk 2
      ⟨237, 238, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s0_20 :
    pcp093_odBoxOk 2
      ⟨238, 239, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s0_21 :
    pcp093_odBoxOk 2
      ⟨239, 240, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s0_22 :
    pcp093_odBoxOk 2
      ⟨480, 481, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s0_23 :
    pcp093_odBoxOk 2
      ⟨481, 482, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s0_24 :
    pcp093_odBoxOk 2
      ⟨482, 483, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s0_25 :
    pcp093_odBoxOk 2
      ⟨966, 967, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s0_26 :
    pcp093_odBoxOk 2
      ⟨967, 968, 256, 51, 18, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s0_27 :
    pcp093_odBoxOk 2
      ⟨1936, 1937, 512, 51, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s0_28 :
    pcp093_odBoxOk 2
      ⟨1937, 1938, 512, 51, 18, 2, false⟩ = true := by
  decide +kernel
def pcp093_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 11, 4, true⟩, ⟨50, 51, 16, 45, 10, 1, true⟩, ⟨51, 52, 16, 45, 11, 1, true⟩,
   ⟨52, 53, 16, 45, 12, 1, true⟩, ⟨53, 54, 16, 45, 13, 1, true⟩, ⟨54, 55, 16, 45, 13, 4, true⟩,
   ⟨110, 111, 32, 45, 12, 1, true⟩, ⟨111, 112, 32, 45, 12, 1, true⟩,
   ⟨112, 113, 32, 45, 14, 1, false⟩, ⟨113, 114, 32, 45, 14, 1, false⟩,
   ⟨228, 229, 64, 45, 12, 1, false⟩, ⟨229, 230, 64, 45, 12, 1, false⟩,
   ⟨230, 231, 64, 45, 12, 1, false⟩, ⟨231, 232, 64, 45, 12, 1, false⟩,
   ⟨232, 233, 64, 45, 12, 1, false⟩, ⟨233, 234, 64, 45, 13, 1, false⟩,
   ⟨234, 235, 64, 45, 13, 1, false⟩, ⟨235, 236, 64, 45, 13, 1, false⟩,
   ⟨236, 237, 64, 45, 13, 1, false⟩, ⟨237, 238, 64, 45, 13, 1, false⟩,
   ⟨238, 239, 64, 45, 14, 1, false⟩, ⟨239, 240, 64, 45, 14, 1, false⟩,
   ⟨480, 481, 128, 45, 14, 1, false⟩, ⟨481, 482, 128, 45, 14, 1, false⟩,
   ⟨482, 483, 128, 45, 15, 1, false⟩, ⟨966, 967, 256, 51, 15, 1, false⟩,
   ⟨967, 968, 256, 51, 18, 1, false⟩, ⟨1936, 1937, 512, 51, 16, 2, false⟩,
   ⟨1937, 1938, 512, 51, 18, 2, false⟩]
theorem pcp093_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp093_pPos pcp093_pNeg pcp093_pPosCol pcp093_pNegCol
      1018 1021 2480 2500 2000 2 48 1 1938 512 24 8 pcp093_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s0_28 <|
  checkOddSegFast_nil (by decide)

theorem pcp093_od2_s0 :
    OnRect 1018 1021 2480 2500 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp093_alpha 48 1 2
        24 8 1938 512) :=
  pcp093_oddSeg 2 24 8 (by decide) 1938 512 (by decide)
    pcp093_od2_s0_boxes rfl pcp093_od2_s0_ok

theorem pcp093_od2_s1_0 :
    pcp093_odBoxOk 2
      ⟨1257, 1258, 256, 50, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_1 :
    pcp093_odBoxOk 2
      ⟨629, 630, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_2 :
    pcp093_odBoxOk 2
      ⟨315, 316, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_3 :
    pcp093_odBoxOk 2
      ⟨158, 159, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_4 :
    pcp093_odBoxOk 2
      ⟨159, 160, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_5 :
    pcp093_odBoxOk 2
      ⟨160, 161, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_6 :
    pcp093_odBoxOk 2
      ⟨161, 163, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_7 :
    pcp093_odBoxOk 2
      ⟨163, 165, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_8 :
    pcp093_odBoxOk 2
      ⟨165, 167, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_9 :
    pcp093_odBoxOk 2
      ⟨167, 169, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_10 :
    pcp093_odBoxOk 2
      ⟨169, 171, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_11 :
    pcp093_odBoxOk 2
      ⟨171, 173, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_12 :
    pcp093_odBoxOk 2
      ⟨173, 175, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_13 :
    pcp093_odBoxOk 2
      ⟨175, 177, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_14 :
    pcp093_odBoxOk 2
      ⟨177, 179, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_15 :
    pcp093_odBoxOk 2
      ⟨179, 183, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_16 :
    pcp093_odBoxOk 2
      ⟨183, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_17 :
    pcp093_odBoxOk 2
      ⟨187, 191, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_18 :
    pcp093_odBoxOk 2
      ⟨191, 195, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_19 :
    pcp093_odBoxOk 2
      ⟨195, 199, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_20 :
    pcp093_odBoxOk 2
      ⟨199, 203, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_21 :
    pcp093_odBoxOk 2
      ⟨203, 207, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_22 :
    pcp093_odBoxOk 2
      ⟨207, 211, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_23 :
    pcp093_odBoxOk 2
      ⟨211, 215, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_24 :
    pcp093_odBoxOk 2
      ⟨215, 219, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_25 :
    pcp093_odBoxOk 2
      ⟨219, 223, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_26 :
    pcp093_odBoxOk 2
      ⟨223, 227, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_27 :
    pcp093_odBoxOk 2
      ⟨227, 231, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_28 :
    pcp093_odBoxOk 2
      ⟨231, 235, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_29 :
    pcp093_odBoxOk 2
      ⟨235, 239, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_30 :
    pcp093_odBoxOk 2
      ⟨239, 243, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_31 :
    pcp093_odBoxOk 2
      ⟨243, 247, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_32 :
    pcp093_odBoxOk 2
      ⟨247, 251, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_33 :
    pcp093_odBoxOk 2
      ⟨251, 255, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_34 :
    pcp093_odBoxOk 2
      ⟨255, 259, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_35 :
    pcp093_odBoxOk 2
      ⟨259, 263, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_36 :
    pcp093_odBoxOk 2
      ⟨263, 267, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_37 :
    pcp093_odBoxOk 2
      ⟨267, 271, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_38 :
    pcp093_odBoxOk 2
      ⟨271, 275, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_39 :
    pcp093_odBoxOk 2
      ⟨275, 279, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_40 :
    pcp093_odBoxOk 2
      ⟨279, 283, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_41 :
    pcp093_odBoxOk 2
      ⟨283, 291, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_42 :
    pcp093_odBoxOk 2
      ⟨291, 299, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_43 :
    pcp093_odBoxOk 2
      ⟨299, 307, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_44 :
    pcp093_odBoxOk 2
      ⟨307, 315, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_45 :
    pcp093_odBoxOk 2
      ⟨315, 323, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_46 :
    pcp093_odBoxOk 2
      ⟨323, 331, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_47 :
    pcp093_odBoxOk 2
      ⟨331, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_48 :
    pcp093_odBoxOk 2
      ⟨339, 347, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_49 :
    pcp093_odBoxOk 2
      ⟨347, 355, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_50 :
    pcp093_odBoxOk 2
      ⟨355, 363, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_51 :
    pcp093_odBoxOk 2
      ⟨363, 371, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_52 :
    pcp093_odBoxOk 2
      ⟨371, 379, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_53 :
    pcp093_odBoxOk 2
      ⟨379, 387, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_54 :
    pcp093_odBoxOk 2
      ⟨387, 395, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_55 :
    pcp093_odBoxOk 2
      ⟨395, 403, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_56 :
    pcp093_odBoxOk 2
      ⟨403, 411, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_57 :
    pcp093_odBoxOk 2
      ⟨411, 427, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_58 :
    pcp093_odBoxOk 2
      ⟨427, 443, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_59 :
    pcp093_odBoxOk 2
      ⟨443, 459, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_60 :
    pcp093_odBoxOk 2
      ⟨459, 475, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_61 :
    pcp093_odBoxOk 2
      ⟨475, 491, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_62 :
    pcp093_odBoxOk 2
      ⟨491, 507, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_63 :
    pcp093_odBoxOk 2
      ⟨507, 523, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_64 :
    pcp093_odBoxOk 2
      ⟨523, 539, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_65 :
    pcp093_odBoxOk 2
      ⟨539, 555, 32, 32, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_66 :
    pcp093_odBoxOk 2
      ⟨555, 571, 32, 31, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_67 :
    pcp093_odBoxOk 2
      ⟨571, 603, 32, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_68 :
    pcp093_odBoxOk 2
      ⟨603, 635, 32, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_69 :
    pcp093_odBoxOk 2
      ⟨635, 667, 32, 29, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_70 :
    pcp093_odBoxOk 2
      ⟨667, 699, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_71 :
    pcp093_odBoxOk 2
      ⟨699, 731, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_72 :
    pcp093_odBoxOk 2
      ⟨731, 763, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_73 :
    pcp093_odBoxOk 2
      ⟨763, 795, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_74 :
    pcp093_odBoxOk 2
      ⟨795, 827, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_75 :
    pcp093_odBoxOk 2
      ⟨827, 859, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_76 :
    pcp093_odBoxOk 2
      ⟨859, 923, 32, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_77 :
    pcp093_odBoxOk 2
      ⟨923, 987, 32, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_78 :
    pcp093_odBoxOk 2
      ⟨987, 1051, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_79 :
    pcp093_odBoxOk 2
      ⟨1051, 1115, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_80 :
    pcp093_odBoxOk 2
      ⟨1115, 1179, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_81 :
    pcp093_odBoxOk 2
      ⟨1179, 1243, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_82 :
    pcp093_odBoxOk 2
      ⟨1243, 1307, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_83 :
    pcp093_odBoxOk 2
      ⟨1307, 1371, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_84 :
    pcp093_odBoxOk 2
      ⟨1371, 1435, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od2_s1_85 :
    pcp093_odBoxOk 2
      ⟨1435, 1536, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp093_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨1257, 1258, 256, 50, 12, 1, false⟩, ⟨629, 630, 128, 44, 12, 1, false⟩,
   ⟨315, 316, 64, 44, 12, 1, false⟩, ⟨158, 159, 32, 44, 12, 1, false⟩,
   ⟨159, 160, 32, 44, 11, 1, false⟩, ⟨160, 161, 32, 43, 11, 1, false⟩,
   ⟨161, 163, 32, 43, 12, 1, false⟩, ⟨163, 165, 32, 43, 11, 1, false⟩,
   ⟨165, 167, 32, 43, 10, 1, false⟩, ⟨167, 169, 32, 43, 10, 1, false⟩,
   ⟨169, 171, 32, 43, 9, 1, false⟩, ⟨171, 173, 32, 43, 9, 1, false⟩,
   ⟨173, 175, 32, 43, 9, 1, false⟩, ⟨175, 177, 32, 43, 9, 1, false⟩,
   ⟨177, 179, 32, 43, 9, 1, false⟩, ⟨179, 183, 32, 43, 11, 1, false⟩,
   ⟨183, 187, 32, 43, 10, 1, false⟩, ⟨187, 191, 32, 43, 9, 1, false⟩,
   ⟨191, 195, 32, 43, 9, 1, false⟩, ⟨195, 199, 32, 42, 9, 1, false⟩,
   ⟨199, 203, 32, 42, 8, 1, false⟩, ⟨203, 207, 32, 42, 8, 1, false⟩,
   ⟨207, 211, 32, 42, 8, 1, false⟩, ⟨211, 215, 32, 42, 8, 1, false⟩,
   ⟨215, 219, 32, 42, 7, 1, false⟩, ⟨219, 223, 32, 42, 7, 1, false⟩,
   ⟨223, 227, 32, 42, 7, 1, false⟩, ⟨227, 231, 32, 41, 7, 1, false⟩,
   ⟨231, 235, 32, 41, 7, 1, false⟩, ⟨235, 239, 32, 41, 7, 1, false⟩,
   ⟨239, 243, 32, 41, 7, 1, false⟩, ⟨243, 247, 32, 41, 7, 1, false⟩,
   ⟨247, 251, 32, 41, 7, 1, false⟩, ⟨251, 255, 32, 41, 7, 1, false⟩,
   ⟨255, 259, 32, 41, 7, 1, false⟩, ⟨259, 263, 32, 40, 7, 1, false⟩,
   ⟨263, 267, 32, 40, 7, 1, false⟩, ⟨267, 271, 32, 40, 7, 1, false⟩,
   ⟨271, 275, 32, 40, 7, 1, false⟩, ⟨275, 279, 32, 40, 7, 1, false⟩,
   ⟨279, 283, 32, 40, 6, 1, false⟩, ⟨283, 291, 32, 40, 10, 1, false⟩,
   ⟨291, 299, 32, 39, 9, 1, false⟩, ⟨299, 307, 32, 39, 8, 1, false⟩,
   ⟨307, 315, 32, 39, 8, 1, false⟩, ⟨315, 323, 32, 39, 7, 1, false⟩,
   ⟨323, 331, 32, 38, 7, 1, false⟩, ⟨331, 339, 32, 38, 7, 1, false⟩,
   ⟨339, 347, 32, 38, 7, 1, false⟩, ⟨347, 355, 32, 38, 6, 1, false⟩,
   ⟨355, 363, 32, 37, 6, 1, false⟩, ⟨363, 371, 32, 37, 6, 1, false⟩,
   ⟨371, 379, 32, 37, 6, 1, false⟩, ⟨379, 387, 32, 37, 5, 1, false⟩,
   ⟨387, 395, 32, 36, 5, 1, false⟩, ⟨395, 403, 32, 36, 5, 1, false⟩,
   ⟨403, 411, 32, 36, 5, 1, false⟩, ⟨411, 427, 32, 36, 7, 1, false⟩,
   ⟨427, 443, 32, 35, 6, 1, false⟩, ⟨443, 459, 32, 35, 6, 1, false⟩]
def pcp093_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨459, 475, 32, 34, 5, 1, false⟩, ⟨475, 491, 32, 34, 5, 1, false⟩,
   ⟨491, 507, 32, 33, 5, 1, false⟩, ⟨507, 523, 32, 33, 5, 1, false⟩,
   ⟨523, 539, 32, 32, 5, 1, false⟩, ⟨539, 555, 32, 32, 4, 1, false⟩,
   ⟨555, 571, 32, 31, 4, 1, false⟩, ⟨571, 603, 32, 31, 6, 1, false⟩,
   ⟨603, 635, 32, 30, 6, 1, false⟩, ⟨635, 667, 32, 29, 8, 0, false⟩,
   ⟨667, 699, 32, 28, 6, 0, false⟩, ⟨699, 731, 32, 27, 5, 0, false⟩,
   ⟨731, 763, 32, 26, 5, 0, false⟩, ⟨763, 795, 32, 25, 4, 0, false⟩,
   ⟨795, 827, 32, 24, 4, 0, false⟩, ⟨827, 859, 32, 23, 4, 0, false⟩,
   ⟨859, 923, 32, 22, 6, 1, false⟩, ⟨923, 987, 32, 20, 6, 0, false⟩,
   ⟨987, 1051, 32, 18, 5, 0, false⟩, ⟨1051, 1115, 32, 16, 5, 0, false⟩,
   ⟨1115, 1179, 32, 14, 5, 0, false⟩, ⟨1179, 1243, 32, 12, 4, 0, false⟩,
   ⟨1243, 1307, 32, 10, 4, 0, false⟩, ⟨1307, 1371, 32, 8, 4, 0, false⟩,
   ⟨1371, 1435, 32, 6, 4, 0, false⟩, ⟨1435, 1536, 32, 4, 4, 0, false⟩]
def pcp093_od2_s1_boxes : List OddFastBox :=
  pcp093_od2_s1_boxes_c0 ++ pcp093_od2_s1_boxes_c1
private theorem pcp093_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp093_pPos pcp093_pNeg pcp093_pPosCol pcp093_pNegCol
      1018 1021 2480 2500 2000 2 48 1 1536 32
      459 32 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp093_pPos pcp093_pNeg pcp093_pPosCol pcp093_pNegCol
      1018 1021 2480 2500 2000 2 48 1 1536 32
      1257 256 (pcp093_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_59 <|
  hr
private theorem pcp093_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp093_pPos pcp093_pNeg pcp093_pPosCol pcp093_pNegCol
      1018 1021 2480 2500 2000 2 48 1 1536 32
      459 32 pcp093_od2_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od2_s1_85 <|
  checkOddSegFast_nil (by decide)
theorem pcp093_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp093_pPos pcp093_pNeg pcp093_pPosCol pcp093_pNegCol
      1018 1021 2480 2500 2000 2 48 1 1536 32
      1257 256 pcp093_od2_s1_boxes = true :=
  pcp093_od2_s1_ok_s0 <|
  pcp093_od2_s1_ok_last

theorem pcp093_od2_s1 :
    OnRect 1018 1021 2480 2500 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp093_alpha 48 1 2
        1257 256 1536 32) :=
  pcp093_oddSeg 2 1257 256 (by decide) 1536 32 (by decide)
    pcp093_od2_s1_boxes rfl pcp093_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
