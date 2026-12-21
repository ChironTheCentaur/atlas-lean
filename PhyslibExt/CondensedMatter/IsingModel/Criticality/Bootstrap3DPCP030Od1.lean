/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP030Core

/-!
# Parent Odd Continuum Chunk 1 for `[103/200,517/1000]x[703/500,176/125]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp030_od1_s0_0 :
    pcp030_odBoxOk 1
      ⟨16, 17, 8, 46, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp030_od1_s0_1 :
    pcp030_odBoxOk 1
      ⟨17, 18, 8, 46, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp030_od1_s0_2 :
    pcp030_odBoxOk 1
      ⟨18, 19, 8, 46, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp030_od1_s0_3 :
    pcp030_odBoxOk 1
      ⟨19, 20, 8, 46, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp030_od1_s0_4 :
    pcp030_odBoxOk 1
      ⟨40, 41, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s0_5 :
    pcp030_odBoxOk 1
      ⟨41, 42, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s0_6 :
    pcp030_odBoxOk 1
      ⟨42, 43, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s0_7 :
    pcp030_odBoxOk 1
      ⟨43, 44, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s0_8 :
    pcp030_odBoxOk 1
      ⟨44, 45, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s0_9 :
    pcp030_odBoxOk 1
      ⟨45, 46, 16, 46, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s0_10 :
    pcp030_odBoxOk 1
      ⟨92, 93, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s0_11 :
    pcp030_odBoxOk 1
      ⟨93, 94, 32, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s0_12 :
    pcp030_odBoxOk 1
      ⟨94, 95, 32, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s0_13 :
    pcp030_odBoxOk 1
      ⟨95, 96, 32, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s0_14 :
    pcp030_odBoxOk 1
      ⟨96, 97, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s0_15 :
    pcp030_odBoxOk 1
      ⟨97, 98, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s0_16 :
    pcp030_odBoxOk 1
      ⟨98, 99, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s0_17 :
    pcp030_odBoxOk 1
      ⟨99, 100, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s0_18 :
    pcp030_odBoxOk 1
      ⟨200, 201, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s0_19 :
    pcp030_odBoxOk 1
      ⟨201, 202, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s0_20 :
    pcp030_odBoxOk 1
      ⟨202, 203, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s0_21 :
    pcp030_odBoxOk 1
      ⟨203, 204, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s0_22 :
    pcp030_odBoxOk 1
      ⟨408, 409, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s0_23 :
    pcp030_odBoxOk 1
      ⟨1636, 1637, 512, 51, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s0_24 :
    pcp030_odBoxOk 1
      ⟨1637, 1638, 512, 51, 18, 2, false⟩ = true := by
  decide +kernel
def pcp030_od1_s0_boxes : List OddFastBox :=
  [⟨16, 17, 8, 46, 9, 1, true⟩, ⟨17, 18, 8, 46, 9, 1, true⟩, ⟨18, 19, 8, 46, 10, 1, true⟩,
   ⟨19, 20, 8, 46, 11, 1, true⟩, ⟨40, 41, 16, 46, 10, 1, false⟩, ⟨41, 42, 16, 46, 10, 1, false⟩,
   ⟨42, 43, 16, 46, 11, 1, false⟩, ⟨43, 44, 16, 46, 11, 1, false⟩, ⟨44, 45, 16, 46, 11, 1, false⟩,
   ⟨45, 46, 16, 46, 12, 1, false⟩, ⟨92, 93, 32, 46, 10, 1, false⟩, ⟨93, 94, 32, 46, 11, 1, false⟩,
   ⟨94, 95, 32, 46, 11, 1, false⟩, ⟨95, 96, 32, 46, 11, 1, false⟩, ⟨96, 97, 32, 45, 11, 1, false⟩,
   ⟨97, 98, 32, 45, 12, 1, false⟩, ⟨98, 99, 32, 45, 12, 1, false⟩,
   ⟨99, 100, 32, 45, 13, 1, false⟩, ⟨200, 201, 64, 45, 12, 1, false⟩,
   ⟨201, 202, 64, 45, 13, 1, false⟩, ⟨202, 203, 64, 45, 13, 1, false⟩,
   ⟨203, 204, 64, 45, 15, 1, false⟩, ⟨408, 409, 128, 45, 15, 1, false⟩,
   ⟨1636, 1637, 512, 51, 15, 1, false⟩, ⟨1637, 1638, 512, 51, 18, 2, false⟩]
theorem pcp030_od1_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp030_pPos pcp030_pNeg pcp030_pPosCol pcp030_pNegCol
      515 517 1406 1408 1000 1 48 1 1638 512 16 8 pcp030_od1_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s0_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp030_od1_s0 :
    OnRect 515 517 1406 1408 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp030_alpha 48 1 1
        16 8 1638 512) :=
  pcp030_oddSeg 1 16 8 (by decide) 1638 512 (by decide)
    pcp030_od1_s0_boxes rfl pcp030_od1_s0_ok

theorem pcp030_od1_s1_0 :
    pcp030_odBoxOk 1
      ⟨847, 848, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_1 :
    pcp030_odBoxOk 1
      ⟨424, 425, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_2 :
    pcp030_odBoxOk 1
      ⟨425, 427, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_3 :
    pcp030_odBoxOk 1
      ⟨427, 429, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_4 :
    pcp030_odBoxOk 1
      ⟨429, 431, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_5 :
    pcp030_odBoxOk 1
      ⟨431, 435, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_6 :
    pcp030_odBoxOk 1
      ⟨435, 439, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_7 :
    pcp030_odBoxOk 1
      ⟨439, 443, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_8 :
    pcp030_odBoxOk 1
      ⟨443, 447, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_9 :
    pcp030_odBoxOk 1
      ⟨447, 451, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_10 :
    pcp030_odBoxOk 1
      ⟨451, 455, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_11 :
    pcp030_odBoxOk 1
      ⟨455, 463, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_12 :
    pcp030_odBoxOk 1
      ⟨463, 471, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_13 :
    pcp030_odBoxOk 1
      ⟨471, 479, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_14 :
    pcp030_odBoxOk 1
      ⟨479, 487, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_15 :
    pcp030_odBoxOk 1
      ⟨487, 495, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_16 :
    pcp030_odBoxOk 1
      ⟨495, 503, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_17 :
    pcp030_odBoxOk 1
      ⟨503, 511, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_18 :
    pcp030_odBoxOk 1
      ⟨511, 519, 128, 45, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_19 :
    pcp030_odBoxOk 1
      ⟨519, 535, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_20 :
    pcp030_odBoxOk 1
      ⟨535, 551, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_21 :
    pcp030_odBoxOk 1
      ⟨551, 567, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_22 :
    pcp030_odBoxOk 1
      ⟨567, 583, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_23 :
    pcp030_odBoxOk 1
      ⟨583, 599, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_24 :
    pcp030_odBoxOk 1
      ⟨599, 615, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_25 :
    pcp030_odBoxOk 1
      ⟨615, 631, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_26 :
    pcp030_odBoxOk 1
      ⟨631, 647, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_27 :
    pcp030_odBoxOk 1
      ⟨647, 663, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_28 :
    pcp030_odBoxOk 1
      ⟨663, 679, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_29 :
    pcp030_odBoxOk 1
      ⟨679, 711, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_30 :
    pcp030_odBoxOk 1
      ⟨711, 743, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_31 :
    pcp030_odBoxOk 1
      ⟨743, 775, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_32 :
    pcp030_odBoxOk 1
      ⟨775, 807, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_33 :
    pcp030_odBoxOk 1
      ⟨807, 839, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_34 :
    pcp030_odBoxOk 1
      ⟨839, 871, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_35 :
    pcp030_odBoxOk 1
      ⟨871, 903, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_36 :
    pcp030_odBoxOk 1
      ⟨903, 935, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_37 :
    pcp030_odBoxOk 1
      ⟨935, 967, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_38 :
    pcp030_odBoxOk 1
      ⟨967, 999, 128, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_39 :
    pcp030_odBoxOk 1
      ⟨999, 1031, 128, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_40 :
    pcp030_odBoxOk 1
      ⟨1031, 1063, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_41 :
    pcp030_odBoxOk 1
      ⟨1063, 1095, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_42 :
    pcp030_odBoxOk 1
      ⟨1095, 1127, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_43 :
    pcp030_odBoxOk 1
      ⟨1127, 1191, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_44 :
    pcp030_odBoxOk 1
      ⟨1191, 1255, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_45 :
    pcp030_odBoxOk 1
      ⟨1255, 1319, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_46 :
    pcp030_odBoxOk 1
      ⟨1319, 1383, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_47 :
    pcp030_odBoxOk 1
      ⟨1383, 1447, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_48 :
    pcp030_odBoxOk 1
      ⟨1447, 1511, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_49 :
    pcp030_odBoxOk 1
      ⟨1511, 1575, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_50 :
    pcp030_odBoxOk 1
      ⟨1575, 1639, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_51 :
    pcp030_odBoxOk 1
      ⟨1639, 1703, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_52 :
    pcp030_odBoxOk 1
      ⟨1703, 1767, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_53 :
    pcp030_odBoxOk 1
      ⟨1767, 1831, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_54 :
    pcp030_odBoxOk 1
      ⟨1831, 1895, 128, 34, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_55 :
    pcp030_odBoxOk 1
      ⟨1895, 2023, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_56 :
    pcp030_odBoxOk 1
      ⟨2023, 2151, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_57 :
    pcp030_odBoxOk 1
      ⟨2151, 2279, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_58 :
    pcp030_odBoxOk 1
      ⟨2279, 2407, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_59 :
    pcp030_odBoxOk 1
      ⟨2407, 2535, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_60 :
    pcp030_odBoxOk 1
      ⟨2535, 2663, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_61 :
    pcp030_odBoxOk 1
      ⟨2663, 2791, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_62 :
    pcp030_odBoxOk 1
      ⟨2791, 2919, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_63 :
    pcp030_odBoxOk 1
      ⟨2919, 3047, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_64 :
    pcp030_odBoxOk 1
      ⟨3047, 3175, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_65 :
    pcp030_odBoxOk 1
      ⟨3175, 3431, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_66 :
    pcp030_odBoxOk 1
      ⟨3431, 3687, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_67 :
    pcp030_odBoxOk 1
      ⟨3687, 3943, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_68 :
    pcp030_odBoxOk 1
      ⟨3943, 4199, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_69 :
    pcp030_odBoxOk 1
      ⟨4199, 4455, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_70 :
    pcp030_odBoxOk 1
      ⟨4455, 4711, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_71 :
    pcp030_odBoxOk 1
      ⟨4711, 4967, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_72 :
    pcp030_odBoxOk 1
      ⟨4967, 5223, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_73 :
    pcp030_odBoxOk 1
      ⟨5223, 5479, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_74 :
    pcp030_odBoxOk 1
      ⟨5479, 5735, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od1_s1_75 :
    pcp030_odBoxOk 1
      ⟨5735, 6144, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp030_od1_s1_boxes : List OddFastBox :=
  [⟨847, 848, 256, 51, 15, 1, false⟩, ⟨424, 425, 128, 45, 14, 1, false⟩,
   ⟨425, 427, 128, 45, 14, 1, false⟩, ⟨427, 429, 128, 45, 13, 1, false⟩,
   ⟨429, 431, 128, 45, 13, 1, false⟩, ⟨431, 435, 128, 45, 14, 1, false⟩,
   ⟨435, 439, 128, 45, 12, 1, false⟩, ⟨439, 443, 128, 45, 12, 1, false⟩,
   ⟨443, 447, 128, 45, 11, 1, false⟩, ⟨447, 451, 128, 45, 11, 1, false⟩,
   ⟨451, 455, 128, 45, 11, 1, false⟩, ⟨455, 463, 128, 45, 12, 1, false⟩,
   ⟨463, 471, 128, 45, 11, 1, false⟩, ⟨471, 479, 128, 45, 11, 1, false⟩,
   ⟨479, 487, 128, 45, 10, 1, false⟩, ⟨487, 495, 128, 45, 10, 1, false⟩,
   ⟨495, 503, 128, 45, 10, 1, false⟩, ⟨503, 511, 128, 45, 10, 1, false⟩,
   ⟨511, 519, 128, 45, 9, 1, false⟩, ⟨519, 535, 128, 44, 12, 1, false⟩,
   ⟨535, 551, 128, 44, 10, 1, false⟩, ⟨551, 567, 128, 44, 10, 1, false⟩,
   ⟨567, 583, 128, 44, 9, 1, false⟩, ⟨583, 599, 128, 44, 9, 1, false⟩,
   ⟨599, 615, 128, 44, 9, 1, false⟩, ⟨615, 631, 128, 44, 9, 1, false⟩,
   ⟨631, 647, 128, 44, 8, 1, false⟩, ⟨647, 663, 128, 43, 8, 1, false⟩,
   ⟨663, 679, 128, 43, 8, 1, false⟩, ⟨679, 711, 128, 43, 11, 1, false⟩,
   ⟨711, 743, 128, 43, 9, 1, false⟩, ⟨743, 775, 128, 43, 8, 1, false⟩,
   ⟨775, 807, 128, 42, 8, 1, false⟩, ⟨807, 839, 128, 42, 8, 1, false⟩,
   ⟨839, 871, 128, 42, 7, 1, false⟩, ⟨871, 903, 128, 42, 7, 1, false⟩,
   ⟨903, 935, 128, 41, 7, 1, false⟩, ⟨935, 967, 128, 41, 7, 1, false⟩,
   ⟨967, 999, 128, 41, 6, 1, false⟩, ⟨999, 1031, 128, 41, 6, 1, false⟩,
   ⟨1031, 1063, 128, 40, 6, 1, false⟩, ⟨1063, 1095, 128, 40, 6, 1, false⟩,
   ⟨1095, 1127, 128, 40, 6, 1, false⟩, ⟨1127, 1191, 128, 40, 8, 1, false⟩,
   ⟨1191, 1255, 128, 39, 7, 1, false⟩, ⟨1255, 1319, 128, 39, 7, 1, false⟩,
   ⟨1319, 1383, 128, 38, 6, 1, false⟩, ⟨1383, 1447, 128, 38, 6, 1, false⟩,
   ⟨1447, 1511, 128, 37, 7, 0, false⟩, ⟨1511, 1575, 128, 37, 6, 0, false⟩,
   ⟨1575, 1639, 128, 36, 6, 0, false⟩, ⟨1639, 1703, 128, 36, 5, 0, false⟩,
   ⟨1703, 1767, 128, 35, 5, 0, false⟩, ⟨1767, 1831, 128, 35, 5, 0, false⟩,
   ⟨1831, 1895, 128, 34, 4, 0, false⟩, ⟨1895, 2023, 128, 34, 7, 1, false⟩,
   ⟨2023, 2151, 128, 33, 6, 0, false⟩, ⟨2151, 2279, 128, 32, 5, 0, false⟩,
   ⟨2279, 2407, 128, 31, 5, 0, false⟩, ⟨2407, 2535, 128, 30, 5, 0, false⟩,
   ⟨2535, 2663, 128, 29, 4, 0, false⟩, ⟨2663, 2791, 128, 28, 4, 0, false⟩,
   ⟨2791, 2919, 128, 27, 4, 0, false⟩, ⟨2919, 3047, 128, 26, 4, 0, false⟩,
   ⟨3047, 3175, 128, 25, 4, 0, false⟩, ⟨3175, 3431, 128, 24, 6, 0, false⟩,
   ⟨3431, 3687, 128, 22, 5, 0, false⟩, ⟨3687, 3943, 128, 20, 5, 0, false⟩,
   ⟨3943, 4199, 128, 18, 5, 0, false⟩, ⟨4199, 4455, 128, 16, 4, 0, false⟩,
   ⟨4455, 4711, 128, 14, 4, 0, false⟩, ⟨4711, 4967, 128, 12, 4, 0, false⟩,
   ⟨4967, 5223, 128, 10, 4, 0, false⟩, ⟨5223, 5479, 128, 8, 4, 0, false⟩,
   ⟨5479, 5735, 128, 6, 4, 0, false⟩, ⟨5735, 6144, 128, 4, 4, 0, false⟩]
theorem pcp030_od1_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp030_pPos pcp030_pNeg pcp030_pPosCol pcp030_pNegCol
      515 517 1406 1408 1000 1 48 1 6144 128 847 256 pcp030_od1_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od1_s1_75 <|
  checkOddSegFast_nil (by decide)

theorem pcp030_od1_s1 :
    OnRect 515 517 1406 1408 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp030_alpha 48 1 1
        847 256 6144 128) :=
  pcp030_oddSeg 1 847 256 (by decide) 6144 128 (by decide)
    pcp030_od1_s1_boxes rfl pcp030_od1_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
