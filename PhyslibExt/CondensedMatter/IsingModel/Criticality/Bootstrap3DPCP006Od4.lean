/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP006Core

/-!
# Parent Odd Continuum Chunk 4 for `[103/200,517/1000]x[139/100,557/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp006_od4_s0_0 :
    pcp006_odBoxOk 4
      ⟨321, 325, 64, 43, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od4_s0_1 :
    pcp006_odBoxOk 4
      ⟨325, 329, 64, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od4_s0_2 :
    pcp006_odBoxOk 4
      ⟨329, 337, 64, 43, 21, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od4_s0_3 :
    pcp006_odBoxOk 4
      ⟨337, 345, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od4_s0_4 :
    pcp006_odBoxOk 4
      ⟨345, 353, 64, 43, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od4_s0_5 :
    pcp006_odBoxOk 4
      ⟨353, 357, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s0_6 :
    pcp006_odBoxOk 4
      ⟨357, 361, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s0_7 :
    pcp006_odBoxOk 4
      ⟨361, 365, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s0_8 :
    pcp006_odBoxOk 4
      ⟨365, 369, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s0_9 :
    pcp006_odBoxOk 4
      ⟨369, 373, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s0_10 :
    pcp006_odBoxOk 4
      ⟨373, 375, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s0_11 :
    pcp006_odBoxOk 4
      ⟨375, 377, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s0_12 :
    pcp006_odBoxOk 4
      ⟨377, 379, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s0_13 :
    pcp006_odBoxOk 4
      ⟨379, 381, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s0_14 :
    pcp006_odBoxOk 4
      ⟨381, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s0_15 :
    pcp006_odBoxOk 4
      ⟨383, 385, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s0_16 :
    pcp006_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s0_17 :
    pcp006_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s0_18 :
    pcp006_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s0_19 :
    pcp006_odBoxOk 4
      ⟨388, 389, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s0_20 :
    pcp006_odBoxOk 4
      ⟨778, 779, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s0_21 :
    pcp006_odBoxOk 4
      ⟨3116, 3117, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s0_22 :
    pcp006_odBoxOk 4
      ⟨6234, 6235, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
def pcp006_od4_s0_boxes : List OddFastBox :=
  [⟨321, 325, 64, 43, 12, 1, true⟩, ⟨325, 329, 64, 43, 10, 1, true⟩,
   ⟨329, 337, 64, 43, 21, 1, true⟩, ⟨337, 345, 64, 43, 11, 1, true⟩,
   ⟨345, 353, 64, 43, 12, 1, true⟩, ⟨353, 357, 64, 43, 10, 1, false⟩,
   ⟨357, 361, 64, 43, 10, 1, false⟩, ⟨361, 365, 64, 43, 11, 1, false⟩,
   ⟨365, 369, 64, 43, 11, 1, false⟩, ⟨369, 373, 64, 43, 11, 1, false⟩,
   ⟨373, 375, 64, 43, 10, 1, false⟩, ⟨375, 377, 64, 43, 10, 1, false⟩,
   ⟨377, 379, 64, 43, 11, 1, false⟩, ⟨379, 381, 64, 43, 11, 1, false⟩,
   ⟨381, 383, 64, 43, 11, 1, false⟩, ⟨383, 385, 64, 43, 12, 1, false⟩,
   ⟨385, 386, 64, 42, 11, 1, false⟩, ⟨386, 387, 64, 42, 12, 1, false⟩,
   ⟨387, 388, 64, 42, 13, 1, false⟩, ⟨388, 389, 64, 42, 15, 1, false⟩,
   ⟨778, 779, 128, 42, 15, 1, false⟩, ⟨3116, 3117, 512, 48, 15, 1, false⟩,
   ⟨6234, 6235, 1024, 48, 15, 1, false⟩]
theorem pcp006_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 4 48 1 6235 1024 321 64 pcp006_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp006_od4_s0 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 4
        321 64 6235 1024) :=
  pcp006_oddSeg 4 321 64 (by decide) 6235 1024 (by decide)
    pcp006_od4_s0_boxes rfl pcp006_od4_s0_ok

theorem pcp006_od4_s1_0 :
    pcp006_odBoxOk 4
      ⟨6315, 6317, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_1 :
    pcp006_odBoxOk 4
      ⟨6317, 6321, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_2 :
    pcp006_odBoxOk 4
      ⟨6321, 6329, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_3 :
    pcp006_odBoxOk 4
      ⟨6329, 6345, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_4 :
    pcp006_odBoxOk 4
      ⟨6345, 6361, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_5 :
    pcp006_odBoxOk 4
      ⟨6361, 6393, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_6 :
    pcp006_odBoxOk 4
      ⟨6393, 6425, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_7 :
    pcp006_odBoxOk 4
      ⟨6425, 6457, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_8 :
    pcp006_odBoxOk 4
      ⟨6457, 6489, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_9 :
    pcp006_odBoxOk 4
      ⟨6489, 6521, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_10 :
    pcp006_odBoxOk 4
      ⟨6521, 6585, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_11 :
    pcp006_odBoxOk 4
      ⟨6585, 6649, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_12 :
    pcp006_odBoxOk 4
      ⟨6649, 6713, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_13 :
    pcp006_odBoxOk 4
      ⟨6713, 6777, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_14 :
    pcp006_odBoxOk 4
      ⟨6777, 6841, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_15 :
    pcp006_odBoxOk 4
      ⟨6841, 6905, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_16 :
    pcp006_odBoxOk 4
      ⟨6905, 6969, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_17 :
    pcp006_odBoxOk 4
      ⟨6969, 7097, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_18 :
    pcp006_odBoxOk 4
      ⟨7097, 7225, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_19 :
    pcp006_odBoxOk 4
      ⟨7225, 7353, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_20 :
    pcp006_odBoxOk 4
      ⟨7353, 7481, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_21 :
    pcp006_odBoxOk 4
      ⟨7481, 7609, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_22 :
    pcp006_odBoxOk 4
      ⟨7609, 7737, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_23 :
    pcp006_odBoxOk 4
      ⟨7737, 7865, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_24 :
    pcp006_odBoxOk 4
      ⟨7865, 7993, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_25 :
    pcp006_odBoxOk 4
      ⟨7993, 8121, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_26 :
    pcp006_odBoxOk 4
      ⟨8121, 8249, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_27 :
    pcp006_odBoxOk 4
      ⟨8249, 8377, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_28 :
    pcp006_odBoxOk 4
      ⟨8377, 8505, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_29 :
    pcp006_odBoxOk 4
      ⟨8505, 8633, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_30 :
    pcp006_odBoxOk 4
      ⟨8633, 8761, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_31 :
    pcp006_odBoxOk 4
      ⟨8761, 8889, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_32 :
    pcp006_odBoxOk 4
      ⟨8889, 9017, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_33 :
    pcp006_odBoxOk 4
      ⟨9017, 9145, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_34 :
    pcp006_odBoxOk 4
      ⟨9145, 9273, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_35 :
    pcp006_odBoxOk 4
      ⟨9273, 9401, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_36 :
    pcp006_odBoxOk 4
      ⟨9401, 9529, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_37 :
    pcp006_odBoxOk 4
      ⟨9529, 9657, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_38 :
    pcp006_odBoxOk 4
      ⟨9657, 9785, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_39 :
    pcp006_odBoxOk 4
      ⟨9785, 9913, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_40 :
    pcp006_odBoxOk 4
      ⟨9913, 10041, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_41 :
    pcp006_odBoxOk 4
      ⟨10041, 10169, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_42 :
    pcp006_odBoxOk 4
      ⟨10169, 10297, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_43 :
    pcp006_odBoxOk 4
      ⟨10297, 10425, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_44 :
    pcp006_odBoxOk 4
      ⟨10425, 10553, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_45 :
    pcp006_odBoxOk 4
      ⟨10553, 10617, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_46 :
    pcp006_odBoxOk 4
      ⟨10617, 10681, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_47 :
    pcp006_odBoxOk 4
      ⟨10681, 10745, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_48 :
    pcp006_odBoxOk 4
      ⟨10745, 10809, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_49 :
    pcp006_odBoxOk 4
      ⟨10809, 10873, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_50 :
    pcp006_odBoxOk 4
      ⟨10873, 10937, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_51 :
    pcp006_odBoxOk 4
      ⟨10937, 11001, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_52 :
    pcp006_odBoxOk 4
      ⟨11001, 11065, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_53 :
    pcp006_odBoxOk 4
      ⟨11065, 11129, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_54 :
    pcp006_odBoxOk 4
      ⟨11129, 11193, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_55 :
    pcp006_odBoxOk 4
      ⟨11193, 11257, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_56 :
    pcp006_odBoxOk 4
      ⟨11257, 11321, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_57 :
    pcp006_odBoxOk 4
      ⟨11321, 11353, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_58 :
    pcp006_odBoxOk 4
      ⟨11353, 11385, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_59 :
    pcp006_odBoxOk 4
      ⟨11385, 11417, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_60 :
    pcp006_odBoxOk 4
      ⟨11417, 11449, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_61 :
    pcp006_odBoxOk 4
      ⟨11449, 11481, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_62 :
    pcp006_odBoxOk 4
      ⟨11481, 11513, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_63 :
    pcp006_odBoxOk 4
      ⟨11513, 11577, 1024, 37, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_64 :
    pcp006_odBoxOk 4
      ⟨11577, 11641, 1024, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_65 :
    pcp006_odBoxOk 4
      ⟨11641, 11705, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_66 :
    pcp006_odBoxOk 4
      ⟨11705, 11769, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_67 :
    pcp006_odBoxOk 4
      ⟨11769, 11833, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_68 :
    pcp006_odBoxOk 4
      ⟨11833, 11897, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_69 :
    pcp006_odBoxOk 4
      ⟨11897, 11961, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_70 :
    pcp006_odBoxOk 4
      ⟨11961, 12025, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_71 :
    pcp006_odBoxOk 4
      ⟨12025, 12089, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_72 :
    pcp006_odBoxOk 4
      ⟨12089, 12153, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_73 :
    pcp006_odBoxOk 4
      ⟨12153, 12281, 1024, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_74 :
    pcp006_odBoxOk 4
      ⟨12281, 12409, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_75 :
    pcp006_odBoxOk 4
      ⟨12409, 12537, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_76 :
    pcp006_odBoxOk 4
      ⟨12537, 12665, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_77 :
    pcp006_odBoxOk 4
      ⟨12665, 12793, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_78 :
    pcp006_odBoxOk 4
      ⟨12793, 12921, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_79 :
    pcp006_odBoxOk 4
      ⟨12921, 13049, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_80 :
    pcp006_odBoxOk 4
      ⟨13049, 13177, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_81 :
    pcp006_odBoxOk 4
      ⟨13177, 13305, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_82 :
    pcp006_odBoxOk 4
      ⟨13305, 13433, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_83 :
    pcp006_odBoxOk 4
      ⟨13433, 13689, 1024, 35, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_84 :
    pcp006_odBoxOk 4
      ⟨13689, 13945, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_85 :
    pcp006_odBoxOk 4
      ⟨13945, 14201, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_86 :
    pcp006_odBoxOk 4
      ⟨14201, 14457, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_87 :
    pcp006_odBoxOk 4
      ⟨14457, 14713, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_88 :
    pcp006_odBoxOk 4
      ⟨14713, 14969, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_89 :
    pcp006_odBoxOk 4
      ⟨14969, 15225, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_90 :
    pcp006_odBoxOk 4
      ⟨15225, 15481, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_91 :
    pcp006_odBoxOk 4
      ⟨15481, 15737, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_92 :
    pcp006_odBoxOk 4
      ⟨15737, 15993, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_93 :
    pcp006_odBoxOk 4
      ⟨15993, 16249, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_94 :
    pcp006_odBoxOk 4
      ⟨16249, 16505, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_95 :
    pcp006_odBoxOk 4
      ⟨16505, 16761, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_96 :
    pcp006_odBoxOk 4
      ⟨16761, 17273, 1024, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_97 :
    pcp006_odBoxOk 4
      ⟨17273, 17785, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_98 :
    pcp006_odBoxOk 4
      ⟨17785, 18297, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_99 :
    pcp006_odBoxOk 4
      ⟨18297, 18809, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_100 :
    pcp006_odBoxOk 4
      ⟨18809, 19321, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_101 :
    pcp006_odBoxOk 4
      ⟨19321, 19833, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_102 :
    pcp006_odBoxOk 4
      ⟨19833, 20345, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_103 :
    pcp006_odBoxOk 4
      ⟨20345, 20857, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_104 :
    pcp006_odBoxOk 4
      ⟨20857, 21369, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_105 :
    pcp006_odBoxOk 4
      ⟨21369, 21881, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_106 :
    pcp006_odBoxOk 4
      ⟨21881, 22393, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_107 :
    pcp006_odBoxOk 4
      ⟨22393, 22905, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_108 :
    pcp006_odBoxOk 4
      ⟨22905, 23417, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_109 :
    pcp006_odBoxOk 4
      ⟨23417, 23929, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_110 :
    pcp006_odBoxOk 4
      ⟨23929, 24953, 1024, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_111 :
    pcp006_odBoxOk 4
      ⟨24953, 25977, 1024, 24, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_112 :
    pcp006_odBoxOk 4
      ⟨25977, 27001, 1024, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_113 :
    pcp006_odBoxOk 4
      ⟨27001, 28025, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_114 :
    pcp006_odBoxOk 4
      ⟨28025, 29049, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_115 :
    pcp006_odBoxOk 4
      ⟨29049, 30073, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_116 :
    pcp006_odBoxOk 4
      ⟨30073, 31097, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_117 :
    pcp006_odBoxOk 4
      ⟨31097, 32121, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_118 :
    pcp006_odBoxOk 4
      ⟨32121, 33145, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_119 :
    pcp006_odBoxOk 4
      ⟨33145, 34169, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_120 :
    pcp006_odBoxOk 4
      ⟨34169, 35193, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_121 :
    pcp006_odBoxOk 4
      ⟨35193, 36217, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_122 :
    pcp006_odBoxOk 4
      ⟨36217, 37241, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_123 :
    pcp006_odBoxOk 4
      ⟨37241, 38265, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_124 :
    pcp006_odBoxOk 4
      ⟨38265, 39289, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_125 :
    pcp006_odBoxOk 4
      ⟨39289, 41337, 1024, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_126 :
    pcp006_odBoxOk 4
      ⟨41337, 43385, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_127 :
    pcp006_odBoxOk 4
      ⟨43385, 45433, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_128 :
    pcp006_odBoxOk 4
      ⟨90866, 94585, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od4_s1_129 :
    pcp006_odBoxOk 4
      ⟨94585, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp006_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨6315, 6317, 1024, 48, 14, 1, false⟩, ⟨6317, 6321, 1024, 48, 13, 1, false⟩,
   ⟨6321, 6329, 1024, 42, 13, 1, false⟩, ⟨6329, 6345, 1024, 42, 13, 1, false⟩,
   ⟨6345, 6361, 1024, 42, 12, 1, false⟩, ⟨6361, 6393, 1024, 42, 14, 1, false⟩,
   ⟨6393, 6425, 1024, 42, 12, 1, false⟩, ⟨6425, 6457, 1024, 42, 11, 1, false⟩,
   ⟨6457, 6489, 1024, 42, 11, 1, false⟩, ⟨6489, 6521, 1024, 42, 10, 1, false⟩,
   ⟨6521, 6585, 1024, 42, 11, 1, false⟩, ⟨6585, 6649, 1024, 42, 11, 1, false⟩,
   ⟨6649, 6713, 1024, 42, 10, 1, false⟩, ⟨6713, 6777, 1024, 42, 9, 1, false⟩,
   ⟨6777, 6841, 1024, 42, 9, 1, false⟩, ⟨6841, 6905, 1024, 42, 9, 1, false⟩,
   ⟨6905, 6969, 1024, 42, 9, 1, false⟩, ⟨6969, 7097, 1024, 42, 11, 1, false⟩,
   ⟨7097, 7225, 1024, 42, 10, 1, false⟩, ⟨7225, 7353, 1024, 41, 9, 1, false⟩,
   ⟨7353, 7481, 1024, 41, 9, 1, false⟩, ⟨7481, 7609, 1024, 41, 8, 1, false⟩,
   ⟨7609, 7737, 1024, 41, 8, 1, false⟩, ⟨7737, 7865, 1024, 41, 8, 1, false⟩,
   ⟨7865, 7993, 1024, 41, 8, 1, false⟩, ⟨7993, 8121, 1024, 41, 8, 1, false⟩,
   ⟨8121, 8249, 1024, 41, 7, 1, false⟩, ⟨8249, 8377, 1024, 40, 7, 1, false⟩,
   ⟨8377, 8505, 1024, 40, 7, 1, false⟩, ⟨8505, 8633, 1024, 40, 7, 1, false⟩,
   ⟨8633, 8761, 1024, 40, 7, 1, false⟩, ⟨8761, 8889, 1024, 40, 7, 1, false⟩,
   ⟨8889, 9017, 1024, 40, 7, 1, false⟩, ⟨9017, 9145, 1024, 40, 7, 1, false⟩,
   ⟨9145, 9273, 1024, 40, 7, 1, false⟩, ⟨9273, 9401, 1024, 39, 7, 1, false⟩,
   ⟨9401, 9529, 1024, 39, 7, 1, false⟩, ⟨9529, 9657, 1024, 39, 7, 1, false⟩,
   ⟨9657, 9785, 1024, 39, 7, 1, false⟩, ⟨9785, 9913, 1024, 39, 8, 1, false⟩,
   ⟨9913, 10041, 1024, 39, 8, 1, false⟩, ⟨10041, 10169, 1024, 39, 8, 1, false⟩,
   ⟨10169, 10297, 1024, 39, 9, 1, false⟩, ⟨10297, 10425, 1024, 38, 9, 1, false⟩,
   ⟨10425, 10553, 1024, 38, 10, 1, false⟩, ⟨10553, 10617, 1024, 38, 7, 1, false⟩,
   ⟨10617, 10681, 1024, 38, 8, 1, false⟩, ⟨10681, 10745, 1024, 38, 8, 1, false⟩,
   ⟨10745, 10809, 1024, 38, 8, 1, false⟩, ⟨10809, 10873, 1024, 38, 8, 1, false⟩,
   ⟨10873, 10937, 1024, 38, 9, 1, false⟩, ⟨10937, 11001, 1024, 38, 9, 1, false⟩,
   ⟨11001, 11065, 1024, 38, 9, 1, false⟩, ⟨11065, 11129, 1024, 38, 9, 1, false⟩,
   ⟨11129, 11193, 1024, 38, 9, 1, false⟩, ⟨11193, 11257, 1024, 38, 10, 1, false⟩,
   ⟨11257, 11321, 1024, 38, 11, 1, false⟩, ⟨11321, 11353, 1024, 37, 9, 1, false⟩,
   ⟨11353, 11385, 1024, 37, 9, 1, false⟩, ⟨11385, 11417, 1024, 37, 9, 1, false⟩]
def pcp006_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨11417, 11449, 1024, 37, 9, 1, false⟩, ⟨11449, 11481, 1024, 37, 9, 1, false⟩,
   ⟨11481, 11513, 1024, 37, 9, 1, false⟩, ⟨11513, 11577, 1024, 37, 11, 1, false⟩,
   ⟨11577, 11641, 1024, 37, 10, 1, false⟩, ⟨11641, 11705, 1024, 37, 9, 1, false⟩,
   ⟨11705, 11769, 1024, 37, 9, 1, false⟩, ⟨11769, 11833, 1024, 37, 9, 1, false⟩,
   ⟨11833, 11897, 1024, 37, 8, 1, false⟩, ⟨11897, 11961, 1024, 37, 8, 1, false⟩,
   ⟨11961, 12025, 1024, 37, 8, 1, false⟩, ⟨12025, 12089, 1024, 37, 7, 1, false⟩,
   ⟨12089, 12153, 1024, 37, 7, 1, false⟩, ⟨12153, 12281, 1024, 37, 10, 1, false⟩,
   ⟨12281, 12409, 1024, 37, 8, 1, false⟩, ⟨12409, 12537, 1024, 36, 8, 1, false⟩,
   ⟨12537, 12665, 1024, 36, 7, 1, false⟩, ⟨12665, 12793, 1024, 36, 7, 1, false⟩,
   ⟨12793, 12921, 1024, 36, 7, 1, false⟩, ⟨12921, 13049, 1024, 36, 7, 1, false⟩,
   ⟨13049, 13177, 1024, 36, 6, 1, false⟩, ⟨13177, 13305, 1024, 36, 6, 1, false⟩,
   ⟨13305, 13433, 1024, 36, 6, 1, false⟩, ⟨13433, 13689, 1024, 35, 9, 1, false⟩,
   ⟨13689, 13945, 1024, 35, 7, 1, false⟩, ⟨13945, 14201, 1024, 35, 7, 1, false⟩,
   ⟨14201, 14457, 1024, 35, 6, 1, false⟩, ⟨14457, 14713, 1024, 34, 6, 1, false⟩,
   ⟨14713, 14969, 1024, 34, 6, 1, false⟩, ⟨14969, 15225, 1024, 34, 5, 1, false⟩,
   ⟨15225, 15481, 1024, 34, 5, 1, false⟩, ⟨15481, 15737, 1024, 33, 5, 1, false⟩,
   ⟨15737, 15993, 1024, 33, 5, 1, false⟩, ⟨15993, 16249, 1024, 33, 5, 1, false⟩,
   ⟨16249, 16505, 1024, 33, 5, 1, false⟩, ⟨16505, 16761, 1024, 32, 5, 1, false⟩,
   ⟨16761, 17273, 1024, 32, 7, 1, false⟩, ⟨17273, 17785, 1024, 32, 6, 1, false⟩,
   ⟨17785, 18297, 1024, 31, 6, 1, false⟩, ⟨18297, 18809, 1024, 31, 5, 1, false⟩,
   ⟨18809, 19321, 1024, 30, 5, 1, false⟩, ⟨19321, 19833, 1024, 30, 5, 1, false⟩,
   ⟨19833, 20345, 1024, 29, 6, 0, false⟩, ⟨20345, 20857, 1024, 29, 5, 0, false⟩,
   ⟨20857, 21369, 1024, 28, 5, 0, false⟩, ⟨21369, 21881, 1024, 28, 5, 0, false⟩,
   ⟨21881, 22393, 1024, 27, 5, 0, false⟩, ⟨22393, 22905, 1024, 27, 5, 0, false⟩,
   ⟨22905, 23417, 1024, 26, 5, 0, false⟩, ⟨23417, 23929, 1024, 26, 5, 0, false⟩,
   ⟨23929, 24953, 1024, 25, 7, 1, false⟩, ⟨24953, 25977, 1024, 24, 8, 0, false⟩,
   ⟨25977, 27001, 1024, 23, 6, 0, false⟩, ⟨27001, 28025, 1024, 22, 5, 0, false⟩,
   ⟨28025, 29049, 1024, 21, 5, 0, false⟩, ⟨29049, 30073, 1024, 20, 5, 0, false⟩,
   ⟨30073, 31097, 1024, 19, 5, 0, false⟩, ⟨31097, 32121, 1024, 18, 5, 0, false⟩,
   ⟨32121, 33145, 1024, 17, 5, 0, false⟩, ⟨33145, 34169, 1024, 16, 5, 0, false⟩]
def pcp006_od4_s1_boxes_c2 : List OddFastBox :=
  [⟨34169, 35193, 1024, 15, 4, 0, false⟩, ⟨35193, 36217, 1024, 14, 4, 0, false⟩,
   ⟨36217, 37241, 1024, 13, 4, 0, false⟩, ⟨37241, 38265, 1024, 12, 4, 0, false⟩,
   ⟨38265, 39289, 1024, 11, 4, 0, false⟩, ⟨39289, 41337, 1024, 10, 7, 1, false⟩,
   ⟨41337, 43385, 1024, 8, 5, 0, false⟩, ⟨43385, 45433, 1024, 6, 5, 0, false⟩,
   ⟨90866, 94585, 2048, 4, 3, 0, false⟩, ⟨94585, 98304, 2048, 2, 2, 0, false⟩]
def pcp006_od4_s1_boxes : List OddFastBox :=
  pcp006_od4_s1_boxes_c0 ++ pcp006_od4_s1_boxes_c1 ++ pcp006_od4_s1_boxes_c2
private theorem pcp006_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 4 48 1 98304 2048
      11417 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 4 48 1 98304 2048
      6315 1024 (pcp006_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_59 <|
  hr
private theorem pcp006_od4_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 4 48 1 98304 2048
      34169 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 4 48 1 98304 2048
      11417 1024 (pcp006_od4_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_119 <|
  hr
private theorem pcp006_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 4 48 1 98304 2048
      34169 1024 pcp006_od4_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od4_s1_129 <|
  checkOddSegFast_nil (by decide)
theorem pcp006_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 4 48 1 98304 2048
      6315 1024 pcp006_od4_s1_boxes = true :=
  pcp006_od4_s1_ok_s0 <|
  pcp006_od4_s1_ok_s1 <|
  pcp006_od4_s1_ok_last

theorem pcp006_od4_s1 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 4
        6315 1024 98304 2048) :=
  pcp006_oddSeg 4 6315 1024 (by decide) 98304 2048 (by decide)
    pcp006_od4_s1_boxes rfl pcp006_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
