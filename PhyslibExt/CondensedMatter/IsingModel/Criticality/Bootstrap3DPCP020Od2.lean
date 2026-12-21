/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP020Core

/-!
# Parent Odd Continuum Chunk 2 for `[103/200,517/1000]x[127/100,32/25]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp020_od2_s0_0 :
    pcp020_odBoxOk 2
      ⟨48, 49, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od2_s0_1 :
    pcp020_odBoxOk 2
      ⟨49, 50, 16, 45, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od2_s0_2 :
    pcp020_odBoxOk 2
      ⟨100, 101, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od2_s0_3 :
    pcp020_odBoxOk 2
      ⟨202, 203, 64, 45, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od2_s0_4 :
    pcp020_odBoxOk 2
      ⟨812, 813, 256, 51, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp020_od2_s0_5 :
    pcp020_odBoxOk 2
      ⟨1626, 1627, 512, 51, 15, 4, true⟩ = true := by
  decide +kernel
def pcp020_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 12, 1, true⟩, ⟨49, 50, 16, 45, 16, 1, true⟩, ⟨100, 101, 32, 45, 13, 1, true⟩,
   ⟨202, 203, 64, 45, 16, 1, true⟩, ⟨812, 813, 256, 51, 13, 4, true⟩,
   ⟨1626, 1627, 512, 51, 15, 4, true⟩]
theorem pcp020_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp020_pPos pcp020_pNeg pcp020_pPosCol pcp020_pNegCol
      515 517 1270 1280 1000 2 48 1 1627 512 48 16 pcp020_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp020_od2_s0 :
    OnRect 515 517 1270 1280 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp020_alpha 48 1 2
        48 16 1627 512) :=
  pcp020_oddSeg 2 48 16 (by decide) 1627 512 (by decide)
    pcp020_od2_s0_boxes rfl pcp020_od2_s0_ok

theorem pcp020_od2_s1_0 :
    pcp020_odBoxOk 2
      ⟨2691, 2693, 512, 49, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_1 :
    pcp020_odBoxOk 2
      ⟨2693, 2697, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_2 :
    pcp020_odBoxOk 2
      ⟨2697, 2705, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_3 :
    pcp020_odBoxOk 2
      ⟨2705, 2721, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_4 :
    pcp020_odBoxOk 2
      ⟨2721, 2737, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_5 :
    pcp020_odBoxOk 2
      ⟨2737, 2769, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_6 :
    pcp020_odBoxOk 2
      ⟨2769, 2801, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_7 :
    pcp020_odBoxOk 2
      ⟨2801, 2833, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_8 :
    pcp020_odBoxOk 2
      ⟨2833, 2865, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_9 :
    pcp020_odBoxOk 2
      ⟨2865, 2897, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_10 :
    pcp020_odBoxOk 2
      ⟨2897, 2961, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_11 :
    pcp020_odBoxOk 2
      ⟨2961, 3025, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_12 :
    pcp020_odBoxOk 2
      ⟨3025, 3089, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_13 :
    pcp020_odBoxOk 2
      ⟨3089, 3153, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_14 :
    pcp020_odBoxOk 2
      ⟨3153, 3217, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_15 :
    pcp020_odBoxOk 2
      ⟨3217, 3281, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_16 :
    pcp020_odBoxOk 2
      ⟨3281, 3345, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_17 :
    pcp020_odBoxOk 2
      ⟨3345, 3473, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_18 :
    pcp020_odBoxOk 2
      ⟨3473, 3601, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_19 :
    pcp020_odBoxOk 2
      ⟨3601, 3729, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_20 :
    pcp020_odBoxOk 2
      ⟨3729, 3857, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_21 :
    pcp020_odBoxOk 2
      ⟨3857, 3985, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_22 :
    pcp020_odBoxOk 2
      ⟨3985, 4113, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_23 :
    pcp020_odBoxOk 2
      ⟨4113, 4241, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_24 :
    pcp020_odBoxOk 2
      ⟨4241, 4369, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_25 :
    pcp020_odBoxOk 2
      ⟨4369, 4497, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_26 :
    pcp020_odBoxOk 2
      ⟨4497, 4753, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_27 :
    pcp020_odBoxOk 2
      ⟨4753, 5009, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_28 :
    pcp020_odBoxOk 2
      ⟨5009, 5265, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_29 :
    pcp020_odBoxOk 2
      ⟨5265, 5521, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_30 :
    pcp020_odBoxOk 2
      ⟨5521, 5777, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_31 :
    pcp020_odBoxOk 2
      ⟨5777, 6033, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_32 :
    pcp020_odBoxOk 2
      ⟨6033, 6289, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_33 :
    pcp020_odBoxOk 2
      ⟨6289, 6545, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_34 :
    pcp020_odBoxOk 2
      ⟨6545, 7057, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_35 :
    pcp020_odBoxOk 2
      ⟨7057, 7569, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_36 :
    pcp020_odBoxOk 2
      ⟨7569, 8081, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_37 :
    pcp020_odBoxOk 2
      ⟨8081, 8593, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_38 :
    pcp020_odBoxOk 2
      ⟨8593, 9105, 512, 32, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_39 :
    pcp020_odBoxOk 2
      ⟨9105, 9617, 512, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_40 :
    pcp020_odBoxOk 2
      ⟨9617, 10129, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_41 :
    pcp020_odBoxOk 2
      ⟨10129, 10641, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_42 :
    pcp020_odBoxOk 2
      ⟨10641, 11665, 512, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_43 :
    pcp020_odBoxOk 2
      ⟨11665, 12689, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_44 :
    pcp020_odBoxOk 2
      ⟨12689, 13713, 512, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_45 :
    pcp020_odBoxOk 2
      ⟨13713, 14737, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_46 :
    pcp020_odBoxOk 2
      ⟨14737, 15761, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_47 :
    pcp020_odBoxOk 2
      ⟨15761, 16785, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_48 :
    pcp020_odBoxOk 2
      ⟨16785, 17809, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_49 :
    pcp020_odBoxOk 2
      ⟨17809, 19857, 512, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_50 :
    pcp020_odBoxOk 2
      ⟨19857, 21905, 512, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_51 :
    pcp020_odBoxOk 2
      ⟨21905, 23953, 512, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od2_s1_52 :
    pcp020_odBoxOk 2
      ⟨23953, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp020_od2_s1_boxes : List OddFastBox :=
  [⟨2691, 2693, 512, 49, 14, 2, false⟩, ⟨2693, 2697, 512, 43, 13, 1, false⟩,
   ⟨2697, 2705, 512, 43, 13, 1, false⟩, ⟨2705, 2721, 512, 43, 12, 1, false⟩,
   ⟨2721, 2737, 512, 43, 11, 1, false⟩, ⟨2737, 2769, 512, 43, 12, 1, false⟩,
   ⟨2769, 2801, 512, 43, 11, 1, false⟩, ⟨2801, 2833, 512, 43, 10, 1, false⟩,
   ⟨2833, 2865, 512, 43, 9, 1, false⟩, ⟨2865, 2897, 512, 43, 9, 1, false⟩,
   ⟨2897, 2961, 512, 43, 11, 1, false⟩, ⟨2961, 3025, 512, 43, 10, 1, false⟩,
   ⟨3025, 3089, 512, 43, 9, 1, false⟩, ⟨3089, 3153, 512, 42, 9, 1, false⟩,
   ⟨3153, 3217, 512, 42, 8, 1, false⟩, ⟨3217, 3281, 512, 42, 8, 1, false⟩,
   ⟨3281, 3345, 512, 42, 7, 1, false⟩, ⟨3345, 3473, 512, 42, 10, 1, false⟩,
   ⟨3473, 3601, 512, 42, 8, 1, false⟩, ⟨3601, 3729, 512, 41, 8, 1, false⟩,
   ⟨3729, 3857, 512, 41, 7, 1, false⟩, ⟨3857, 3985, 512, 41, 7, 1, false⟩,
   ⟨3985, 4113, 512, 41, 7, 1, false⟩, ⟨4113, 4241, 512, 40, 6, 1, false⟩,
   ⟨4241, 4369, 512, 40, 6, 1, false⟩, ⟨4369, 4497, 512, 40, 6, 1, false⟩,
   ⟨4497, 4753, 512, 40, 8, 1, false⟩, ⟨4753, 5009, 512, 39, 7, 1, false⟩,
   ⟨5009, 5265, 512, 39, 7, 1, false⟩, ⟨5265, 5521, 512, 38, 6, 1, false⟩,
   ⟨5521, 5777, 512, 38, 6, 1, false⟩, ⟨5777, 6033, 512, 37, 5, 1, false⟩,
   ⟨6033, 6289, 512, 37, 5, 1, false⟩, ⟨6289, 6545, 512, 36, 5, 1, false⟩,
   ⟨6545, 7057, 512, 36, 8, 1, false⟩, ⟨7057, 7569, 512, 35, 6, 1, false⟩,
   ⟨7569, 8081, 512, 34, 6, 1, false⟩, ⟨8081, 8593, 512, 33, 5, 1, false⟩,
   ⟨8593, 9105, 512, 32, 7, 0, false⟩, ⟨9105, 9617, 512, 31, 6, 0, false⟩,
   ⟨9617, 10129, 512, 30, 5, 0, false⟩, ⟨10129, 10641, 512, 29, 5, 0, false⟩,
   ⟨10641, 11665, 512, 28, 6, 1, false⟩, ⟨11665, 12689, 512, 26, 6, 0, false⟩,
   ⟨12689, 13713, 512, 24, 6, 0, false⟩, ⟨13713, 14737, 512, 22, 5, 0, false⟩,
   ⟨14737, 15761, 512, 20, 5, 0, false⟩, ⟨15761, 16785, 512, 18, 5, 0, false⟩,
   ⟨16785, 17809, 512, 16, 4, 0, false⟩, ⟨17809, 19857, 512, 14, 7, 0, false⟩,
   ⟨19857, 21905, 512, 10, 6, 0, false⟩, ⟨21905, 23953, 512, 6, 5, 0, false⟩,
   ⟨23953, 24576, 512, 2, 2, 0, false⟩]
theorem pcp020_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp020_pPos pcp020_pNeg pcp020_pPosCol pcp020_pNegCol
      515 517 1270 1280 1000 2 48 1 24576 512 2691 512 pcp020_od2_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od2_s1_52 <|
  checkOddSegFast_nil (by decide)

theorem pcp020_od2_s1 :
    OnRect 515 517 1270 1280 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp020_alpha 48 1 2
        2691 512 24576 512) :=
  pcp020_oddSeg 2 2691 512 (by decide) 24576 512 (by decide)
    pcp020_od2_s1_boxes rfl pcp020_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
