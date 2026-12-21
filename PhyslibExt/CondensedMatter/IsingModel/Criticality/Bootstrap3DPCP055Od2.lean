/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP055Core

/-!
# Parent Odd Continuum Chunk 2 for `[129/250,517/1000]x[961/800,969/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp055_od2_s0_0 :
    pcp055_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp055_od2_s0_1 :
    pcp055_odBoxOk 2
      ⟨49, 50, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp055_od2_s0_2 :
    pcp055_odBoxOk 2
      ⟨100, 101, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp055_od2_s0_3 :
    pcp055_odBoxOk 2
      ⟨101, 102, 32, 45, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp055_od2_s0_4 :
    pcp055_odBoxOk 2
      ⟨408, 409, 128, 45, 16, 4, true⟩ = true := by
  decide +kernel
def pcp055_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 11, 1, true⟩, ⟨49, 50, 16, 45, 13, 1, true⟩, ⟨100, 101, 32, 45, 12, 1, true⟩,
   ⟨101, 102, 32, 45, 14, 4, true⟩, ⟨408, 409, 128, 45, 16, 4, true⟩]
theorem pcp055_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp055_pPos pcp055_pNeg pcp055_pPosCol pcp055_pNegCol
      2064 2068 4805 4845 4000 2 48 1 409 128 48 16 pcp055_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp055_od2_s0 :
    OnRect 2064 2068 4805 4845 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp055_alpha 48 1 2
        48 16 409 128) :=
  pcp055_oddSeg 2 48 16 (by decide) 409 128 (by decide)
    pcp055_od2_s0_boxes rfl pcp055_od2_s0_ok

theorem pcp055_od2_s1_0 :
    pcp055_odBoxOk 2
      ⟨493, 495, 128, 45, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s1_1 :
    pcp055_odBoxOk 2
      ⟨495, 497, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s1_2 :
    pcp055_odBoxOk 2
      ⟨497, 499, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s1_3 :
    pcp055_odBoxOk 2
      ⟨499, 503, 128, 45, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s1_4 :
    pcp055_odBoxOk 2
      ⟨503, 507, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s1_5 :
    pcp055_odBoxOk 2
      ⟨507, 511, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s1_6 :
    pcp055_odBoxOk 2
      ⟨511, 515, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s1_7 :
    pcp055_odBoxOk 2
      ⟨515, 519, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s1_8 :
    pcp055_odBoxOk 2
      ⟨519, 523, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s1_9 :
    pcp055_odBoxOk 2
      ⟨523, 527, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s1_10 :
    pcp055_odBoxOk 2
      ⟨527, 531, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s1_11 :
    pcp055_odBoxOk 2
      ⟨531, 535, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s1_12 :
    pcp055_odBoxOk 2
      ⟨535, 539, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s1_13 :
    pcp055_odBoxOk 2
      ⟨539, 543, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s1_14 :
    pcp055_odBoxOk 2
      ⟨543, 547, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s1_15 :
    pcp055_odBoxOk 2
      ⟨547, 551, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s1_16 :
    pcp055_odBoxOk 2
      ⟨551, 555, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s1_17 :
    pcp055_odBoxOk 2
      ⟨555, 559, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s1_18 :
    pcp055_odBoxOk 2
      ⟨559, 561, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s1_19 :
    pcp055_odBoxOk 2
      ⟨561, 563, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s1_20 :
    pcp055_odBoxOk 2
      ⟨563, 565, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s1_21 :
    pcp055_odBoxOk 2
      ⟨565, 567, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s1_22 :
    pcp055_odBoxOk 2
      ⟨567, 569, 128, 44, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s1_23 :
    pcp055_odBoxOk 2
      ⟨569, 570, 128, 44, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s1_24 :
    pcp055_odBoxOk 2
      ⟨1140, 1141, 256, 50, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s1_25 :
    pcp055_odBoxOk 2
      ⟨2282, 2283, 512, 50, 17, 2, false⟩ = true := by
  decide +kernel
def pcp055_od2_s1_boxes : List OddFastBox :=
  [⟨493, 495, 128, 45, 15, 2, false⟩, ⟨495, 497, 128, 45, 14, 1, false⟩,
   ⟨497, 499, 128, 45, 13, 1, false⟩, ⟨499, 503, 128, 45, 15, 2, false⟩,
   ⟨503, 507, 128, 45, 14, 1, false⟩, ⟨507, 511, 128, 45, 13, 1, false⟩,
   ⟨511, 515, 128, 45, 13, 1, false⟩, ⟨515, 519, 128, 44, 13, 1, false⟩,
   ⟨519, 523, 128, 44, 12, 1, false⟩, ⟨523, 527, 128, 44, 12, 1, false⟩,
   ⟨527, 531, 128, 44, 12, 1, false⟩, ⟨531, 535, 128, 44, 12, 1, false⟩,
   ⟨535, 539, 128, 44, 12, 1, false⟩, ⟨539, 543, 128, 44, 12, 1, false⟩,
   ⟨543, 547, 128, 44, 13, 1, false⟩, ⟨547, 551, 128, 44, 13, 1, false⟩,
   ⟨551, 555, 128, 44, 13, 1, false⟩, ⟨555, 559, 128, 44, 14, 1, false⟩,
   ⟨559, 561, 128, 44, 13, 1, false⟩, ⟨561, 563, 128, 44, 13, 1, false⟩,
   ⟨563, 565, 128, 44, 13, 1, false⟩, ⟨565, 567, 128, 44, 14, 1, false⟩,
   ⟨567, 569, 128, 44, 16, 2, false⟩, ⟨569, 570, 128, 44, 15, 2, false⟩,
   ⟨1140, 1141, 256, 50, 16, 2, false⟩, ⟨2282, 2283, 512, 50, 17, 2, false⟩]
theorem pcp055_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp055_pPos pcp055_pNeg pcp055_pPosCol pcp055_pNegCol
      2064 2068 4805 4845 4000 2 48 1 2283 512 493 128 pcp055_od2_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s1_25 <|
  checkOddSegFast_nil (by decide)

theorem pcp055_od2_s1 :
    OnRect 2064 2068 4805 4845 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp055_alpha 48 1 2
        493 128 2283 512) :=
  pcp055_oddSeg 2 493 128 (by decide) 2283 512 (by decide)
    pcp055_od2_s1_boxes rfl pcp055_od2_s1_ok

theorem pcp055_od2_s2_0 :
    pcp055_odBoxOk 2
      ⟨2451, 2453, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_1 :
    pcp055_odBoxOk 2
      ⟨2453, 2457, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_2 :
    pcp055_odBoxOk 2
      ⟨2457, 2465, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_3 :
    pcp055_odBoxOk 2
      ⟨2465, 2481, 512, 44, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_4 :
    pcp055_odBoxOk 2
      ⟨2481, 2497, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_5 :
    pcp055_odBoxOk 2
      ⟨2497, 2513, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_6 :
    pcp055_odBoxOk 2
      ⟨2513, 2529, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_7 :
    pcp055_odBoxOk 2
      ⟨2529, 2545, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_8 :
    pcp055_odBoxOk 2
      ⟨2545, 2577, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_9 :
    pcp055_odBoxOk 2
      ⟨2577, 2609, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_10 :
    pcp055_odBoxOk 2
      ⟨2609, 2641, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_11 :
    pcp055_odBoxOk 2
      ⟨2641, 2673, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_12 :
    pcp055_odBoxOk 2
      ⟨2673, 2705, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_13 :
    pcp055_odBoxOk 2
      ⟨2705, 2737, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_14 :
    pcp055_odBoxOk 2
      ⟨2737, 2769, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_15 :
    pcp055_odBoxOk 2
      ⟨2769, 2833, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_16 :
    pcp055_odBoxOk 2
      ⟨2833, 2897, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_17 :
    pcp055_odBoxOk 2
      ⟨2897, 2961, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_18 :
    pcp055_odBoxOk 2
      ⟨2961, 3025, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_19 :
    pcp055_odBoxOk 2
      ⟨3025, 3089, 512, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_20 :
    pcp055_odBoxOk 2
      ⟨3089, 3153, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_21 :
    pcp055_odBoxOk 2
      ⟨3153, 3217, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_22 :
    pcp055_odBoxOk 2
      ⟨3217, 3281, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_23 :
    pcp055_odBoxOk 2
      ⟨3281, 3409, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_24 :
    pcp055_odBoxOk 2
      ⟨3409, 3537, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_25 :
    pcp055_odBoxOk 2
      ⟨3537, 3665, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_26 :
    pcp055_odBoxOk 2
      ⟨3665, 3793, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_27 :
    pcp055_odBoxOk 2
      ⟨3793, 3921, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_28 :
    pcp055_odBoxOk 2
      ⟨3921, 4049, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_29 :
    pcp055_odBoxOk 2
      ⟨4049, 4177, 512, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_30 :
    pcp055_odBoxOk 2
      ⟨4177, 4305, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_31 :
    pcp055_odBoxOk 2
      ⟨4305, 4433, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_32 :
    pcp055_odBoxOk 2
      ⟨4433, 4689, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_33 :
    pcp055_odBoxOk 2
      ⟨4689, 4945, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_34 :
    pcp055_odBoxOk 2
      ⟨4945, 5201, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_35 :
    pcp055_odBoxOk 2
      ⟨5201, 5457, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_36 :
    pcp055_odBoxOk 2
      ⟨5457, 5713, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_37 :
    pcp055_odBoxOk 2
      ⟨5713, 5969, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_38 :
    pcp055_odBoxOk 2
      ⟨5969, 6225, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_39 :
    pcp055_odBoxOk 2
      ⟨6225, 6481, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_40 :
    pcp055_odBoxOk 2
      ⟨6481, 6993, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_41 :
    pcp055_odBoxOk 2
      ⟨6993, 7505, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_42 :
    pcp055_odBoxOk 2
      ⟨7505, 8017, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_43 :
    pcp055_odBoxOk 2
      ⟨8017, 8529, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_44 :
    pcp055_odBoxOk 2
      ⟨8529, 9041, 512, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_45 :
    pcp055_odBoxOk 2
      ⟨9041, 9553, 512, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_46 :
    pcp055_odBoxOk 2
      ⟨9553, 10065, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_47 :
    pcp055_odBoxOk 2
      ⟨10065, 10577, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_48 :
    pcp055_odBoxOk 2
      ⟨10577, 11601, 512, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_49 :
    pcp055_odBoxOk 2
      ⟨11601, 12625, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_50 :
    pcp055_odBoxOk 2
      ⟨12625, 13649, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_51 :
    pcp055_odBoxOk 2
      ⟨13649, 14673, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_52 :
    pcp055_odBoxOk 2
      ⟨14673, 15697, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_53 :
    pcp055_odBoxOk 2
      ⟨15697, 16721, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_54 :
    pcp055_odBoxOk 2
      ⟨16721, 17745, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_55 :
    pcp055_odBoxOk 2
      ⟨17745, 19793, 512, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_56 :
    pcp055_odBoxOk 2
      ⟨19793, 21841, 512, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_57 :
    pcp055_odBoxOk 2
      ⟨21841, 23889, 512, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od2_s2_58 :
    pcp055_odBoxOk 2
      ⟨23889, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp055_od2_s2_boxes : List OddFastBox :=
  [⟨2451, 2453, 512, 50, 14, 1, false⟩, ⟨2453, 2457, 512, 44, 13, 1, false⟩,
   ⟨2457, 2465, 512, 44, 13, 1, false⟩, ⟨2465, 2481, 512, 44, 14, 2, false⟩,
   ⟨2481, 2497, 512, 44, 13, 1, false⟩, ⟨2497, 2513, 512, 44, 12, 1, false⟩,
   ⟨2513, 2529, 512, 44, 11, 1, false⟩, ⟨2529, 2545, 512, 44, 11, 1, false⟩,
   ⟨2545, 2577, 512, 44, 13, 1, false⟩, ⟨2577, 2609, 512, 43, 11, 1, false⟩,
   ⟨2609, 2641, 512, 43, 11, 1, false⟩, ⟨2641, 2673, 512, 43, 10, 1, false⟩,
   ⟨2673, 2705, 512, 43, 10, 1, false⟩, ⟨2705, 2737, 512, 43, 9, 1, false⟩,
   ⟨2737, 2769, 512, 43, 9, 1, false⟩, ⟨2769, 2833, 512, 43, 11, 1, false⟩,
   ⟨2833, 2897, 512, 43, 10, 1, false⟩, ⟨2897, 2961, 512, 43, 9, 1, false⟩,
   ⟨2961, 3025, 512, 43, 9, 1, false⟩, ⟨3025, 3089, 512, 43, 8, 1, false⟩,
   ⟨3089, 3153, 512, 42, 8, 1, false⟩, ⟨3153, 3217, 512, 42, 7, 1, false⟩,
   ⟨3217, 3281, 512, 42, 7, 1, false⟩, ⟨3281, 3409, 512, 42, 9, 1, false⟩,
   ⟨3409, 3537, 512, 42, 8, 1, false⟩, ⟨3537, 3665, 512, 42, 7, 1, false⟩,
   ⟨3665, 3793, 512, 41, 7, 1, false⟩, ⟨3793, 3921, 512, 41, 7, 1, false⟩,
   ⟨3921, 4049, 512, 41, 7, 1, false⟩, ⟨4049, 4177, 512, 41, 6, 1, false⟩,
   ⟨4177, 4305, 512, 40, 6, 1, false⟩, ⟨4305, 4433, 512, 40, 6, 1, false⟩,
   ⟨4433, 4689, 512, 40, 8, 1, false⟩, ⟨4689, 4945, 512, 39, 7, 1, false⟩,
   ⟨4945, 5201, 512, 39, 7, 1, false⟩, ⟨5201, 5457, 512, 38, 6, 1, false⟩,
   ⟨5457, 5713, 512, 38, 6, 1, false⟩, ⟨5713, 5969, 512, 37, 5, 1, false⟩,
   ⟨5969, 6225, 512, 37, 5, 1, false⟩, ⟨6225, 6481, 512, 36, 5, 1, false⟩,
   ⟨6481, 6993, 512, 36, 8, 1, false⟩, ⟨6993, 7505, 512, 35, 6, 1, false⟩,
   ⟨7505, 8017, 512, 34, 6, 1, false⟩, ⟨8017, 8529, 512, 33, 5, 1, false⟩,
   ⟨8529, 9041, 512, 32, 6, 0, false⟩, ⟨9041, 9553, 512, 31, 6, 0, false⟩,
   ⟨9553, 10065, 512, 30, 5, 0, false⟩, ⟨10065, 10577, 512, 29, 5, 0, false⟩,
   ⟨10577, 11601, 512, 28, 6, 1, false⟩, ⟨11601, 12625, 512, 26, 6, 0, false⟩,
   ⟨12625, 13649, 512, 24, 5, 0, false⟩, ⟨13649, 14673, 512, 22, 5, 0, false⟩,
   ⟨14673, 15697, 512, 20, 5, 0, false⟩, ⟨15697, 16721, 512, 18, 5, 0, false⟩,
   ⟨16721, 17745, 512, 16, 4, 0, false⟩, ⟨17745, 19793, 512, 14, 7, 0, false⟩,
   ⟨19793, 21841, 512, 10, 6, 0, false⟩, ⟨21841, 23889, 512, 6, 5, 0, false⟩,
   ⟨23889, 24576, 512, 2, 2, 0, false⟩]
theorem pcp055_od2_s2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp055_pPos pcp055_pNeg pcp055_pPosCol pcp055_pNegCol
      2064 2068 4805 4845 4000 2 48 1 24576 512 2451 512 pcp055_od2_s2_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od2_s2_58 <|
  checkOddSegFast_nil (by decide)

theorem pcp055_od2_s2 :
    OnRect 2064 2068 4805 4845 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp055_alpha 48 1 2
        2451 512 24576 512) :=
  pcp055_oddSeg 2 2451 512 (by decide) 24576 512 (by decide)
    pcp055_od2_s2_boxes rfl pcp055_od2_s2_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
