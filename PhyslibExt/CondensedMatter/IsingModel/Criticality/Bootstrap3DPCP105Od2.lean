/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP105Core

/-!
# Parent Odd Continuum Chunk 2 for `[103/200,517/1000]x[123/100,31/25]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp105_od2_s0_0 :
    pcp105_odBoxOk 2
      ⟨48, 49, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp105_od2_s0_1 :
    pcp105_odBoxOk 2
      ⟨49, 50, 16, 45, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp105_od2_s0_2 :
    pcp105_odBoxOk 2
      ⟨100, 101, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp105_od2_s0_3 :
    pcp105_odBoxOk 2
      ⟨202, 203, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp105_od2_s0_4 :
    pcp105_odBoxOk 2
      ⟨812, 813, 256, 51, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp105_od2_s0_5 :
    pcp105_odBoxOk 2
      ⟨1626, 1627, 512, 51, 15, 4, true⟩ = true := by
  decide +kernel
def pcp105_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 12, 1, true⟩, ⟨49, 50, 16, 45, 16, 1, true⟩, ⟨100, 101, 32, 45, 13, 1, true⟩,
   ⟨202, 203, 64, 45, 15, 1, true⟩, ⟨812, 813, 256, 51, 13, 4, true⟩,
   ⟨1626, 1627, 512, 51, 15, 4, true⟩]
theorem pcp105_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp105_pPos pcp105_pNeg pcp105_pPosCol pcp105_pNegCol
      515 517 1230 1240 1000 2 48 1 1627 512 48 16 pcp105_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp105_od2_s0 :
    OnRect 515 517 1230 1240 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp105_alpha 48 1 2
        48 16 1627 512) :=
  pcp105_oddSeg 2 48 16 (by decide) 1627 512 (by decide)
    pcp105_od2_s0_boxes rfl pcp105_od2_s0_ok

theorem pcp105_od2_s1_0 :
    pcp105_odBoxOk 2
      ⟨2595, 2597, 512, 49, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_1 :
    pcp105_odBoxOk 2
      ⟨2597, 2601, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_2 :
    pcp105_odBoxOk 2
      ⟨2601, 2609, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_3 :
    pcp105_odBoxOk 2
      ⟨2609, 2625, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_4 :
    pcp105_odBoxOk 2
      ⟨2625, 2641, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_5 :
    pcp105_odBoxOk 2
      ⟨2641, 2673, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_6 :
    pcp105_odBoxOk 2
      ⟨2673, 2705, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_7 :
    pcp105_odBoxOk 2
      ⟨2705, 2737, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_8 :
    pcp105_odBoxOk 2
      ⟨2737, 2769, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_9 :
    pcp105_odBoxOk 2
      ⟨2769, 2801, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_10 :
    pcp105_odBoxOk 2
      ⟨2801, 2833, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_11 :
    pcp105_odBoxOk 2
      ⟨2833, 2897, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_12 :
    pcp105_odBoxOk 2
      ⟨2897, 2961, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_13 :
    pcp105_odBoxOk 2
      ⟨2961, 3025, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_14 :
    pcp105_odBoxOk 2
      ⟨3025, 3089, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_15 :
    pcp105_odBoxOk 2
      ⟨3089, 3153, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_16 :
    pcp105_odBoxOk 2
      ⟨3153, 3217, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_17 :
    pcp105_odBoxOk 2
      ⟨3217, 3281, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_18 :
    pcp105_odBoxOk 2
      ⟨3281, 3409, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_19 :
    pcp105_odBoxOk 2
      ⟨3409, 3537, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_20 :
    pcp105_odBoxOk 2
      ⟨3537, 3665, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_21 :
    pcp105_odBoxOk 2
      ⟨3665, 3793, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_22 :
    pcp105_odBoxOk 2
      ⟨3793, 3921, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_23 :
    pcp105_odBoxOk 2
      ⟨3921, 4049, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_24 :
    pcp105_odBoxOk 2
      ⟨4049, 4177, 512, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_25 :
    pcp105_odBoxOk 2
      ⟨4177, 4305, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_26 :
    pcp105_odBoxOk 2
      ⟨4305, 4433, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_27 :
    pcp105_odBoxOk 2
      ⟨4433, 4689, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_28 :
    pcp105_odBoxOk 2
      ⟨4689, 4945, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_29 :
    pcp105_odBoxOk 2
      ⟨4945, 5201, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_30 :
    pcp105_odBoxOk 2
      ⟨5201, 5457, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_31 :
    pcp105_odBoxOk 2
      ⟨5457, 5713, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_32 :
    pcp105_odBoxOk 2
      ⟨5713, 5969, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_33 :
    pcp105_odBoxOk 2
      ⟨5969, 6225, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_34 :
    pcp105_odBoxOk 2
      ⟨6225, 6481, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_35 :
    pcp105_odBoxOk 2
      ⟨6481, 6993, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_36 :
    pcp105_odBoxOk 2
      ⟨6993, 7505, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_37 :
    pcp105_odBoxOk 2
      ⟨7505, 8017, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_38 :
    pcp105_odBoxOk 2
      ⟨8017, 8529, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_39 :
    pcp105_odBoxOk 2
      ⟨8529, 9041, 512, 32, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_40 :
    pcp105_odBoxOk 2
      ⟨9041, 9553, 512, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_41 :
    pcp105_odBoxOk 2
      ⟨9553, 10065, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_42 :
    pcp105_odBoxOk 2
      ⟨10065, 10577, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_43 :
    pcp105_odBoxOk 2
      ⟨10577, 11601, 512, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_44 :
    pcp105_odBoxOk 2
      ⟨11601, 12625, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_45 :
    pcp105_odBoxOk 2
      ⟨12625, 13649, 512, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_46 :
    pcp105_odBoxOk 2
      ⟨13649, 14673, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_47 :
    pcp105_odBoxOk 2
      ⟨14673, 15697, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_48 :
    pcp105_odBoxOk 2
      ⟨15697, 16721, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_49 :
    pcp105_odBoxOk 2
      ⟨16721, 17745, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_50 :
    pcp105_odBoxOk 2
      ⟨17745, 19793, 512, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_51 :
    pcp105_odBoxOk 2
      ⟨19793, 21841, 512, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_52 :
    pcp105_odBoxOk 2
      ⟨21841, 23889, 512, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od2_s1_53 :
    pcp105_odBoxOk 2
      ⟨23889, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp105_od2_s1_boxes : List OddFastBox :=
  [⟨2595, 2597, 512, 49, 13, 1, false⟩, ⟨2597, 2601, 512, 43, 13, 1, false⟩,
   ⟨2601, 2609, 512, 43, 12, 1, false⟩, ⟨2609, 2625, 512, 43, 12, 1, false⟩,
   ⟨2625, 2641, 512, 43, 11, 1, false⟩, ⟨2641, 2673, 512, 43, 13, 1, false⟩,
   ⟨2673, 2705, 512, 43, 11, 1, false⟩, ⟨2705, 2737, 512, 43, 10, 1, false⟩,
   ⟨2737, 2769, 512, 43, 10, 1, false⟩, ⟨2769, 2801, 512, 43, 9, 1, false⟩,
   ⟨2801, 2833, 512, 43, 9, 1, false⟩, ⟨2833, 2897, 512, 43, 11, 1, false⟩,
   ⟨2897, 2961, 512, 43, 9, 1, false⟩, ⟨2961, 3025, 512, 43, 9, 1, false⟩,
   ⟨3025, 3089, 512, 43, 9, 1, false⟩, ⟨3089, 3153, 512, 42, 8, 1, false⟩,
   ⟨3153, 3217, 512, 42, 8, 1, false⟩, ⟨3217, 3281, 512, 42, 7, 1, false⟩,
   ⟨3281, 3409, 512, 42, 10, 1, false⟩, ⟨3409, 3537, 512, 42, 8, 1, false⟩,
   ⟨3537, 3665, 512, 42, 8, 1, false⟩, ⟨3665, 3793, 512, 41, 7, 1, false⟩,
   ⟨3793, 3921, 512, 41, 7, 1, false⟩, ⟨3921, 4049, 512, 41, 7, 1, false⟩,
   ⟨4049, 4177, 512, 41, 6, 1, false⟩, ⟨4177, 4305, 512, 40, 6, 1, false⟩,
   ⟨4305, 4433, 512, 40, 6, 1, false⟩, ⟨4433, 4689, 512, 40, 8, 1, false⟩,
   ⟨4689, 4945, 512, 39, 7, 1, false⟩, ⟨4945, 5201, 512, 39, 7, 1, false⟩,
   ⟨5201, 5457, 512, 38, 6, 1, false⟩, ⟨5457, 5713, 512, 38, 6, 1, false⟩,
   ⟨5713, 5969, 512, 37, 5, 1, false⟩, ⟨5969, 6225, 512, 37, 5, 1, false⟩,
   ⟨6225, 6481, 512, 36, 5, 1, false⟩, ⟨6481, 6993, 512, 36, 8, 1, false⟩,
   ⟨6993, 7505, 512, 35, 6, 1, false⟩, ⟨7505, 8017, 512, 34, 6, 1, false⟩,
   ⟨8017, 8529, 512, 33, 5, 1, false⟩, ⟨8529, 9041, 512, 32, 7, 0, false⟩,
   ⟨9041, 9553, 512, 31, 6, 0, false⟩, ⟨9553, 10065, 512, 30, 5, 0, false⟩,
   ⟨10065, 10577, 512, 29, 5, 0, false⟩, ⟨10577, 11601, 512, 28, 6, 1, false⟩,
   ⟨11601, 12625, 512, 26, 6, 0, false⟩, ⟨12625, 13649, 512, 24, 6, 0, false⟩,
   ⟨13649, 14673, 512, 22, 5, 0, false⟩, ⟨14673, 15697, 512, 20, 5, 0, false⟩,
   ⟨15697, 16721, 512, 18, 5, 0, false⟩, ⟨16721, 17745, 512, 16, 4, 0, false⟩,
   ⟨17745, 19793, 512, 14, 7, 0, false⟩, ⟨19793, 21841, 512, 10, 6, 0, false⟩,
   ⟨21841, 23889, 512, 6, 5, 0, false⟩, ⟨23889, 24576, 512, 2, 2, 0, false⟩]
theorem pcp105_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp105_pPos pcp105_pNeg pcp105_pPosCol pcp105_pNegCol
      515 517 1230 1240 1000 2 48 1 24576 512 2595 512 pcp105_od2_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od2_s1_53 <|
  checkOddSegFast_nil (by decide)

theorem pcp105_od2_s1 :
    OnRect 515 517 1230 1240 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp105_alpha 48 1 2
        2595 512 24576 512) :=
  pcp105_oddSeg 2 2595 512 (by decide) 24576 512 (by decide)
    pcp105_od2_s1_boxes rfl pcp105_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
