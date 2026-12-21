/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP057Core

/-!
# Parent Odd Continuum Chunk 2 for `[103/200,517/1000]x[31/25,5/4]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp057_od2_s0_0 :
    pcp057_odBoxOk 2
      ⟨48, 49, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp057_od2_s0_1 :
    pcp057_odBoxOk 2
      ⟨49, 50, 16, 45, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp057_od2_s0_2 :
    pcp057_odBoxOk 2
      ⟨100, 101, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp057_od2_s0_3 :
    pcp057_odBoxOk 2
      ⟨202, 203, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp057_od2_s0_4 :
    pcp057_odBoxOk 2
      ⟨812, 813, 256, 51, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp057_od2_s0_5 :
    pcp057_odBoxOk 2
      ⟨1626, 1627, 512, 51, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp057_od2_s0_6 :
    pcp057_odBoxOk 2
      ⟨3254, 3255, 1024, 51, 18, 4, true⟩ = true := by
  decide +kernel
def pcp057_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 12, 1, true⟩, ⟨49, 50, 16, 45, 16, 1, true⟩, ⟨100, 101, 32, 45, 13, 1, true⟩,
   ⟨202, 203, 64, 45, 15, 1, true⟩, ⟨812, 813, 256, 51, 13, 4, true⟩,
   ⟨1626, 1627, 512, 51, 14, 4, true⟩, ⟨3254, 3255, 1024, 51, 18, 4, true⟩]
theorem pcp057_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp057_pPos pcp057_pNeg pcp057_pPosCol pcp057_pNegCol
      515 517 1240 1250 1000 2 48 1 3255 1024 48 16 pcp057_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp057_od2_s0 :
    OnRect 515 517 1240 1250 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp057_alpha 48 1 2
        48 16 3255 1024) :=
  pcp057_oddSeg 2 48 16 (by decide) 3255 1024 (by decide)
    pcp057_od2_s0_boxes rfl pcp057_od2_s0_ok

theorem pcp057_od2_s1_0 :
    pcp057_odBoxOk 2
      ⟨5239, 5241, 1024, 49, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_1 :
    pcp057_odBoxOk 2
      ⟨5241, 5245, 1024, 49, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_2 :
    pcp057_odBoxOk 2
      ⟨5245, 5253, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_3 :
    pcp057_odBoxOk 2
      ⟨5253, 5269, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_4 :
    pcp057_odBoxOk 2
      ⟨5269, 5301, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_5 :
    pcp057_odBoxOk 2
      ⟨5301, 5333, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_6 :
    pcp057_odBoxOk 2
      ⟨5333, 5397, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_7 :
    pcp057_odBoxOk 2
      ⟨5397, 5461, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_8 :
    pcp057_odBoxOk 2
      ⟨5461, 5525, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_9 :
    pcp057_odBoxOk 2
      ⟨5525, 5589, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_10 :
    pcp057_odBoxOk 2
      ⟨5589, 5653, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_11 :
    pcp057_odBoxOk 2
      ⟨5653, 5781, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_12 :
    pcp057_odBoxOk 2
      ⟨5781, 5909, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_13 :
    pcp057_odBoxOk 2
      ⟨5909, 6037, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_14 :
    pcp057_odBoxOk 2
      ⟨6037, 6165, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_15 :
    pcp057_odBoxOk 2
      ⟨6165, 6293, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_16 :
    pcp057_odBoxOk 2
      ⟨6293, 6421, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_17 :
    pcp057_odBoxOk 2
      ⟨6421, 6549, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_18 :
    pcp057_odBoxOk 2
      ⟨6549, 6677, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_19 :
    pcp057_odBoxOk 2
      ⟨6677, 6933, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_20 :
    pcp057_odBoxOk 2
      ⟨6933, 7189, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_21 :
    pcp057_odBoxOk 2
      ⟨7189, 7445, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_22 :
    pcp057_odBoxOk 2
      ⟨7445, 7701, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_23 :
    pcp057_odBoxOk 2
      ⟨7701, 7957, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_24 :
    pcp057_odBoxOk 2
      ⟨7957, 8213, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_25 :
    pcp057_odBoxOk 2
      ⟨8213, 8469, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_26 :
    pcp057_odBoxOk 2
      ⟨8469, 8725, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_27 :
    pcp057_odBoxOk 2
      ⟨8725, 8981, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_28 :
    pcp057_odBoxOk 2
      ⟨8981, 9493, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_29 :
    pcp057_odBoxOk 2
      ⟨9493, 10005, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_30 :
    pcp057_odBoxOk 2
      ⟨10005, 10517, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_31 :
    pcp057_odBoxOk 2
      ⟨10517, 11029, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_32 :
    pcp057_odBoxOk 2
      ⟨11029, 11541, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_33 :
    pcp057_odBoxOk 2
      ⟨11541, 12053, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_34 :
    pcp057_odBoxOk 2
      ⟨12053, 12565, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_35 :
    pcp057_odBoxOk 2
      ⟨12565, 13077, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_36 :
    pcp057_odBoxOk 2
      ⟨13077, 14101, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_37 :
    pcp057_odBoxOk 2
      ⟨14101, 15125, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_38 :
    pcp057_odBoxOk 2
      ⟨15125, 16149, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_39 :
    pcp057_odBoxOk 2
      ⟨16149, 17173, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_40 :
    pcp057_odBoxOk 2
      ⟨17173, 18197, 1024, 32, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_41 :
    pcp057_odBoxOk 2
      ⟨18197, 19221, 1024, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_42 :
    pcp057_odBoxOk 2
      ⟨19221, 20245, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_43 :
    pcp057_odBoxOk 2
      ⟨20245, 21269, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_44 :
    pcp057_odBoxOk 2
      ⟨21269, 23317, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_45 :
    pcp057_odBoxOk 2
      ⟨23317, 25365, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_46 :
    pcp057_odBoxOk 2
      ⟨25365, 27413, 1024, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_47 :
    pcp057_odBoxOk 2
      ⟨27413, 29461, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_48 :
    pcp057_odBoxOk 2
      ⟨29461, 31509, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_49 :
    pcp057_odBoxOk 2
      ⟨31509, 33557, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_50 :
    pcp057_odBoxOk 2
      ⟨33557, 35605, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_51 :
    pcp057_odBoxOk 2
      ⟨35605, 39701, 1024, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_52 :
    pcp057_odBoxOk 2
      ⟨39701, 43797, 1024, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_53 :
    pcp057_odBoxOk 2
      ⟨43797, 47893, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od2_s1_54 :
    pcp057_odBoxOk 2
      ⟨47893, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp057_od2_s1_boxes : List OddFastBox :=
  [⟨5239, 5241, 1024, 49, 13, 1, false⟩, ⟨5241, 5245, 1024, 49, 13, 1, false⟩,
   ⟨5245, 5253, 1024, 43, 13, 1, false⟩, ⟨5253, 5269, 1024, 43, 12, 1, false⟩,
   ⟨5269, 5301, 1024, 43, 12, 1, false⟩, ⟨5301, 5333, 1024, 43, 11, 1, false⟩,
   ⟨5333, 5397, 1024, 43, 13, 1, false⟩, ⟨5397, 5461, 1024, 43, 11, 1, false⟩,
   ⟨5461, 5525, 1024, 43, 10, 1, false⟩, ⟨5525, 5589, 1024, 43, 10, 1, false⟩,
   ⟨5589, 5653, 1024, 43, 9, 1, false⟩, ⟨5653, 5781, 1024, 43, 12, 1, false⟩,
   ⟨5781, 5909, 1024, 43, 10, 1, false⟩, ⟨5909, 6037, 1024, 43, 9, 1, false⟩,
   ⟨6037, 6165, 1024, 43, 9, 1, false⟩, ⟨6165, 6293, 1024, 42, 8, 1, false⟩,
   ⟨6293, 6421, 1024, 42, 8, 1, false⟩, ⟨6421, 6549, 1024, 42, 8, 1, false⟩,
   ⟨6549, 6677, 1024, 42, 7, 1, false⟩, ⟨6677, 6933, 1024, 42, 9, 1, false⟩,
   ⟨6933, 7189, 1024, 42, 8, 1, false⟩, ⟨7189, 7445, 1024, 41, 7, 1, false⟩,
   ⟨7445, 7701, 1024, 41, 7, 1, false⟩, ⟨7701, 7957, 1024, 41, 7, 1, false⟩,
   ⟨7957, 8213, 1024, 41, 7, 1, false⟩, ⟨8213, 8469, 1024, 40, 6, 1, false⟩,
   ⟨8469, 8725, 1024, 40, 6, 1, false⟩, ⟨8725, 8981, 1024, 40, 6, 1, false⟩,
   ⟨8981, 9493, 1024, 40, 8, 1, false⟩, ⟨9493, 10005, 1024, 39, 7, 1, false⟩,
   ⟨10005, 10517, 1024, 39, 7, 1, false⟩, ⟨10517, 11029, 1024, 38, 6, 1, false⟩,
   ⟨11029, 11541, 1024, 38, 6, 1, false⟩, ⟨11541, 12053, 1024, 37, 5, 1, false⟩,
   ⟨12053, 12565, 1024, 37, 5, 1, false⟩, ⟨12565, 13077, 1024, 36, 5, 1, false⟩,
   ⟨13077, 14101, 1024, 36, 8, 1, false⟩, ⟨14101, 15125, 1024, 35, 6, 1, false⟩,
   ⟨15125, 16149, 1024, 34, 6, 1, false⟩, ⟨16149, 17173, 1024, 33, 5, 1, false⟩,
   ⟨17173, 18197, 1024, 32, 7, 0, false⟩, ⟨18197, 19221, 1024, 31, 6, 0, false⟩,
   ⟨19221, 20245, 1024, 30, 5, 0, false⟩, ⟨20245, 21269, 1024, 29, 5, 0, false⟩,
   ⟨21269, 23317, 1024, 28, 6, 1, false⟩, ⟨23317, 25365, 1024, 26, 6, 0, false⟩,
   ⟨25365, 27413, 1024, 24, 6, 0, false⟩, ⟨27413, 29461, 1024, 22, 5, 0, false⟩,
   ⟨29461, 31509, 1024, 20, 5, 0, false⟩, ⟨31509, 33557, 1024, 18, 5, 0, false⟩,
   ⟨33557, 35605, 1024, 16, 4, 0, false⟩, ⟨35605, 39701, 1024, 14, 7, 0, false⟩,
   ⟨39701, 43797, 1024, 10, 6, 0, false⟩, ⟨43797, 47893, 1024, 6, 5, 0, false⟩,
   ⟨47893, 49152, 1024, 2, 2, 0, false⟩]
theorem pcp057_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp057_pPos pcp057_pNeg pcp057_pPosCol pcp057_pNegCol
      515 517 1240 1250 1000 2 48 1 49152 1024 5239 1024 pcp057_od2_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od2_s1_54 <|
  checkOddSegFast_nil (by decide)

theorem pcp057_od2_s1 :
    OnRect 515 517 1240 1250 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp057_alpha 48 1 2
        5239 1024 49152 1024) :=
  pcp057_oddSeg 2 5239 1024 (by decide) 49152 1024 (by decide)
    pcp057_od2_s1_boxes rfl pcp057_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
