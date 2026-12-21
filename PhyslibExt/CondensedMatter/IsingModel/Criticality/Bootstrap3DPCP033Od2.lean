/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP033Core

/-!
# Parent Odd Continuum Chunk 2 for `[103/200,517/1000]x[121/100,61/50]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp033_od2_s0_0 :
    pcp033_odBoxOk 2
      ⟨48, 49, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp033_od2_s0_1 :
    pcp033_odBoxOk 2
      ⟨49, 50, 16, 45, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp033_od2_s0_2 :
    pcp033_odBoxOk 2
      ⟨100, 101, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp033_od2_s0_3 :
    pcp033_odBoxOk 2
      ⟨202, 203, 64, 45, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp033_od2_s0_4 :
    pcp033_odBoxOk 2
      ⟨812, 813, 256, 51, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp033_od2_s0_5 :
    pcp033_odBoxOk 2
      ⟨3252, 3253, 1024, 51, 14, 4, true⟩ = true := by
  decide +kernel
def pcp033_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 12, 1, true⟩, ⟨49, 50, 16, 45, 12, 4, true⟩, ⟨100, 101, 32, 45, 13, 1, true⟩,
   ⟨202, 203, 64, 45, 13, 4, true⟩, ⟨812, 813, 256, 51, 14, 4, true⟩,
   ⟨3252, 3253, 1024, 51, 14, 4, true⟩]
theorem pcp033_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp033_pPos pcp033_pNeg pcp033_pPosCol pcp033_pNegCol
      515 517 1210 1220 1000 2 48 1 3253 1024 48 16 pcp033_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp033_od2_s0 :
    OnRect 515 517 1210 1220 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp033_alpha 48 1 2
        48 16 3253 1024) :=
  pcp033_oddSeg 2 48 16 (by decide) 3253 1024 (by decide)
    pcp033_od2_s0_boxes rfl pcp033_od2_s0_ok

theorem pcp033_od2_s1_0 :
    pcp033_odBoxOk 2
      ⟨5061, 5063, 1024, 50, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_1 :
    pcp033_odBoxOk 2
      ⟨5063, 5067, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_2 :
    pcp033_odBoxOk 2
      ⟨5067, 5075, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_3 :
    pcp033_odBoxOk 2
      ⟨5075, 5091, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_4 :
    pcp033_odBoxOk 2
      ⟨5091, 5123, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_5 :
    pcp033_odBoxOk 2
      ⟨5123, 5155, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_6 :
    pcp033_odBoxOk 2
      ⟨5155, 5187, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_7 :
    pcp033_odBoxOk 2
      ⟨5187, 5251, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_8 :
    pcp033_odBoxOk 2
      ⟨5251, 5315, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_9 :
    pcp033_odBoxOk 2
      ⟨5315, 5379, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_10 :
    pcp033_odBoxOk 2
      ⟨5379, 5443, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_11 :
    pcp033_odBoxOk 2
      ⟨5443, 5507, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_12 :
    pcp033_odBoxOk 2
      ⟨5507, 5571, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_13 :
    pcp033_odBoxOk 2
      ⟨5571, 5699, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_14 :
    pcp033_odBoxOk 2
      ⟨5699, 5827, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_15 :
    pcp033_odBoxOk 2
      ⟨5827, 5955, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_16 :
    pcp033_odBoxOk 2
      ⟨5955, 6083, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_17 :
    pcp033_odBoxOk 2
      ⟨6083, 6211, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_18 :
    pcp033_odBoxOk 2
      ⟨6211, 6339, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_19 :
    pcp033_odBoxOk 2
      ⟨6339, 6467, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_20 :
    pcp033_odBoxOk 2
      ⟨6467, 6595, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_21 :
    pcp033_odBoxOk 2
      ⟨6595, 6851, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_22 :
    pcp033_odBoxOk 2
      ⟨6851, 7107, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_23 :
    pcp033_odBoxOk 2
      ⟨7107, 7363, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_24 :
    pcp033_odBoxOk 2
      ⟨7363, 7619, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_25 :
    pcp033_odBoxOk 2
      ⟨7619, 7875, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_26 :
    pcp033_odBoxOk 2
      ⟨7875, 8131, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_27 :
    pcp033_odBoxOk 2
      ⟨8131, 8387, 1024, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_28 :
    pcp033_odBoxOk 2
      ⟨8387, 8643, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_29 :
    pcp033_odBoxOk 2
      ⟨8643, 8899, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_30 :
    pcp033_odBoxOk 2
      ⟨8899, 9411, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_31 :
    pcp033_odBoxOk 2
      ⟨9411, 9923, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_32 :
    pcp033_odBoxOk 2
      ⟨9923, 10435, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_33 :
    pcp033_odBoxOk 2
      ⟨10435, 10947, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_34 :
    pcp033_odBoxOk 2
      ⟨10947, 11459, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_35 :
    pcp033_odBoxOk 2
      ⟨11459, 11971, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_36 :
    pcp033_odBoxOk 2
      ⟨11971, 12483, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_37 :
    pcp033_odBoxOk 2
      ⟨12483, 12995, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_38 :
    pcp033_odBoxOk 2
      ⟨12995, 14019, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_39 :
    pcp033_odBoxOk 2
      ⟨14019, 15043, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_40 :
    pcp033_odBoxOk 2
      ⟨15043, 16067, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_41 :
    pcp033_odBoxOk 2
      ⟨16067, 17091, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_42 :
    pcp033_odBoxOk 2
      ⟨17091, 18115, 1024, 32, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_43 :
    pcp033_odBoxOk 2
      ⟨18115, 19139, 1024, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_44 :
    pcp033_odBoxOk 2
      ⟨19139, 20163, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_45 :
    pcp033_odBoxOk 2
      ⟨20163, 21187, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_46 :
    pcp033_odBoxOk 2
      ⟨21187, 23235, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_47 :
    pcp033_odBoxOk 2
      ⟨23235, 25283, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_48 :
    pcp033_odBoxOk 2
      ⟨25283, 27331, 1024, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_49 :
    pcp033_odBoxOk 2
      ⟨27331, 29379, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_50 :
    pcp033_odBoxOk 2
      ⟨29379, 31427, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_51 :
    pcp033_odBoxOk 2
      ⟨31427, 33475, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_52 :
    pcp033_odBoxOk 2
      ⟨33475, 35523, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_53 :
    pcp033_odBoxOk 2
      ⟨35523, 39619, 1024, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_54 :
    pcp033_odBoxOk 2
      ⟨39619, 43715, 1024, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_55 :
    pcp033_odBoxOk 2
      ⟨43715, 47811, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od2_s1_56 :
    pcp033_odBoxOk 2
      ⟨47811, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp033_od2_s1_boxes : List OddFastBox :=
  [⟨5061, 5063, 1024, 50, 15, 2, false⟩, ⟨5063, 5067, 1024, 50, 15, 1, false⟩,
   ⟨5067, 5075, 1024, 44, 14, 1, false⟩, ⟨5075, 5091, 1024, 44, 13, 1, false⟩,
   ⟨5091, 5123, 1024, 44, 13, 1, false⟩, ⟨5123, 5155, 1024, 43, 12, 1, false⟩,
   ⟨5155, 5187, 1024, 43, 11, 1, false⟩, ⟨5187, 5251, 1024, 43, 13, 1, false⟩,
   ⟨5251, 5315, 1024, 43, 11, 1, false⟩, ⟨5315, 5379, 1024, 43, 10, 1, false⟩,
   ⟨5379, 5443, 1024, 43, 10, 1, false⟩, ⟨5443, 5507, 1024, 43, 9, 1, false⟩,
   ⟨5507, 5571, 1024, 43, 9, 1, false⟩, ⟨5571, 5699, 1024, 43, 11, 1, false⟩,
   ⟨5699, 5827, 1024, 43, 10, 1, false⟩, ⟨5827, 5955, 1024, 43, 9, 1, false⟩,
   ⟨5955, 6083, 1024, 43, 9, 1, false⟩, ⟨6083, 6211, 1024, 43, 8, 1, false⟩,
   ⟨6211, 6339, 1024, 42, 8, 1, false⟩, ⟨6339, 6467, 1024, 42, 7, 1, false⟩,
   ⟨6467, 6595, 1024, 42, 7, 1, false⟩, ⟨6595, 6851, 1024, 42, 9, 1, false⟩,
   ⟨6851, 7107, 1024, 42, 8, 1, false⟩, ⟨7107, 7363, 1024, 42, 7, 1, false⟩,
   ⟨7363, 7619, 1024, 41, 7, 1, false⟩, ⟨7619, 7875, 1024, 41, 7, 1, false⟩,
   ⟨7875, 8131, 1024, 41, 7, 1, false⟩, ⟨8131, 8387, 1024, 41, 6, 1, false⟩,
   ⟨8387, 8643, 1024, 40, 6, 1, false⟩, ⟨8643, 8899, 1024, 40, 6, 1, false⟩,
   ⟨8899, 9411, 1024, 40, 8, 1, false⟩, ⟨9411, 9923, 1024, 39, 7, 1, false⟩,
   ⟨9923, 10435, 1024, 39, 7, 1, false⟩, ⟨10435, 10947, 1024, 38, 6, 1, false⟩,
   ⟨10947, 11459, 1024, 38, 6, 1, false⟩, ⟨11459, 11971, 1024, 37, 5, 1, false⟩,
   ⟨11971, 12483, 1024, 37, 5, 1, false⟩, ⟨12483, 12995, 1024, 36, 5, 1, false⟩,
   ⟨12995, 14019, 1024, 36, 8, 1, false⟩, ⟨14019, 15043, 1024, 35, 6, 1, false⟩,
   ⟨15043, 16067, 1024, 34, 6, 1, false⟩, ⟨16067, 17091, 1024, 33, 5, 1, false⟩,
   ⟨17091, 18115, 1024, 32, 7, 0, false⟩, ⟨18115, 19139, 1024, 31, 6, 0, false⟩,
   ⟨19139, 20163, 1024, 30, 5, 0, false⟩, ⟨20163, 21187, 1024, 29, 5, 0, false⟩,
   ⟨21187, 23235, 1024, 28, 6, 1, false⟩, ⟨23235, 25283, 1024, 26, 6, 0, false⟩,
   ⟨25283, 27331, 1024, 24, 6, 0, false⟩, ⟨27331, 29379, 1024, 22, 5, 0, false⟩,
   ⟨29379, 31427, 1024, 20, 5, 0, false⟩, ⟨31427, 33475, 1024, 18, 5, 0, false⟩,
   ⟨33475, 35523, 1024, 16, 4, 0, false⟩, ⟨35523, 39619, 1024, 14, 7, 0, false⟩,
   ⟨39619, 43715, 1024, 10, 6, 0, false⟩, ⟨43715, 47811, 1024, 6, 5, 0, false⟩,
   ⟨47811, 49152, 1024, 2, 2, 0, false⟩]
theorem pcp033_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp033_pPos pcp033_pNeg pcp033_pPosCol pcp033_pNegCol
      515 517 1210 1220 1000 2 48 1 49152 1024 5061 1024 pcp033_od2_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od2_s1_56 <|
  checkOddSegFast_nil (by decide)

theorem pcp033_od2_s1 :
    OnRect 515 517 1210 1220 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp033_alpha 48 1 2
        5061 1024 49152 1024) :=
  pcp033_oddSeg 2 5061 1024 (by decide) 49152 1024 (by decide)
    pcp033_od2_s1_boxes rfl pcp033_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
