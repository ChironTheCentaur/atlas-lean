/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP123Core

/-!
# Parent Odd Continuum Chunk 13 for `[103/200,129/250]x[2201/1600,4407/3200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp123_od16_s0_0 :
    pcp123_odBoxOk 16
      ⟨68, 69, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_1 :
    pcp123_odBoxOk 16
      ⟨69, 70, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_2 :
    pcp123_odBoxOk 16
      ⟨70, 71, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_3 :
    pcp123_odBoxOk 16
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_4 :
    pcp123_odBoxOk 16
      ⟨72, 73, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_5 :
    pcp123_odBoxOk 16
      ⟨73, 74, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_6 :
    pcp123_odBoxOk 16
      ⟨74, 75, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_7 :
    pcp123_odBoxOk 16
      ⟨75, 77, 4, 30, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_8 :
    pcp123_odBoxOk 16
      ⟨77, 79, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_9 :
    pcp123_odBoxOk 16
      ⟨79, 81, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_10 :
    pcp123_odBoxOk 16
      ⟨81, 83, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_11 :
    pcp123_odBoxOk 16
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_12 :
    pcp123_odBoxOk 16
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_13 :
    pcp123_odBoxOk 16
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_14 :
    pcp123_odBoxOk 16
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_15 :
    pcp123_odBoxOk 16
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_16 :
    pcp123_odBoxOk 16
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_17 :
    pcp123_odBoxOk 16
      ⟨95, 99, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_18 :
    pcp123_odBoxOk 16
      ⟨99, 103, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_19 :
    pcp123_odBoxOk 16
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_20 :
    pcp123_odBoxOk 16
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_21 :
    pcp123_odBoxOk 16
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_22 :
    pcp123_odBoxOk 16
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_23 :
    pcp123_odBoxOk 16
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_24 :
    pcp123_odBoxOk 16
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_25 :
    pcp123_odBoxOk 16
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_26 :
    pcp123_odBoxOk 16
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_27 :
    pcp123_odBoxOk 16
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_28 :
    pcp123_odBoxOk 16
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_29 :
    pcp123_odBoxOk 16
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_30 :
    pcp123_odBoxOk 16
      ⟨147, 151, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_31 :
    pcp123_odBoxOk 16
      ⟨151, 155, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_32 :
    pcp123_odBoxOk 16
      ⟨155, 159, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_33 :
    pcp123_odBoxOk 16
      ⟨159, 163, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_34 :
    pcp123_odBoxOk 16
      ⟨163, 171, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_35 :
    pcp123_odBoxOk 16
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_36 :
    pcp123_odBoxOk 16
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od16_s0_37 :
    pcp123_odBoxOk 16
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp123_od16_s0_boxes : List OddFastBox :=
  [⟨68, 69, 4, 31, 7, 1, true⟩, ⟨69, 70, 4, 31, 7, 1, true⟩, ⟨70, 71, 4, 31, 7, 1, false⟩,
   ⟨71, 72, 4, 31, 6, 1, false⟩, ⟨72, 73, 4, 30, 6, 1, false⟩, ⟨73, 74, 4, 30, 6, 1, false⟩,
   ⟨74, 75, 4, 30, 5, 1, false⟩, ⟨75, 77, 4, 30, 8, 1, false⟩, ⟨77, 79, 4, 29, 7, 1, false⟩,
   ⟨79, 81, 4, 29, 6, 1, false⟩, ⟨81, 83, 4, 28, 7, 0, false⟩, ⟨83, 85, 4, 28, 6, 0, false⟩,
   ⟨85, 87, 4, 27, 5, 0, false⟩, ⟨87, 89, 4, 27, 5, 0, false⟩, ⟨89, 91, 4, 26, 5, 0, false⟩,
   ⟨91, 93, 4, 26, 5, 0, false⟩, ⟨93, 95, 4, 25, 5, 0, false⟩, ⟨95, 99, 4, 25, 7, 1, false⟩,
   ⟨99, 103, 4, 24, 7, 0, false⟩, ⟨103, 107, 4, 23, 6, 0, false⟩, ⟨107, 111, 4, 22, 6, 0, false⟩,
   ⟨111, 115, 4, 21, 5, 0, false⟩, ⟨115, 119, 4, 20, 5, 0, false⟩, ⟨119, 123, 4, 19, 5, 0, false⟩,
   ⟨123, 127, 4, 18, 5, 0, false⟩, ⟨127, 131, 4, 17, 5, 0, false⟩, ⟨131, 135, 4, 16, 5, 0, false⟩,
   ⟨135, 139, 4, 15, 5, 0, false⟩, ⟨139, 143, 4, 14, 5, 0, false⟩, ⟨143, 147, 4, 13, 5, 0, false⟩,
   ⟨147, 151, 4, 12, 4, 0, false⟩, ⟨151, 155, 4, 11, 4, 0, false⟩, ⟨155, 159, 4, 10, 4, 0, false⟩,
   ⟨159, 163, 4, 9, 4, 0, false⟩, ⟨163, 171, 4, 8, 7, 0, false⟩, ⟨171, 179, 4, 6, 5, 0, false⟩,
   ⟨358, 371, 8, 4, 4, 0, false⟩, ⟨371, 384, 8, 2, 2, 0, false⟩]
theorem pcp123_od16_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 16 48 1 384 8 68 4 pcp123_od16_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od16_s0_37 <|
  checkOddSegFast_nil (by decide)

theorem pcp123_od16_s0 :
    OnRect 8240 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 16
        68 4 384 8) :=
  pcp123_oddSeg 16 68 4 (by decide) 384 8 (by decide)
    pcp123_od16_s0_boxes rfl pcp123_od16_s0_ok

theorem pcp123_od17_s0_0 :
    pcp123_odBoxOk 17
      ⟨72, 73, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_1 :
    pcp123_odBoxOk 17
      ⟨73, 74, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_2 :
    pcp123_odBoxOk 17
      ⟨74, 75, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_3 :
    pcp123_odBoxOk 17
      ⟨75, 76, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_4 :
    pcp123_odBoxOk 17
      ⟨76, 77, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_5 :
    pcp123_odBoxOk 17
      ⟨77, 78, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_6 :
    pcp123_odBoxOk 17
      ⟨78, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_7 :
    pcp123_odBoxOk 17
      ⟨79, 80, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_8 :
    pcp123_odBoxOk 17
      ⟨40, 41, 2, 28, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_9 :
    pcp123_odBoxOk 17
      ⟨41, 42, 2, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_10 :
    pcp123_odBoxOk 17
      ⟨42, 43, 2, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_11 :
    pcp123_odBoxOk 17
      ⟨43, 44, 2, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_12 :
    pcp123_odBoxOk 17
      ⟨44, 45, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_13 :
    pcp123_odBoxOk 17
      ⟨45, 46, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_14 :
    pcp123_odBoxOk 17
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_15 :
    pcp123_odBoxOk 17
      ⟨47, 48, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_16 :
    pcp123_odBoxOk 17
      ⟨48, 49, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_17 :
    pcp123_odBoxOk 17
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_18 :
    pcp123_odBoxOk 17
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_19 :
    pcp123_odBoxOk 17
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_20 :
    pcp123_odBoxOk 17
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_21 :
    pcp123_odBoxOk 17
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_22 :
    pcp123_odBoxOk 17
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_23 :
    pcp123_odBoxOk 17
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_24 :
    pcp123_odBoxOk 17
      ⟨28, 29, 1, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_25 :
    pcp123_odBoxOk 17
      ⟨29, 30, 1, 19, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_26 :
    pcp123_odBoxOk 17
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_27 :
    pcp123_odBoxOk 17
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_28 :
    pcp123_odBoxOk 17
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_29 :
    pcp123_odBoxOk 17
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_30 :
    pcp123_odBoxOk 17
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_31 :
    pcp123_odBoxOk 17
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_32 :
    pcp123_odBoxOk 17
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_33 :
    pcp123_odBoxOk 17
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_34 :
    pcp123_odBoxOk 17
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_35 :
    pcp123_odBoxOk 17
      ⟨39, 40, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_36 :
    pcp123_odBoxOk 17
      ⟨40, 41, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_37 :
    pcp123_odBoxOk 17
      ⟨41, 43, 1, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_38 :
    pcp123_odBoxOk 17
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_39 :
    pcp123_odBoxOk 17
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od17_s0_40 :
    pcp123_odBoxOk 17
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp123_od17_s0_boxes : List OddFastBox :=
  [⟨72, 73, 4, 30, 6, 1, true⟩, ⟨73, 74, 4, 30, 6, 1, true⟩, ⟨74, 75, 4, 30, 7, 1, false⟩,
   ⟨75, 76, 4, 30, 6, 1, false⟩, ⟨76, 77, 4, 29, 6, 1, false⟩, ⟨77, 78, 4, 29, 6, 1, false⟩,
   ⟨78, 79, 4, 29, 6, 1, false⟩, ⟨79, 80, 4, 29, 6, 1, false⟩, ⟨40, 41, 2, 28, 8, 1, false⟩,
   ⟨41, 42, 2, 28, 7, 1, false⟩, ⟨42, 43, 2, 27, 6, 1, false⟩, ⟨43, 44, 2, 27, 6, 1, false⟩,
   ⟨44, 45, 2, 26, 6, 1, false⟩, ⟨45, 46, 2, 26, 7, 0, false⟩, ⟨46, 47, 2, 25, 6, 0, false⟩,
   ⟨47, 48, 2, 25, 6, 0, false⟩, ⟨48, 49, 2, 24, 6, 0, false⟩, ⟨49, 50, 2, 24, 6, 0, false⟩,
   ⟨50, 51, 2, 23, 5, 0, false⟩, ⟨51, 52, 2, 23, 5, 0, false⟩, ⟨52, 53, 2, 22, 5, 0, false⟩,
   ⟨53, 54, 2, 22, 5, 0, false⟩, ⟨54, 55, 2, 21, 5, 0, false⟩, ⟨55, 56, 2, 21, 5, 0, false⟩,
   ⟨28, 29, 1, 20, 7, 1, false⟩, ⟨29, 30, 1, 19, 9, 0, false⟩, ⟨30, 31, 1, 18, 6, 0, false⟩,
   ⟨31, 32, 1, 17, 6, 0, false⟩, ⟨32, 33, 1, 16, 6, 0, false⟩, ⟨33, 34, 1, 15, 5, 0, false⟩,
   ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩, ⟨36, 37, 1, 12, 5, 0, false⟩,
   ⟨37, 38, 1, 11, 5, 0, false⟩, ⟨38, 39, 1, 10, 5, 0, false⟩, ⟨39, 40, 1, 9, 4, 0, false⟩,
   ⟨40, 41, 1, 8, 4, 0, false⟩, ⟨41, 43, 1, 7, 7, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩,
   ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp123_od17_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 17 48 1 96 2 72 4 pcp123_od17_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od17_s0_40 <|
  checkOddSegFast_nil (by decide)

theorem pcp123_od17_s0 :
    OnRect 8240 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 17
        72 4 96 2) :=
  pcp123_oddSeg 17 72 4 (by decide) 96 2 (by decide)
    pcp123_od17_s0_boxes rfl pcp123_od17_s0_ok

theorem pcp123_od18_s0_0 :
    pcp123_odBoxOk 18
      ⟨76, 77, 4, 29, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od18_s0_1 :
    pcp123_odBoxOk 18
      ⟨77, 78, 4, 29, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od18_s0_2 :
    pcp123_odBoxOk 18
      ⟨78, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od18_s0_3 :
    pcp123_odBoxOk 18
      ⟨79, 80, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od18_s0_4 :
    pcp123_odBoxOk 18
      ⟨80, 81, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od18_s0_5 :
    pcp123_odBoxOk 18
      ⟨81, 83, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od18_s0_6 :
    pcp123_odBoxOk 18
      ⟨83, 85, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od18_s0_7 :
    pcp123_odBoxOk 18
      ⟨85, 87, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od18_s0_8 :
    pcp123_odBoxOk 18
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od18_s0_9 :
    pcp123_odBoxOk 18
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od18_s0_10 :
    pcp123_odBoxOk 18
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od18_s0_11 :
    pcp123_odBoxOk 18
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od18_s0_12 :
    pcp123_odBoxOk 18
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od18_s0_13 :
    pcp123_odBoxOk 18
      ⟨97, 101, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od18_s0_14 :
    pcp123_odBoxOk 18
      ⟨101, 105, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od18_s0_15 :
    pcp123_odBoxOk 18
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od18_s0_16 :
    pcp123_odBoxOk 18
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od18_s0_17 :
    pcp123_odBoxOk 18
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od18_s0_18 :
    pcp123_odBoxOk 18
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od18_s0_19 :
    pcp123_odBoxOk 18
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od18_s0_20 :
    pcp123_odBoxOk 18
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od18_s0_21 :
    pcp123_odBoxOk 18
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od18_s0_22 :
    pcp123_odBoxOk 18
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od18_s0_23 :
    pcp123_odBoxOk 18
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od18_s0_24 :
    pcp123_odBoxOk 18
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od18_s0_25 :
    pcp123_odBoxOk 18
      ⟨145, 149, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od18_s0_26 :
    pcp123_odBoxOk 18
      ⟨149, 153, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od18_s0_27 :
    pcp123_odBoxOk 18
      ⟨153, 157, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od18_s0_28 :
    pcp123_odBoxOk 18
      ⟨157, 165, 4, 9, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od18_s0_29 :
    pcp123_odBoxOk 18
      ⟨165, 173, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od18_s0_30 :
    pcp123_odBoxOk 18
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od18_s0_31 :
    pcp123_odBoxOk 18
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od18_s0_32 :
    pcp123_odBoxOk 18
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp123_od18_s0_boxes : List OddFastBox :=
  [⟨76, 77, 4, 29, 7, 1, true⟩, ⟨77, 78, 4, 29, 6, 1, true⟩, ⟨78, 79, 4, 29, 6, 1, false⟩,
   ⟨79, 80, 4, 29, 6, 1, false⟩, ⟨80, 81, 4, 28, 6, 1, false⟩, ⟨81, 83, 4, 28, 7, 1, false⟩,
   ⟨83, 85, 4, 28, 6, 1, false⟩, ⟨85, 87, 4, 27, 6, 1, false⟩, ⟨87, 89, 4, 27, 6, 0, false⟩,
   ⟨89, 91, 4, 26, 6, 0, false⟩, ⟨91, 93, 4, 26, 5, 0, false⟩, ⟨93, 95, 4, 25, 5, 0, false⟩,
   ⟨95, 97, 4, 25, 5, 0, false⟩, ⟨97, 101, 4, 24, 7, 1, false⟩, ⟨101, 105, 4, 23, 7, 0, false⟩,
   ⟨105, 109, 4, 22, 6, 0, false⟩, ⟨109, 113, 4, 21, 6, 0, false⟩, ⟨113, 117, 4, 20, 5, 0, false⟩,
   ⟨117, 121, 4, 19, 5, 0, false⟩, ⟨121, 125, 4, 18, 5, 0, false⟩, ⟨125, 129, 4, 17, 5, 0, false⟩,
   ⟨129, 133, 4, 16, 5, 0, false⟩, ⟨133, 137, 4, 15, 5, 0, false⟩, ⟨137, 141, 4, 14, 5, 0, false⟩,
   ⟨141, 145, 4, 13, 5, 0, false⟩, ⟨145, 149, 4, 12, 4, 0, false⟩, ⟨149, 153, 4, 11, 4, 0, false⟩,
   ⟨153, 157, 4, 10, 4, 0, false⟩, ⟨157, 165, 4, 9, 7, 1, false⟩, ⟨165, 173, 4, 7, 6, 0, false⟩,
   ⟨173, 181, 4, 5, 5, 0, false⟩, ⟨362, 373, 8, 3, 3, 0, false⟩, ⟨373, 384, 8, 2, 2, 0, false⟩]
theorem pcp123_od18_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 18 48 1 384 8 76 4 pcp123_od18_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od18_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od18_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od18_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od18_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od18_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od18_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od18_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od18_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od18_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od18_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od18_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od18_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od18_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od18_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od18_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od18_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od18_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od18_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od18_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od18_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od18_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od18_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od18_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od18_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od18_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od18_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od18_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od18_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od18_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od18_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od18_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od18_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od18_s0_32 <|
  checkOddSegFast_nil (by decide)

theorem pcp123_od18_s0 :
    OnRect 8240 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 18
        76 4 384 8) :=
  pcp123_oddSeg 18 76 4 (by decide) 384 8 (by decide)
    pcp123_od18_s0_boxes rfl pcp123_od18_s0_ok

theorem pcp123_od19_s0_0 :
    pcp123_odBoxOk 19
      ⟨80, 81, 4, 28, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od19_s0_1 :
    pcp123_odBoxOk 19
      ⟨81, 82, 4, 28, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od19_s0_2 :
    pcp123_odBoxOk 19
      ⟨82, 83, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od19_s0_3 :
    pcp123_odBoxOk 19
      ⟨83, 84, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od19_s0_4 :
    pcp123_odBoxOk 19
      ⟨84, 85, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od19_s0_5 :
    pcp123_odBoxOk 19
      ⟨85, 87, 4, 27, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od19_s0_6 :
    pcp123_odBoxOk 19
      ⟨87, 89, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od19_s0_7 :
    pcp123_odBoxOk 19
      ⟨89, 91, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od19_s0_8 :
    pcp123_odBoxOk 19
      ⟨91, 93, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od19_s0_9 :
    pcp123_odBoxOk 19
      ⟨93, 95, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od19_s0_10 :
    pcp123_odBoxOk 19
      ⟨95, 97, 4, 25, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od19_s0_11 :
    pcp123_odBoxOk 19
      ⟨97, 99, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od19_s0_12 :
    pcp123_odBoxOk 19
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od19_s0_13 :
    pcp123_odBoxOk 19
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od19_s0_14 :
    pcp123_odBoxOk 19
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od19_s0_15 :
    pcp123_odBoxOk 19
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od19_s0_16 :
    pcp123_odBoxOk 19
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od19_s0_17 :
    pcp123_odBoxOk 19
      ⟨109, 111, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od19_s0_18 :
    pcp123_odBoxOk 19
      ⟨111, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od19_s0_19 :
    pcp123_odBoxOk 19
      ⟨113, 115, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od19_s0_20 :
    pcp123_odBoxOk 19
      ⟨115, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od19_s0_21 :
    pcp123_odBoxOk 19
      ⟨117, 121, 4, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od19_s0_22 :
    pcp123_odBoxOk 19
      ⟨121, 125, 4, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od19_s0_23 :
    pcp123_odBoxOk 19
      ⟨125, 129, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od19_s0_24 :
    pcp123_odBoxOk 19
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od19_s0_25 :
    pcp123_odBoxOk 19
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od19_s0_26 :
    pcp123_odBoxOk 19
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od19_s0_27 :
    pcp123_odBoxOk 19
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od19_s0_28 :
    pcp123_odBoxOk 19
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od19_s0_29 :
    pcp123_odBoxOk 19
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od19_s0_30 :
    pcp123_odBoxOk 19
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od19_s0_31 :
    pcp123_odBoxOk 19
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od19_s0_32 :
    pcp123_odBoxOk 19
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od19_s0_33 :
    pcp123_odBoxOk 19
      ⟨165, 169, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od19_s0_34 :
    pcp123_odBoxOk 19
      ⟨169, 177, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od19_s0_35 :
    pcp123_odBoxOk 19
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od19_s0_36 :
    pcp123_odBoxOk 19
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp123_od19_s0_boxes : List OddFastBox :=
  [⟨80, 81, 4, 28, 6, 1, true⟩, ⟨81, 82, 4, 28, 6, 1, true⟩, ⟨82, 83, 4, 28, 6, 1, false⟩,
   ⟨83, 84, 4, 28, 6, 1, false⟩, ⟨84, 85, 4, 27, 6, 1, false⟩, ⟨85, 87, 4, 27, 8, 1, false⟩,
   ⟨87, 89, 4, 27, 7, 1, false⟩, ⟨89, 91, 4, 26, 7, 1, false⟩, ⟨91, 93, 4, 26, 6, 1, false⟩,
   ⟨93, 95, 4, 25, 6, 1, false⟩, ⟨95, 97, 4, 25, 8, 0, false⟩, ⟨97, 99, 4, 24, 7, 0, false⟩,
   ⟨99, 101, 4, 24, 6, 0, false⟩, ⟨101, 103, 4, 23, 6, 0, false⟩, ⟨103, 105, 4, 23, 6, 0, false⟩,
   ⟨105, 107, 4, 22, 6, 0, false⟩, ⟨107, 109, 4, 22, 5, 0, false⟩, ⟨109, 111, 4, 21, 5, 0, false⟩,
   ⟨111, 113, 4, 21, 5, 0, false⟩, ⟨113, 115, 4, 20, 5, 0, false⟩, ⟨115, 117, 4, 20, 5, 0, false⟩,
   ⟨117, 121, 4, 19, 7, 1, false⟩, ⟨121, 125, 4, 18, 7, 1, false⟩, ⟨125, 129, 4, 17, 7, 0, false⟩,
   ⟨129, 133, 4, 16, 6, 0, false⟩, ⟨133, 137, 4, 15, 6, 0, false⟩, ⟨137, 141, 4, 14, 5, 0, false⟩,
   ⟨141, 145, 4, 13, 5, 0, false⟩, ⟨145, 149, 4, 12, 5, 0, false⟩, ⟨149, 153, 4, 11, 5, 0, false⟩,
   ⟨153, 157, 4, 10, 5, 0, false⟩, ⟨157, 161, 4, 9, 5, 0, false⟩, ⟨161, 165, 4, 8, 5, 0, false⟩,
   ⟨165, 169, 4, 7, 4, 0, false⟩, ⟨169, 177, 4, 6, 6, 1, false⟩, ⟨354, 369, 8, 4, 4, 0, false⟩,
   ⟨369, 384, 8, 2, 2, 0, false⟩]
theorem pcp123_od19_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 19 48 1 384 8 80 4 pcp123_od19_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od19_s0_36 <|
  checkOddSegFast_nil (by decide)

theorem pcp123_od19_s0 :
    OnRect 8240 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 19
        80 4 384 8) :=
  pcp123_oddSeg 19 80 4 (by decide) 384 8 (by decide)
    pcp123_od19_s0_boxes rfl pcp123_od19_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
