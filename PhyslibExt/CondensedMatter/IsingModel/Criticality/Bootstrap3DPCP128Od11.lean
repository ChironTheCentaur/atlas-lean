/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP128Core

/-!
# Parent Odd Continuum Chunk 11 for `[509/1000,1021/2000]x[101/80,253/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp128_od12_s0_0 :
    pcp128_odBoxOk 12
      ⟨52, 53, 4, 35, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp128_od12_s0_1 :
    pcp128_odBoxOk 12
      ⟨53, 54, 4, 35, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp128_od12_s0_2 :
    pcp128_odBoxOk 12
      ⟨54, 55, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od12_s0_3 :
    pcp128_odBoxOk 12
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od12_s0_4 :
    pcp128_odBoxOk 12
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od12_s0_5 :
    pcp128_odBoxOk 12
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od12_s0_6 :
    pcp128_odBoxOk 12
      ⟨58, 59, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od12_s0_7 :
    pcp128_odBoxOk 12
      ⟨59, 61, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od12_s0_8 :
    pcp128_odBoxOk 12
      ⟨61, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od12_s0_9 :
    pcp128_odBoxOk 12
      ⟨63, 65, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od12_s0_10 :
    pcp128_odBoxOk 12
      ⟨65, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od12_s0_11 :
    pcp128_odBoxOk 12
      ⟨67, 69, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od12_s0_12 :
    pcp128_odBoxOk 12
      ⟨69, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od12_s0_13 :
    pcp128_odBoxOk 12
      ⟨71, 73, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od12_s0_14 :
    pcp128_odBoxOk 12
      ⟨73, 75, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od12_s0_15 :
    pcp128_odBoxOk 12
      ⟨75, 77, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od12_s0_16 :
    pcp128_odBoxOk 12
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od12_s0_17 :
    pcp128_odBoxOk 12
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od12_s0_18 :
    pcp128_odBoxOk 12
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od12_s0_19 :
    pcp128_odBoxOk 12
      ⟨83, 87, 4, 28, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od12_s0_20 :
    pcp128_odBoxOk 12
      ⟨87, 91, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od12_s0_21 :
    pcp128_odBoxOk 12
      ⟨91, 95, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od12_s0_22 :
    pcp128_odBoxOk 12
      ⟨95, 99, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od12_s0_23 :
    pcp128_odBoxOk 12
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od12_s0_24 :
    pcp128_odBoxOk 12
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od12_s0_25 :
    pcp128_odBoxOk 12
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od12_s0_26 :
    pcp128_odBoxOk 12
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od12_s0_27 :
    pcp128_odBoxOk 12
      ⟨115, 119, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od12_s0_28 :
    pcp128_odBoxOk 12
      ⟨119, 123, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od12_s0_29 :
    pcp128_odBoxOk 12
      ⟨123, 131, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od12_s0_30 :
    pcp128_odBoxOk 12
      ⟨131, 139, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od12_s0_31 :
    pcp128_odBoxOk 12
      ⟨139, 147, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od12_s0_32 :
    pcp128_odBoxOk 12
      ⟨147, 155, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od12_s0_33 :
    pcp128_odBoxOk 12
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od12_s0_34 :
    pcp128_odBoxOk 12
      ⟨163, 171, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od12_s0_35 :
    pcp128_odBoxOk 12
      ⟨171, 179, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od12_s0_36 :
    pcp128_odBoxOk 12
      ⟨179, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp128_od12_s0_boxes : List OddFastBox :=
  [⟨52, 53, 4, 35, 8, 4, true⟩, ⟨53, 54, 4, 35, 7, 1, true⟩, ⟨54, 55, 4, 35, 7, 1, false⟩,
   ⟨55, 56, 4, 35, 6, 1, false⟩, ⟨56, 57, 4, 34, 6, 1, false⟩, ⟨57, 58, 4, 34, 6, 1, false⟩,
   ⟨58, 59, 4, 34, 5, 1, false⟩, ⟨59, 61, 4, 34, 7, 1, false⟩, ⟨61, 63, 4, 33, 7, 1, false⟩,
   ⟨63, 65, 4, 33, 6, 1, false⟩, ⟨65, 67, 4, 32, 6, 1, false⟩, ⟨67, 69, 4, 32, 6, 1, false⟩,
   ⟨69, 71, 4, 31, 6, 1, false⟩, ⟨71, 73, 4, 31, 5, 1, false⟩, ⟨73, 75, 4, 30, 5, 1, false⟩,
   ⟨75, 77, 4, 30, 7, 0, false⟩, ⟨77, 79, 4, 29, 6, 0, false⟩, ⟨79, 81, 4, 29, 6, 0, false⟩,
   ⟨81, 83, 4, 28, 5, 0, false⟩, ⟨83, 87, 4, 28, 8, 1, false⟩, ⟨87, 91, 4, 27, 6, 1, false⟩,
   ⟨91, 95, 4, 26, 6, 0, false⟩, ⟨95, 99, 4, 25, 6, 0, false⟩, ⟨99, 103, 4, 24, 5, 0, false⟩,
   ⟨103, 107, 4, 23, 5, 0, false⟩, ⟨107, 111, 4, 22, 5, 0, false⟩, ⟨111, 115, 4, 21, 5, 0, false⟩,
   ⟨115, 119, 4, 20, 4, 0, false⟩, ⟨119, 123, 4, 19, 4, 0, false⟩, ⟨123, 131, 4, 18, 7, 0, false⟩,
   ⟨131, 139, 4, 16, 6, 0, false⟩, ⟨139, 147, 4, 14, 5, 0, false⟩, ⟨147, 155, 4, 12, 5, 0, false⟩,
   ⟨155, 163, 4, 10, 5, 0, false⟩, ⟨163, 171, 4, 8, 4, 0, false⟩, ⟨171, 179, 4, 6, 4, 0, false⟩,
   ⟨179, 192, 4, 4, 4, 0, false⟩]
theorem pcp128_od12_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp128_pPos pcp128_pNeg pcp128_pPosCol pcp128_pNegCol
      1018 1021 2525 2530 2000 12 48 1 192 4 52 4 pcp128_od12_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od12_s0_36 <|
  checkOddSegFast_nil (by decide)

theorem pcp128_od12_s0 :
    OnRect 1018 1021 2525 2530 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp128_alpha 48 1 12
        52 4 192 4) :=
  pcp128_oddSeg 12 52 4 (by decide) 192 4 (by decide)
    pcp128_od12_s0_boxes rfl pcp128_od12_s0_ok

theorem pcp128_od13_s0_0 :
    pcp128_odBoxOk 13
      ⟨56, 57, 4, 34, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_1 :
    pcp128_odBoxOk 13
      ⟨57, 58, 4, 34, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_2 :
    pcp128_odBoxOk 13
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_3 :
    pcp128_odBoxOk 13
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_4 :
    pcp128_odBoxOk 13
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_5 :
    pcp128_odBoxOk 13
      ⟨61, 62, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_6 :
    pcp128_odBoxOk 13
      ⟨62, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_7 :
    pcp128_odBoxOk 13
      ⟨63, 64, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_8 :
    pcp128_odBoxOk 13
      ⟨64, 65, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_9 :
    pcp128_odBoxOk 13
      ⟨65, 66, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_10 :
    pcp128_odBoxOk 13
      ⟨66, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_11 :
    pcp128_odBoxOk 13
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_12 :
    pcp128_odBoxOk 13
      ⟨68, 69, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_13 :
    pcp128_odBoxOk 13
      ⟨69, 70, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_14 :
    pcp128_odBoxOk 13
      ⟨70, 71, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_15 :
    pcp128_odBoxOk 13
      ⟨71, 73, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_16 :
    pcp128_odBoxOk 13
      ⟨73, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_17 :
    pcp128_odBoxOk 13
      ⟨75, 77, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_18 :
    pcp128_odBoxOk 13
      ⟨77, 79, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_19 :
    pcp128_odBoxOk 13
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_20 :
    pcp128_odBoxOk 13
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_21 :
    pcp128_odBoxOk 13
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_22 :
    pcp128_odBoxOk 13
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_23 :
    pcp128_odBoxOk 13
      ⟨87, 91, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_24 :
    pcp128_odBoxOk 13
      ⟨91, 95, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_25 :
    pcp128_odBoxOk 13
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_26 :
    pcp128_odBoxOk 13
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_27 :
    pcp128_odBoxOk 13
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_28 :
    pcp128_odBoxOk 13
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_29 :
    pcp128_odBoxOk 13
      ⟨111, 115, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_30 :
    pcp128_odBoxOk 13
      ⟨115, 119, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_31 :
    pcp128_odBoxOk 13
      ⟨119, 123, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_32 :
    pcp128_odBoxOk 13
      ⟨123, 131, 4, 18, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_33 :
    pcp128_odBoxOk 13
      ⟨131, 139, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_34 :
    pcp128_odBoxOk 13
      ⟨139, 147, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_35 :
    pcp128_odBoxOk 13
      ⟨147, 155, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_36 :
    pcp128_odBoxOk 13
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_37 :
    pcp128_odBoxOk 13
      ⟨163, 171, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_38 :
    pcp128_odBoxOk 13
      ⟨171, 179, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od13_s0_39 :
    pcp128_odBoxOk 13
      ⟨179, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp128_od13_s0_boxes : List OddFastBox :=
  [⟨56, 57, 4, 34, 7, 1, true⟩, ⟨57, 58, 4, 34, 6, 1, true⟩, ⟨58, 59, 4, 34, 6, 1, false⟩,
   ⟨59, 60, 4, 34, 6, 1, false⟩, ⟨60, 61, 4, 33, 6, 1, false⟩, ⟨61, 62, 4, 33, 6, 1, false⟩,
   ⟨62, 63, 4, 33, 6, 1, false⟩, ⟨63, 64, 4, 33, 6, 1, false⟩, ⟨64, 65, 4, 32, 6, 1, false⟩,
   ⟨65, 66, 4, 32, 6, 1, false⟩, ⟨66, 67, 4, 32, 6, 1, false⟩, ⟨67, 68, 4, 32, 6, 1, false⟩,
   ⟨68, 69, 4, 31, 5, 1, false⟩, ⟨69, 70, 4, 31, 5, 1, false⟩, ⟨70, 71, 4, 31, 5, 1, false⟩,
   ⟨71, 73, 4, 31, 7, 1, false⟩, ⟨73, 75, 4, 30, 6, 1, false⟩, ⟨75, 77, 4, 30, 5, 1, false⟩,
   ⟨77, 79, 4, 29, 7, 0, false⟩, ⟨79, 81, 4, 29, 6, 0, false⟩, ⟨81, 83, 4, 28, 5, 0, false⟩,
   ⟨83, 85, 4, 28, 5, 0, false⟩, ⟨85, 87, 4, 27, 5, 0, false⟩, ⟨87, 91, 4, 27, 7, 1, false⟩,
   ⟨91, 95, 4, 26, 6, 0, false⟩, ⟨95, 99, 4, 25, 5, 0, false⟩, ⟨99, 103, 4, 24, 5, 0, false⟩,
   ⟨103, 107, 4, 23, 5, 0, false⟩, ⟨107, 111, 4, 22, 5, 0, false⟩, ⟨111, 115, 4, 21, 4, 0, false⟩,
   ⟨115, 119, 4, 20, 4, 0, false⟩, ⟨119, 123, 4, 19, 4, 0, false⟩, ⟨123, 131, 4, 18, 8, 1, false⟩,
   ⟨131, 139, 4, 16, 6, 0, false⟩, ⟨139, 147, 4, 14, 5, 0, false⟩, ⟨147, 155, 4, 12, 5, 0, false⟩,
   ⟨155, 163, 4, 10, 5, 0, false⟩, ⟨163, 171, 4, 8, 4, 0, false⟩, ⟨171, 179, 4, 6, 4, 0, false⟩,
   ⟨179, 192, 4, 4, 4, 0, false⟩]
theorem pcp128_od13_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp128_pPos pcp128_pNeg pcp128_pPosCol pcp128_pNegCol
      1018 1021 2525 2530 2000 13 48 1 192 4 56 4 pcp128_od13_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od13_s0_39 <|
  checkOddSegFast_nil (by decide)

theorem pcp128_od13_s0 :
    OnRect 1018 1021 2525 2530 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp128_alpha 48 1 13
        56 4 192 4) :=
  pcp128_oddSeg 13 56 4 (by decide) 192 4 (by decide)
    pcp128_od13_s0_boxes rfl pcp128_od13_s0_ok

theorem pcp128_od14_s0_0 :
    pcp128_odBoxOk 14
      ⟨60, 61, 4, 33, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp128_od14_s0_1 :
    pcp128_odBoxOk 14
      ⟨61, 62, 4, 33, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp128_od14_s0_2 :
    pcp128_odBoxOk 14
      ⟨62, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od14_s0_3 :
    pcp128_odBoxOk 14
      ⟨63, 65, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od14_s0_4 :
    pcp128_odBoxOk 14
      ⟨65, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od14_s0_5 :
    pcp128_odBoxOk 14
      ⟨67, 69, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od14_s0_6 :
    pcp128_odBoxOk 14
      ⟨69, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od14_s0_7 :
    pcp128_odBoxOk 14
      ⟨71, 73, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od14_s0_8 :
    pcp128_odBoxOk 14
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od14_s0_9 :
    pcp128_odBoxOk 14
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od14_s0_10 :
    pcp128_odBoxOk 14
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od14_s0_11 :
    pcp128_odBoxOk 14
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od14_s0_12 :
    pcp128_odBoxOk 14
      ⟨81, 85, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od14_s0_13 :
    pcp128_odBoxOk 14
      ⟨85, 89, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od14_s0_14 :
    pcp128_odBoxOk 14
      ⟨89, 93, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od14_s0_15 :
    pcp128_odBoxOk 14
      ⟨93, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od14_s0_16 :
    pcp128_odBoxOk 14
      ⟨97, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od14_s0_17 :
    pcp128_odBoxOk 14
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od14_s0_18 :
    pcp128_odBoxOk 14
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od14_s0_19 :
    pcp128_odBoxOk 14
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od14_s0_20 :
    pcp128_odBoxOk 14
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od14_s0_21 :
    pcp128_odBoxOk 14
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od14_s0_22 :
    pcp128_odBoxOk 14
      ⟨121, 125, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od14_s0_23 :
    pcp128_odBoxOk 14
      ⟨125, 133, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od14_s0_24 :
    pcp128_odBoxOk 14
      ⟨133, 141, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od14_s0_25 :
    pcp128_odBoxOk 14
      ⟨141, 149, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od14_s0_26 :
    pcp128_odBoxOk 14
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od14_s0_27 :
    pcp128_odBoxOk 14
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od14_s0_28 :
    pcp128_odBoxOk 14
      ⟨165, 173, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od14_s0_29 :
    pcp128_odBoxOk 14
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od14_s0_30 :
    pcp128_odBoxOk 14
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp128_od14_s0_boxes : List OddFastBox :=
  [⟨60, 61, 4, 33, 9, 1, true⟩, ⟨61, 62, 4, 33, 6, 1, true⟩, ⟨62, 63, 4, 33, 6, 1, false⟩,
   ⟨63, 65, 4, 33, 8, 1, false⟩, ⟨65, 67, 4, 32, 6, 1, false⟩, ⟨67, 69, 4, 32, 6, 1, false⟩,
   ⟨69, 71, 4, 31, 6, 1, false⟩, ⟨71, 73, 4, 31, 7, 0, false⟩, ⟨73, 75, 4, 30, 6, 0, false⟩,
   ⟨75, 77, 4, 30, 6, 0, false⟩, ⟨77, 79, 4, 29, 5, 0, false⟩, ⟨79, 81, 4, 29, 5, 0, false⟩,
   ⟨81, 85, 4, 28, 7, 1, false⟩, ⟨85, 89, 4, 27, 6, 1, false⟩, ⟨89, 93, 4, 26, 7, 0, false⟩,
   ⟨93, 97, 4, 25, 6, 0, false⟩, ⟨97, 101, 4, 24, 6, 0, false⟩, ⟨101, 105, 4, 23, 5, 0, false⟩,
   ⟨105, 109, 4, 22, 5, 0, false⟩, ⟨109, 113, 4, 21, 5, 0, false⟩, ⟨113, 117, 4, 20, 5, 0, false⟩,
   ⟨117, 121, 4, 19, 5, 0, false⟩, ⟨121, 125, 4, 18, 4, 0, false⟩, ⟨125, 133, 4, 17, 7, 0, false⟩,
   ⟨133, 141, 4, 15, 6, 0, false⟩, ⟨141, 149, 4, 13, 5, 0, false⟩, ⟨149, 157, 4, 11, 5, 0, false⟩,
   ⟨157, 165, 4, 9, 5, 0, false⟩, ⟨165, 173, 4, 7, 4, 0, false⟩, ⟨173, 181, 4, 5, 4, 0, false⟩,
   ⟨181, 192, 4, 3, 3, 0, false⟩]
theorem pcp128_od14_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp128_pPos pcp128_pNeg pcp128_pPosCol pcp128_pNegCol
      1018 1021 2525 2530 2000 14 48 1 192 4 60 4 pcp128_od14_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp128_od14_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od14_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od14_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od14_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od14_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od14_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od14_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od14_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od14_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od14_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od14_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od14_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od14_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od14_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od14_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od14_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od14_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od14_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od14_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od14_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od14_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od14_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od14_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od14_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od14_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od14_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od14_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od14_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od14_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od14_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od14_s0_30 <|
  checkOddSegFast_nil (by decide)

theorem pcp128_od14_s0 :
    OnRect 1018 1021 2525 2530 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp128_alpha 48 1 14
        60 4 192 4) :=
  pcp128_oddSeg 14 60 4 (by decide) 192 4 (by decide)
    pcp128_od14_s0_boxes rfl pcp128_od14_s0_ok

theorem pcp128_od15_s0_0 :
    pcp128_odBoxOk 15
      ⟨32, 33, 2, 32, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp128_od15_s0_1 :
    pcp128_odBoxOk 15
      ⟨66, 67, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od15_s0_2 :
    pcp128_odBoxOk 15
      ⟨67, 68, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od15_s0_3 :
    pcp128_odBoxOk 15
      ⟨68, 69, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od15_s0_4 :
    pcp128_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od15_s0_5 :
    pcp128_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od15_s0_6 :
    pcp128_odBoxOk 15
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od15_s0_7 :
    pcp128_odBoxOk 15
      ⟨72, 73, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od15_s0_8 :
    pcp128_odBoxOk 15
      ⟨73, 74, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od15_s0_9 :
    pcp128_odBoxOk 15
      ⟨74, 75, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od15_s0_10 :
    pcp128_odBoxOk 15
      ⟨75, 76, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od15_s0_11 :
    pcp128_odBoxOk 15
      ⟨76, 77, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od15_s0_12 :
    pcp128_odBoxOk 15
      ⟨77, 78, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od15_s0_13 :
    pcp128_odBoxOk 15
      ⟨39, 40, 2, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od15_s0_14 :
    pcp128_odBoxOk 15
      ⟨40, 41, 2, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od15_s0_15 :
    pcp128_odBoxOk 15
      ⟨41, 42, 2, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od15_s0_16 :
    pcp128_odBoxOk 15
      ⟨42, 43, 2, 27, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od15_s0_17 :
    pcp128_odBoxOk 15
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od15_s0_18 :
    pcp128_odBoxOk 15
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od15_s0_19 :
    pcp128_odBoxOk 15
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od15_s0_20 :
    pcp128_odBoxOk 15
      ⟨23, 24, 1, 25, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od15_s0_21 :
    pcp128_odBoxOk 15
      ⟨24, 25, 1, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od15_s0_22 :
    pcp128_odBoxOk 15
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od15_s0_23 :
    pcp128_odBoxOk 15
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od15_s0_24 :
    pcp128_odBoxOk 15
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od15_s0_25 :
    pcp128_odBoxOk 15
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od15_s0_26 :
    pcp128_odBoxOk 15
      ⟨29, 30, 1, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od15_s0_27 :
    pcp128_odBoxOk 15
      ⟨30, 31, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od15_s0_28 :
    pcp128_odBoxOk 15
      ⟨31, 32, 1, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od15_s0_29 :
    pcp128_odBoxOk 15
      ⟨32, 34, 1, 16, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od15_s0_30 :
    pcp128_odBoxOk 15
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od15_s0_31 :
    pcp128_odBoxOk 15
      ⟨36, 38, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od15_s0_32 :
    pcp128_odBoxOk 15
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od15_s0_33 :
    pcp128_odBoxOk 15
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od15_s0_34 :
    pcp128_odBoxOk 15
      ⟨42, 44, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od15_s0_35 :
    pcp128_odBoxOk 15
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od15_s0_36 :
    pcp128_odBoxOk 15
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp128_od15_s0_boxes : List OddFastBox :=
  [⟨32, 33, 2, 32, 8, 4, true⟩, ⟨66, 67, 4, 32, 5, 1, false⟩, ⟨67, 68, 4, 32, 5, 1, false⟩,
   ⟨68, 69, 4, 31, 5, 1, false⟩, ⟨69, 70, 4, 31, 6, 1, false⟩, ⟨70, 71, 4, 31, 6, 1, false⟩,
   ⟨71, 72, 4, 31, 6, 1, false⟩, ⟨72, 73, 4, 30, 6, 1, false⟩, ⟨73, 74, 4, 30, 6, 1, false⟩,
   ⟨74, 75, 4, 30, 5, 1, false⟩, ⟨75, 76, 4, 30, 5, 1, false⟩, ⟨76, 77, 4, 29, 5, 1, false⟩,
   ⟨77, 78, 4, 29, 5, 1, false⟩, ⟨39, 40, 2, 29, 7, 1, false⟩, ⟨40, 41, 2, 28, 6, 1, false⟩,
   ⟨41, 42, 2, 28, 5, 1, false⟩, ⟨42, 43, 2, 27, 8, 0, false⟩, ⟨43, 44, 2, 27, 6, 0, false⟩,
   ⟨44, 45, 2, 26, 5, 0, false⟩, ⟨45, 46, 2, 26, 5, 0, false⟩, ⟨23, 24, 1, 25, 8, 1, false⟩,
   ⟨24, 25, 1, 24, 7, 0, false⟩, ⟨25, 26, 1, 23, 6, 0, false⟩, ⟨26, 27, 1, 22, 5, 0, false⟩,
   ⟨27, 28, 1, 21, 5, 0, false⟩, ⟨28, 29, 1, 20, 5, 0, false⟩, ⟨29, 30, 1, 19, 4, 0, false⟩,
   ⟨30, 31, 1, 18, 4, 0, false⟩, ⟨31, 32, 1, 17, 4, 0, false⟩, ⟨32, 34, 1, 16, 8, 0, false⟩,
   ⟨34, 36, 1, 14, 6, 0, false⟩, ⟨36, 38, 1, 12, 5, 0, false⟩, ⟨38, 40, 1, 10, 5, 0, false⟩,
   ⟨40, 42, 1, 8, 5, 0, false⟩, ⟨42, 44, 1, 6, 4, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp128_od15_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp128_pPos pcp128_pNeg pcp128_pPosCol pcp128_pNegCol
      1018 1021 2525 2530 2000 15 48 1 48 1 32 2 pcp128_od15_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od15_s0_36 <|
  checkOddSegFast_nil (by decide)

theorem pcp128_od15_s0 :
    OnRect 1018 1021 2525 2530 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp128_alpha 48 1 15
        32 2 48 1) :=
  pcp128_oddSeg 15 32 2 (by decide) 48 1 (by decide)
    pcp128_od15_s0_boxes rfl pcp128_od15_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
