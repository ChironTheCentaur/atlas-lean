/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP042Core

/-!
# Parent Odd Continuum Chunk 13 for `[2057/4000,103/200]x[4281/3200,4311/3200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp042_od19_s0_0 :
    pcp042_odBoxOk 19
      ⟨40, 41, 2, 28, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od19_s0_1 :
    pcp042_odBoxOk 19
      ⟨82, 83, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od19_s0_2 :
    pcp042_odBoxOk 19
      ⟨83, 85, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od19_s0_3 :
    pcp042_odBoxOk 19
      ⟨85, 87, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od19_s0_4 :
    pcp042_odBoxOk 19
      ⟨87, 89, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od19_s0_5 :
    pcp042_odBoxOk 19
      ⟨89, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od19_s0_6 :
    pcp042_odBoxOk 19
      ⟨91, 93, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od19_s0_7 :
    pcp042_odBoxOk 19
      ⟨93, 95, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od19_s0_8 :
    pcp042_odBoxOk 19
      ⟨95, 97, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od19_s0_9 :
    pcp042_odBoxOk 19
      ⟨97, 101, 4, 24, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od19_s0_10 :
    pcp042_odBoxOk 19
      ⟨101, 105, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od19_s0_11 :
    pcp042_odBoxOk 19
      ⟨105, 109, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od19_s0_12 :
    pcp042_odBoxOk 19
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od19_s0_13 :
    pcp042_odBoxOk 19
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od19_s0_14 :
    pcp042_odBoxOk 19
      ⟨117, 125, 4, 19, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od19_s0_15 :
    pcp042_odBoxOk 19
      ⟨125, 133, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od19_s0_16 :
    pcp042_odBoxOk 19
      ⟨133, 141, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od19_s0_17 :
    pcp042_odBoxOk 19
      ⟨141, 149, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od19_s0_18 :
    pcp042_odBoxOk 19
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od19_s0_19 :
    pcp042_odBoxOk 19
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od19_s0_20 :
    pcp042_odBoxOk 19
      ⟨165, 181, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od19_s0_21 :
    pcp042_odBoxOk 19
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp042_od19_s0_boxes : List OddFastBox :=
  [⟨40, 41, 2, 28, 7, 1, true⟩, ⟨82, 83, 4, 28, 5, 1, false⟩, ⟨83, 85, 4, 28, 6, 1, false⟩,
   ⟨85, 87, 4, 27, 6, 1, false⟩, ⟨87, 89, 4, 27, 6, 1, false⟩, ⟨89, 91, 4, 26, 6, 1, false⟩,
   ⟨91, 93, 4, 26, 6, 1, false⟩, ⟨93, 95, 4, 25, 6, 1, false⟩, ⟨95, 97, 4, 25, 6, 1, false⟩,
   ⟨97, 101, 4, 24, 8, 1, false⟩, ⟨101, 105, 4, 23, 6, 1, false⟩, ⟨105, 109, 4, 22, 6, 1, false⟩,
   ⟨109, 113, 4, 21, 6, 0, false⟩, ⟨113, 117, 4, 20, 6, 0, false⟩, ⟨117, 125, 4, 19, 8, 1, false⟩,
   ⟨125, 133, 4, 17, 6, 0, false⟩, ⟨133, 141, 4, 15, 6, 0, false⟩, ⟨141, 149, 4, 13, 5, 0, false⟩,
   ⟨149, 157, 4, 11, 5, 0, false⟩, ⟨157, 165, 4, 9, 5, 0, false⟩, ⟨165, 181, 4, 7, 6, 0, false⟩,
   ⟨181, 192, 4, 3, 3, 0, false⟩]
theorem pcp042_od19_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 19 48 1 192 4 40 2 pcp042_od19_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od19_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od19_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od19_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od19_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od19_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od19_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od19_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od19_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od19_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od19_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od19_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od19_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od19_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od19_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od19_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od19_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od19_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od19_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od19_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od19_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od19_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od19_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od19_s0 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 19
        40 2 192 4) :=
  pcp042_oddSeg 19 40 2 (by decide) 192 4 (by decide)
    pcp042_od19_s0_boxes rfl pcp042_od19_s0_ok

theorem pcp042_od20_s0_0 :
    pcp042_odBoxOk 20
      ⟨42, 43, 2, 27, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp042_od20_s0_1 :
    pcp042_odBoxOk 20
      ⟨43, 44, 2, 27, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od20_s0_2 :
    pcp042_odBoxOk 20
      ⟨44, 45, 2, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od20_s0_3 :
    pcp042_odBoxOk 20
      ⟨45, 46, 2, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od20_s0_4 :
    pcp042_odBoxOk 20
      ⟨46, 47, 2, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od20_s0_5 :
    pcp042_odBoxOk 20
      ⟨47, 49, 2, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od20_s0_6 :
    pcp042_odBoxOk 20
      ⟨49, 51, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od20_s0_7 :
    pcp042_odBoxOk 20
      ⟨51, 53, 2, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od20_s0_8 :
    pcp042_odBoxOk 20
      ⟨53, 55, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od20_s0_9 :
    pcp042_odBoxOk 20
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od20_s0_10 :
    pcp042_odBoxOk 20
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od20_s0_11 :
    pcp042_odBoxOk 20
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od20_s0_12 :
    pcp042_odBoxOk 20
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od20_s0_13 :
    pcp042_odBoxOk 20
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od20_s0_14 :
    pcp042_odBoxOk 20
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od20_s0_15 :
    pcp042_odBoxOk 20
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od20_s0_16 :
    pcp042_odBoxOk 20
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od20_s0_17 :
    pcp042_odBoxOk 20
      ⟨71, 73, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od20_s0_18 :
    pcp042_odBoxOk 20
      ⟨73, 77, 2, 12, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od20_s0_19 :
    pcp042_odBoxOk 20
      ⟨77, 81, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od20_s0_20 :
    pcp042_odBoxOk 20
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od20_s0_21 :
    pcp042_odBoxOk 20
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od20_s0_22 :
    pcp042_odBoxOk 20
      ⟨178, 185, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od20_s0_23 :
    pcp042_odBoxOk 20
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp042_od20_s0_boxes : List OddFastBox :=
  [⟨42, 43, 2, 27, 7, 4, true⟩, ⟨43, 44, 2, 27, 8, 1, false⟩, ⟨44, 45, 2, 26, 5, 1, false⟩,
   ⟨45, 46, 2, 26, 5, 1, false⟩, ⟨46, 47, 2, 25, 5, 1, false⟩, ⟨47, 49, 2, 25, 7, 1, false⟩,
   ⟨49, 51, 2, 24, 6, 1, false⟩, ⟨51, 53, 2, 23, 5, 1, false⟩, ⟨53, 55, 2, 22, 7, 0, false⟩,
   ⟨55, 57, 2, 21, 6, 0, false⟩, ⟨57, 59, 2, 20, 5, 0, false⟩, ⟨59, 61, 2, 19, 5, 0, false⟩,
   ⟨61, 63, 2, 18, 5, 0, false⟩, ⟨63, 65, 2, 17, 5, 0, false⟩, ⟨65, 67, 2, 16, 5, 0, false⟩,
   ⟨67, 69, 2, 15, 5, 0, false⟩, ⟨69, 71, 2, 14, 5, 0, false⟩, ⟨71, 73, 2, 13, 4, 0, false⟩,
   ⟨73, 77, 2, 12, 6, 1, false⟩, ⟨77, 81, 2, 10, 6, 0, false⟩, ⟨81, 85, 2, 8, 5, 0, false⟩,
   ⟨85, 89, 2, 6, 5, 0, false⟩, ⟨178, 185, 4, 4, 3, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp042_od20_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 20 48 1 192 4 42 2 pcp042_od20_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od20_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od20_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od20_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od20_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od20_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od20_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od20_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od20_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od20_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od20_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od20_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od20_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od20_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od20_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od20_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od20_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od20_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od20_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od20_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od20_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od20_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od20_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od20_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od20_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od20_s0 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 20
        42 2 192 4) :=
  pcp042_oddSeg 20 42 2 (by decide) 192 4 (by decide)
    pcp042_od20_s0_boxes rfl pcp042_od20_s0_ok

theorem pcp042_od21_s0_0 :
    pcp042_odBoxOk 21
      ⟨44, 45, 2, 26, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od21_s0_1 :
    pcp042_odBoxOk 21
      ⟨90, 91, 4, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od21_s0_2 :
    pcp042_odBoxOk 21
      ⟨91, 93, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od21_s0_3 :
    pcp042_odBoxOk 21
      ⟨93, 95, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od21_s0_4 :
    pcp042_odBoxOk 21
      ⟨95, 97, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od21_s0_5 :
    pcp042_odBoxOk 21
      ⟨97, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od21_s0_6 :
    pcp042_odBoxOk 21
      ⟨99, 101, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od21_s0_7 :
    pcp042_odBoxOk 21
      ⟨101, 103, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od21_s0_8 :
    pcp042_odBoxOk 21
      ⟨103, 105, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od21_s0_9 :
    pcp042_odBoxOk 21
      ⟨105, 109, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od21_s0_10 :
    pcp042_odBoxOk 21
      ⟨109, 113, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od21_s0_11 :
    pcp042_odBoxOk 21
      ⟨113, 117, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od21_s0_12 :
    pcp042_odBoxOk 21
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od21_s0_13 :
    pcp042_odBoxOk 21
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od21_s0_14 :
    pcp042_odBoxOk 21
      ⟨125, 133, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od21_s0_15 :
    pcp042_odBoxOk 21
      ⟨133, 141, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od21_s0_16 :
    pcp042_odBoxOk 21
      ⟨141, 149, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od21_s0_17 :
    pcp042_odBoxOk 21
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od21_s0_18 :
    pcp042_odBoxOk 21
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od21_s0_19 :
    pcp042_odBoxOk 21
      ⟨165, 173, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od21_s0_20 :
    pcp042_odBoxOk 21
      ⟨173, 189, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od21_s0_21 :
    pcp042_odBoxOk 21
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp042_od21_s0_boxes : List OddFastBox :=
  [⟨44, 45, 2, 26, 6, 1, true⟩, ⟨90, 91, 4, 26, 5, 1, false⟩, ⟨91, 93, 4, 26, 6, 1, false⟩,
   ⟨93, 95, 4, 25, 6, 1, false⟩, ⟨95, 97, 4, 25, 6, 1, false⟩, ⟨97, 99, 4, 24, 6, 1, false⟩,
   ⟨99, 101, 4, 24, 6, 1, false⟩, ⟨101, 103, 4, 23, 6, 1, false⟩, ⟨103, 105, 4, 23, 6, 1, false⟩,
   ⟨105, 109, 4, 22, 7, 1, false⟩, ⟨109, 113, 4, 21, 6, 1, false⟩, ⟨113, 117, 4, 20, 6, 1, false⟩,
   ⟨117, 121, 4, 19, 6, 0, false⟩, ⟨121, 125, 4, 18, 6, 0, false⟩, ⟨125, 133, 4, 17, 7, 1, false⟩,
   ⟨133, 141, 4, 15, 6, 0, false⟩, ⟨141, 149, 4, 13, 6, 0, false⟩, ⟨149, 157, 4, 11, 5, 0, false⟩,
   ⟨157, 165, 4, 9, 5, 0, false⟩, ⟨165, 173, 4, 7, 4, 0, false⟩, ⟨173, 189, 4, 5, 5, 0, false⟩,
   ⟨189, 192, 4, 1, 1, 0, false⟩]
theorem pcp042_od21_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 21 48 1 192 4 44 2 pcp042_od21_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od21_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od21_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od21_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od21_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od21_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od21_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od21_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od21_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od21_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od21_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od21_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od21_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od21_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od21_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od21_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od21_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od21_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od21_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od21_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od21_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od21_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od21_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od21_s0 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 21
        44 2 192 4) :=
  pcp042_oddSeg 21 44 2 (by decide) 192 4 (by decide)
    pcp042_od21_s0_boxes rfl pcp042_od21_s0_ok

theorem pcp042_od22_s0_0 :
    pcp042_odBoxOk 22
      ⟨46, 47, 2, 25, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp042_od22_s0_1 :
    pcp042_odBoxOk 22
      ⟨47, 48, 2, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od22_s0_2 :
    pcp042_odBoxOk 22
      ⟨48, 49, 2, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od22_s0_3 :
    pcp042_odBoxOk 22
      ⟨49, 51, 2, 24, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od22_s0_4 :
    pcp042_odBoxOk 22
      ⟨51, 53, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od22_s0_5 :
    pcp042_odBoxOk 22
      ⟨53, 55, 2, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od22_s0_6 :
    pcp042_odBoxOk 22
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od22_s0_7 :
    pcp042_odBoxOk 22
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od22_s0_8 :
    pcp042_odBoxOk 22
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od22_s0_9 :
    pcp042_odBoxOk 22
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od22_s0_10 :
    pcp042_odBoxOk 22
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od22_s0_11 :
    pcp042_odBoxOk 22
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od22_s0_12 :
    pcp042_odBoxOk 22
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od22_s0_13 :
    pcp042_odBoxOk 22
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od22_s0_14 :
    pcp042_odBoxOk 22
      ⟨71, 75, 2, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od22_s0_15 :
    pcp042_odBoxOk 22
      ⟨75, 79, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od22_s0_16 :
    pcp042_odBoxOk 22
      ⟨79, 83, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od22_s0_17 :
    pcp042_odBoxOk 22
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od22_s0_18 :
    pcp042_odBoxOk 22
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od22_s0_19 :
    pcp042_odBoxOk 22
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp042_od22_s0_boxes : List OddFastBox :=
  [⟨46, 47, 2, 25, 7, 4, true⟩, ⟨47, 48, 2, 25, 7, 1, false⟩, ⟨48, 49, 2, 24, 5, 1, false⟩,
   ⟨49, 51, 2, 24, 9, 1, false⟩, ⟨51, 53, 2, 23, 6, 1, false⟩, ⟨53, 55, 2, 22, 5, 1, false⟩,
   ⟨55, 57, 2, 21, 6, 0, false⟩, ⟨57, 59, 2, 20, 5, 0, false⟩, ⟨59, 61, 2, 19, 5, 0, false⟩,
   ⟨61, 63, 2, 18, 5, 0, false⟩, ⟨63, 65, 2, 17, 5, 0, false⟩, ⟨65, 67, 2, 16, 5, 0, false⟩,
   ⟨67, 69, 2, 15, 5, 0, false⟩, ⟨69, 71, 2, 14, 5, 0, false⟩, ⟨71, 75, 2, 13, 7, 1, false⟩,
   ⟨75, 79, 2, 11, 7, 0, false⟩, ⟨79, 83, 2, 9, 6, 0, false⟩, ⟨83, 87, 2, 7, 5, 0, false⟩,
   ⟨87, 91, 2, 5, 5, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp042_od22_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 22 48 1 96 2 46 2 pcp042_od22_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od22_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od22_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od22_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od22_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od22_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od22_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od22_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od22_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od22_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od22_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od22_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od22_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od22_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od22_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od22_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od22_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od22_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od22_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od22_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od22_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od22_s0 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 22
        46 2 96 2) :=
  pcp042_oddSeg 22 46 2 (by decide) 96 2 (by decide)
    pcp042_od22_s0_boxes rfl pcp042_od22_s0_ok

theorem pcp042_od23_s0_0 :
    pcp042_odBoxOk 23
      ⟨48, 49, 2, 24, 8, 3, true⟩ = true := by
  decide +kernel
theorem pcp042_od23_s0_1 :
    pcp042_odBoxOk 23
      ⟨98, 99, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od23_s0_2 :
    pcp042_odBoxOk 23
      ⟨99, 101, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od23_s0_3 :
    pcp042_odBoxOk 23
      ⟨101, 103, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od23_s0_4 :
    pcp042_odBoxOk 23
      ⟨103, 105, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od23_s0_5 :
    pcp042_odBoxOk 23
      ⟨105, 109, 4, 22, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od23_s0_6 :
    pcp042_odBoxOk 23
      ⟨109, 113, 4, 21, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od23_s0_7 :
    pcp042_odBoxOk 23
      ⟨113, 117, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od23_s0_8 :
    pcp042_odBoxOk 23
      ⟨117, 121, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od23_s0_9 :
    pcp042_odBoxOk 23
      ⟨121, 125, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od23_s0_10 :
    pcp042_odBoxOk 23
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od23_s0_11 :
    pcp042_odBoxOk 23
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od23_s0_12 :
    pcp042_odBoxOk 23
      ⟨133, 141, 4, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od23_s0_13 :
    pcp042_odBoxOk 23
      ⟨141, 149, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od23_s0_14 :
    pcp042_odBoxOk 23
      ⟨149, 157, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od23_s0_15 :
    pcp042_odBoxOk 23
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od23_s0_16 :
    pcp042_odBoxOk 23
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od23_s0_17 :
    pcp042_odBoxOk 23
      ⟨173, 189, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od23_s0_18 :
    pcp042_odBoxOk 23
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp042_od23_s0_boxes : List OddFastBox :=
  [⟨48, 49, 2, 24, 8, 3, true⟩, ⟨98, 99, 4, 24, 5, 1, false⟩, ⟨99, 101, 4, 24, 6, 1, false⟩,
   ⟨101, 103, 4, 23, 6, 1, false⟩, ⟨103, 105, 4, 23, 6, 1, false⟩, ⟨105, 109, 4, 22, 8, 1, false⟩,
   ⟨109, 113, 4, 21, 8, 1, false⟩, ⟨113, 117, 4, 20, 7, 1, false⟩, ⟨117, 121, 4, 19, 6, 1, false⟩,
   ⟨121, 125, 4, 18, 6, 1, false⟩, ⟨125, 129, 4, 17, 6, 0, false⟩, ⟨129, 133, 4, 16, 6, 0, false⟩,
   ⟨133, 141, 4, 15, 7, 1, false⟩, ⟨141, 149, 4, 13, 6, 0, false⟩, ⟨149, 157, 4, 11, 6, 0, false⟩,
   ⟨157, 165, 4, 9, 5, 0, false⟩, ⟨165, 173, 4, 7, 5, 0, false⟩, ⟨173, 189, 4, 5, 5, 0, false⟩,
   ⟨189, 192, 4, 1, 1, 0, false⟩]
theorem pcp042_od23_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 23 48 1 192 4 48 2 pcp042_od23_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od23_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od23_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od23_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od23_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od23_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od23_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od23_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od23_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od23_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od23_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od23_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od23_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od23_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od23_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od23_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od23_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od23_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od23_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od23_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od23_s0 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 23
        48 2 192 4) :=
  pcp042_oddSeg 23 48 2 (by decide) 192 4 (by decide)
    pcp042_od23_s0_boxes rfl pcp042_od23_s0_ok

theorem pcp042_od24_s0_0 :
    pcp042_odBoxOk 24
      ⟨50, 51, 2, 23, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp042_od24_s0_1 :
    pcp042_odBoxOk 24
      ⟨51, 52, 2, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od24_s0_2 :
    pcp042_odBoxOk 24
      ⟨52, 53, 2, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od24_s0_3 :
    pcp042_odBoxOk 24
      ⟨53, 55, 2, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od24_s0_4 :
    pcp042_odBoxOk 24
      ⟨55, 57, 2, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od24_s0_5 :
    pcp042_odBoxOk 24
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od24_s0_6 :
    pcp042_odBoxOk 24
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od24_s0_7 :
    pcp042_odBoxOk 24
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od24_s0_8 :
    pcp042_odBoxOk 24
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od24_s0_9 :
    pcp042_odBoxOk 24
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od24_s0_10 :
    pcp042_odBoxOk 24
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od24_s0_11 :
    pcp042_odBoxOk 24
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od24_s0_12 :
    pcp042_odBoxOk 24
      ⟨71, 75, 2, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od24_s0_13 :
    pcp042_odBoxOk 24
      ⟨75, 79, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od24_s0_14 :
    pcp042_odBoxOk 24
      ⟨79, 83, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od24_s0_15 :
    pcp042_odBoxOk 24
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od24_s0_16 :
    pcp042_odBoxOk 24
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od24_s0_17 :
    pcp042_odBoxOk 24
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp042_od24_s0_boxes : List OddFastBox :=
  [⟨50, 51, 2, 23, 7, 4, true⟩, ⟨51, 52, 2, 23, 7, 1, false⟩, ⟨52, 53, 2, 22, 5, 1, false⟩,
   ⟨53, 55, 2, 22, 7, 1, false⟩, ⟨55, 57, 2, 21, 6, 1, false⟩, ⟨57, 59, 2, 20, 6, 0, false⟩,
   ⟨59, 61, 2, 19, 5, 0, false⟩, ⟨61, 63, 2, 18, 5, 0, false⟩, ⟨63, 65, 2, 17, 5, 0, false⟩,
   ⟨65, 67, 2, 16, 5, 0, false⟩, ⟨67, 69, 2, 15, 5, 0, false⟩, ⟨69, 71, 2, 14, 5, 0, false⟩,
   ⟨71, 75, 2, 13, 7, 1, false⟩, ⟨75, 79, 2, 11, 7, 0, false⟩, ⟨79, 83, 2, 9, 6, 0, false⟩,
   ⟨83, 87, 2, 7, 5, 0, false⟩, ⟨87, 91, 2, 5, 5, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp042_od24_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 24 48 1 96 2 50 2 pcp042_od24_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od24_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od24_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od24_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od24_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od24_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od24_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od24_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od24_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od24_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od24_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od24_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od24_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od24_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od24_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od24_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od24_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od24_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od24_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od24_s0 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 24
        50 2 96 2) :=
  pcp042_oddSeg 24 50 2 (by decide) 96 2 (by decide)
    pcp042_od24_s0_boxes rfl pcp042_od24_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
