/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP120Core

/-!
# Parent Odd Continuum Chunk 14 for `[1027/2000,103/200]x[21/16,263/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp120_od20_s0_0 :
    pcp120_odBoxOk 20
      ⟨84, 85, 4, 27, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp120_od20_s0_1 :
    pcp120_odBoxOk 20
      ⟨85, 87, 4, 27, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp120_od20_s0_2 :
    pcp120_odBoxOk 20
      ⟨87, 89, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od20_s0_3 :
    pcp120_odBoxOk 20
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od20_s0_4 :
    pcp120_odBoxOk 20
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od20_s0_5 :
    pcp120_odBoxOk 20
      ⟨93, 97, 4, 25, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od20_s0_6 :
    pcp120_odBoxOk 20
      ⟨97, 101, 4, 24, 10, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od20_s0_7 :
    pcp120_odBoxOk 20
      ⟨101, 105, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od20_s0_8 :
    pcp120_odBoxOk 20
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od20_s0_9 :
    pcp120_odBoxOk 20
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od20_s0_10 :
    pcp120_odBoxOk 20
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od20_s0_11 :
    pcp120_odBoxOk 20
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od20_s0_12 :
    pcp120_odBoxOk 20
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od20_s0_13 :
    pcp120_odBoxOk 20
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od20_s0_14 :
    pcp120_odBoxOk 20
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od20_s0_15 :
    pcp120_odBoxOk 20
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od20_s0_16 :
    pcp120_odBoxOk 20
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od20_s0_17 :
    pcp120_odBoxOk 20
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od20_s0_18 :
    pcp120_odBoxOk 20
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od20_s0_19 :
    pcp120_odBoxOk 20
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od20_s0_20 :
    pcp120_odBoxOk 20
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od20_s0_21 :
    pcp120_odBoxOk 20
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od20_s0_22 :
    pcp120_odBoxOk 20
      ⟨161, 165, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od20_s0_23 :
    pcp120_odBoxOk 20
      ⟨165, 173, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od20_s0_24 :
    pcp120_odBoxOk 20
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od20_s0_25 :
    pcp120_odBoxOk 20
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od20_s0_26 :
    pcp120_odBoxOk 20
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp120_od20_s0_boxes : List OddFastBox :=
  [⟨84, 85, 4, 27, 7, 1, true⟩, ⟨85, 87, 4, 27, 10, 1, true⟩, ⟨87, 89, 4, 27, 6, 1, false⟩,
   ⟨89, 91, 4, 26, 6, 0, false⟩, ⟨91, 93, 4, 26, 6, 0, false⟩, ⟨93, 97, 4, 25, 8, 1, false⟩,
   ⟨97, 101, 4, 24, 10, 0, false⟩, ⟨101, 105, 4, 23, 7, 0, false⟩, ⟨105, 109, 4, 22, 6, 0, false⟩,
   ⟨109, 113, 4, 21, 6, 0, false⟩, ⟨113, 117, 4, 20, 6, 0, false⟩, ⟨117, 121, 4, 19, 5, 0, false⟩,
   ⟨121, 125, 4, 18, 5, 0, false⟩, ⟨125, 129, 4, 17, 5, 0, false⟩, ⟨129, 133, 4, 16, 5, 0, false⟩,
   ⟨133, 137, 4, 15, 5, 0, false⟩, ⟨137, 141, 4, 14, 5, 0, false⟩, ⟨141, 145, 4, 13, 5, 0, false⟩,
   ⟨145, 149, 4, 12, 5, 0, false⟩, ⟨149, 153, 4, 11, 5, 0, false⟩, ⟨153, 157, 4, 10, 5, 0, false⟩,
   ⟨157, 161, 4, 9, 5, 0, false⟩, ⟨161, 165, 4, 8, 4, 0, false⟩, ⟨165, 173, 4, 7, 7, 0, false⟩,
   ⟨173, 181, 4, 5, 5, 0, false⟩, ⟨362, 373, 8, 3, 3, 0, false⟩, ⟨373, 384, 8, 2, 2, 0, false⟩]
theorem pcp120_od20_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp120_pPos pcp120_pNeg pcp120_pPosCol pcp120_pNegCol
      1027 1030 2625 2630 2000 20 48 1 384 8 84 4 pcp120_od20_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp120_od20_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od20_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od20_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od20_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od20_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od20_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od20_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od20_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od20_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od20_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od20_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od20_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od20_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od20_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od20_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od20_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od20_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od20_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od20_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od20_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od20_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od20_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od20_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od20_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od20_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od20_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od20_s0_26 <|
  checkOddSegFast_nil (by decide)

theorem pcp120_od20_s0 :
    OnRect 1027 1030 2625 2630 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp120_alpha 48 1 20
        84 4 384 8) :=
  pcp120_oddSeg 20 84 4 (by decide) 384 8 (by decide)
    pcp120_od20_s0_boxes rfl pcp120_od20_s0_ok

theorem pcp120_od21_s0_0 :
    pcp120_odBoxOk 21
      ⟨44, 45, 2, 26, 10, 0, true⟩ = true := by
  decide +kernel
theorem pcp120_od21_s0_1 :
    pcp120_odBoxOk 21
      ⟨90, 91, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od21_s0_2 :
    pcp120_odBoxOk 21
      ⟨91, 93, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od21_s0_3 :
    pcp120_odBoxOk 21
      ⟨93, 95, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od21_s0_4 :
    pcp120_odBoxOk 21
      ⟨95, 97, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od21_s0_5 :
    pcp120_odBoxOk 21
      ⟨97, 99, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od21_s0_6 :
    pcp120_odBoxOk 21
      ⟨99, 101, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od21_s0_7 :
    pcp120_odBoxOk 21
      ⟨101, 103, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od21_s0_8 :
    pcp120_odBoxOk 21
      ⟨103, 105, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od21_s0_9 :
    pcp120_odBoxOk 21
      ⟨105, 107, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od21_s0_10 :
    pcp120_odBoxOk 21
      ⟨107, 109, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od21_s0_11 :
    pcp120_odBoxOk 21
      ⟨109, 111, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od21_s0_12 :
    pcp120_odBoxOk 21
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od21_s0_13 :
    pcp120_odBoxOk 21
      ⟨113, 115, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od21_s0_14 :
    pcp120_odBoxOk 21
      ⟨115, 119, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od21_s0_15 :
    pcp120_odBoxOk 21
      ⟨119, 123, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od21_s0_16 :
    pcp120_odBoxOk 21
      ⟨123, 127, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od21_s0_17 :
    pcp120_odBoxOk 21
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od21_s0_18 :
    pcp120_odBoxOk 21
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od21_s0_19 :
    pcp120_odBoxOk 21
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od21_s0_20 :
    pcp120_odBoxOk 21
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od21_s0_21 :
    pcp120_odBoxOk 21
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od21_s0_22 :
    pcp120_odBoxOk 21
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od21_s0_23 :
    pcp120_odBoxOk 21
      ⟨151, 159, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od21_s0_24 :
    pcp120_odBoxOk 21
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od21_s0_25 :
    pcp120_odBoxOk 21
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od21_s0_26 :
    pcp120_odBoxOk 21
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od21_s0_27 :
    pcp120_odBoxOk 21
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp120_od21_s0_boxes : List OddFastBox :=
  [⟨44, 45, 2, 26, 10, 0, true⟩, ⟨90, 91, 4, 26, 7, 0, false⟩, ⟨91, 93, 4, 26, 7, 1, false⟩,
   ⟨93, 95, 4, 25, 6, 1, false⟩, ⟨95, 97, 4, 25, 7, 1, false⟩, ⟨97, 99, 4, 24, 7, 1, false⟩,
   ⟨99, 101, 4, 24, 7, 1, false⟩, ⟨101, 103, 4, 23, 7, 1, false⟩, ⟨103, 105, 4, 23, 6, 1, false⟩,
   ⟨105, 107, 4, 22, 6, 1, false⟩, ⟨107, 109, 4, 22, 6, 1, false⟩, ⟨109, 111, 4, 21, 7, 0, false⟩,
   ⟨111, 113, 4, 21, 6, 0, false⟩, ⟨113, 115, 4, 20, 5, 0, false⟩, ⟨115, 119, 4, 20, 7, 1, false⟩,
   ⟨119, 123, 4, 19, 7, 0, false⟩, ⟨123, 127, 4, 18, 6, 0, false⟩, ⟨127, 131, 4, 17, 6, 0, false⟩,
   ⟨131, 135, 4, 16, 5, 0, false⟩, ⟨135, 139, 4, 15, 5, 0, false⟩, ⟨139, 143, 4, 14, 5, 0, false⟩,
   ⟨143, 147, 4, 13, 5, 0, false⟩, ⟨147, 151, 4, 12, 5, 0, false⟩, ⟨151, 159, 4, 11, 7, 0, false⟩,
   ⟨159, 167, 4, 9, 6, 0, false⟩, ⟨167, 175, 4, 7, 5, 0, false⟩, ⟨175, 183, 4, 5, 5, 0, false⟩,
   ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp120_od21_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp120_pPos pcp120_pNeg pcp120_pPosCol pcp120_pNegCol
      1027 1030 2625 2630 2000 21 48 1 192 4 44 2 pcp120_od21_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp120_od21_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od21_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od21_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od21_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od21_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od21_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od21_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od21_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od21_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od21_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od21_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od21_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od21_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od21_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od21_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od21_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od21_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od21_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od21_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od21_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od21_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od21_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od21_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od21_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od21_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od21_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od21_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od21_s0_27 <|
  checkOddSegFast_nil (by decide)

theorem pcp120_od21_s0 :
    OnRect 1027 1030 2625 2630 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp120_alpha 48 1 21
        44 2 192 4) :=
  pcp120_oddSeg 21 44 2 (by decide) 192 4 (by decide)
    pcp120_od21_s0_boxes rfl pcp120_od21_s0_ok

theorem pcp120_od22_s0_0 :
    pcp120_odBoxOk 22
      ⟨46, 47, 2, 25, 9, 4, true⟩ = true := by
  decide +kernel
theorem pcp120_od22_s0_1 :
    pcp120_odBoxOk 22
      ⟨47, 48, 2, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od22_s0_2 :
    pcp120_odBoxOk 22
      ⟨48, 49, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od22_s0_3 :
    pcp120_odBoxOk 22
      ⟨49, 51, 2, 24, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od22_s0_4 :
    pcp120_odBoxOk 22
      ⟨51, 53, 2, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od22_s0_5 :
    pcp120_odBoxOk 22
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od22_s0_6 :
    pcp120_odBoxOk 22
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od22_s0_7 :
    pcp120_odBoxOk 22
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od22_s0_8 :
    pcp120_odBoxOk 22
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od22_s0_9 :
    pcp120_odBoxOk 22
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od22_s0_10 :
    pcp120_odBoxOk 22
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od22_s0_11 :
    pcp120_odBoxOk 22
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od22_s0_12 :
    pcp120_odBoxOk 22
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od22_s0_13 :
    pcp120_odBoxOk 22
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od22_s0_14 :
    pcp120_odBoxOk 22
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od22_s0_15 :
    pcp120_odBoxOk 22
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od22_s0_16 :
    pcp120_odBoxOk 22
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od22_s0_17 :
    pcp120_odBoxOk 22
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od22_s0_18 :
    pcp120_odBoxOk 22
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od22_s0_19 :
    pcp120_odBoxOk 22
      ⟨81, 85, 2, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od22_s0_20 :
    pcp120_odBoxOk 22
      ⟨85, 89, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od22_s0_21 :
    pcp120_odBoxOk 22
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od22_s0_22 :
    pcp120_odBoxOk 22
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp120_od22_s0_boxes : List OddFastBox :=
  [⟨46, 47, 2, 25, 9, 4, true⟩, ⟨47, 48, 2, 25, 7, 1, false⟩, ⟨48, 49, 2, 24, 6, 0, false⟩,
   ⟨49, 51, 2, 24, 8, 1, false⟩, ⟨51, 53, 2, 23, 7, 0, false⟩, ⟨53, 55, 2, 22, 6, 0, false⟩,
   ⟨55, 57, 2, 21, 6, 0, false⟩, ⟨57, 59, 2, 20, 5, 0, false⟩, ⟨59, 61, 2, 19, 5, 0, false⟩,
   ⟨61, 63, 2, 18, 5, 0, false⟩, ⟨63, 65, 2, 17, 5, 0, false⟩, ⟨65, 67, 2, 16, 5, 0, false⟩,
   ⟨67, 69, 2, 15, 5, 0, false⟩, ⟨69, 71, 2, 14, 5, 0, false⟩, ⟨71, 73, 2, 13, 5, 0, false⟩,
   ⟨73, 75, 2, 12, 5, 0, false⟩, ⟨75, 77, 2, 11, 5, 0, false⟩, ⟨77, 79, 2, 10, 5, 0, false⟩,
   ⟨79, 81, 2, 9, 5, 0, false⟩, ⟨81, 85, 2, 8, 7, 1, false⟩, ⟨85, 89, 2, 6, 6, 0, false⟩,
   ⟨178, 185, 4, 4, 4, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp120_od22_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp120_pPos pcp120_pNeg pcp120_pPosCol pcp120_pNegCol
      1027 1030 2625 2630 2000 22 48 1 192 4 46 2 pcp120_od22_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp120_od22_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od22_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od22_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od22_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od22_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od22_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od22_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od22_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od22_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od22_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od22_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od22_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od22_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od22_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od22_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od22_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od22_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od22_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od22_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od22_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od22_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od22_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od22_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp120_od22_s0 :
    OnRect 1027 1030 2625 2630 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp120_alpha 48 1 22
        46 2 192 4) :=
  pcp120_oddSeg 22 46 2 (by decide) 192 4 (by decide)
    pcp120_od22_s0_boxes rfl pcp120_od22_s0_ok

theorem pcp120_od23_s0_0 :
    pcp120_odBoxOk 23
      ⟨48, 49, 2, 24, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp120_od23_s0_1 :
    pcp120_odBoxOk 23
      ⟨98, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od23_s0_2 :
    pcp120_odBoxOk 23
      ⟨99, 101, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od23_s0_3 :
    pcp120_odBoxOk 23
      ⟨101, 103, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od23_s0_4 :
    pcp120_odBoxOk 23
      ⟨103, 105, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od23_s0_5 :
    pcp120_odBoxOk 23
      ⟨105, 107, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od23_s0_6 :
    pcp120_odBoxOk 23
      ⟨107, 109, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od23_s0_7 :
    pcp120_odBoxOk 23
      ⟨109, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od23_s0_8 :
    pcp120_odBoxOk 23
      ⟨111, 113, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od23_s0_9 :
    pcp120_odBoxOk 23
      ⟨113, 115, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od23_s0_10 :
    pcp120_odBoxOk 23
      ⟨115, 117, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od23_s0_11 :
    pcp120_odBoxOk 23
      ⟨117, 119, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od23_s0_12 :
    pcp120_odBoxOk 23
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od23_s0_13 :
    pcp120_odBoxOk 23
      ⟨121, 123, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od23_s0_14 :
    pcp120_odBoxOk 23
      ⟨123, 127, 4, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od23_s0_15 :
    pcp120_odBoxOk 23
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od23_s0_16 :
    pcp120_odBoxOk 23
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od23_s0_17 :
    pcp120_odBoxOk 23
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od23_s0_18 :
    pcp120_odBoxOk 23
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od23_s0_19 :
    pcp120_odBoxOk 23
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od23_s0_20 :
    pcp120_odBoxOk 23
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od23_s0_21 :
    pcp120_odBoxOk 23
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od23_s0_22 :
    pcp120_odBoxOk 23
      ⟨155, 163, 4, 10, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od23_s0_23 :
    pcp120_odBoxOk 23
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od23_s0_24 :
    pcp120_odBoxOk 23
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od23_s0_25 :
    pcp120_odBoxOk 23
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od23_s0_26 :
    pcp120_odBoxOk 23
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp120_od23_s0_boxes : List OddFastBox :=
  [⟨48, 49, 2, 24, 7, 0, true⟩, ⟨98, 99, 4, 24, 6, 0, false⟩, ⟨99, 101, 4, 24, 6, 1, false⟩,
   ⟨101, 103, 4, 23, 6, 1, false⟩, ⟨103, 105, 4, 23, 6, 1, false⟩, ⟨105, 107, 4, 22, 6, 1, false⟩,
   ⟨107, 109, 4, 22, 6, 1, false⟩, ⟨109, 111, 4, 21, 6, 1, false⟩, ⟨111, 113, 4, 21, 6, 1, false⟩,
   ⟨113, 115, 4, 20, 6, 1, false⟩, ⟨115, 117, 4, 20, 6, 1, false⟩, ⟨117, 119, 4, 19, 7, 0, false⟩,
   ⟨119, 121, 4, 19, 6, 0, false⟩, ⟨121, 123, 4, 18, 5, 0, false⟩, ⟨123, 127, 4, 18, 7, 1, false⟩,
   ⟨127, 131, 4, 17, 6, 0, false⟩, ⟨131, 135, 4, 16, 6, 0, false⟩, ⟨135, 139, 4, 15, 5, 0, false⟩,
   ⟨139, 143, 4, 14, 5, 0, false⟩, ⟨143, 147, 4, 13, 5, 0, false⟩, ⟨147, 151, 4, 12, 5, 0, false⟩,
   ⟨151, 155, 4, 11, 5, 0, false⟩, ⟨155, 163, 4, 10, 8, 0, false⟩, ⟨163, 171, 4, 8, 6, 0, false⟩,
   ⟨171, 179, 4, 6, 5, 0, false⟩, ⟨358, 371, 8, 4, 4, 0, false⟩, ⟨371, 384, 8, 2, 2, 0, false⟩]
theorem pcp120_od23_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp120_pPos pcp120_pNeg pcp120_pPosCol pcp120_pNegCol
      1027 1030 2625 2630 2000 23 48 1 384 8 48 2 pcp120_od23_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp120_od23_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od23_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od23_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od23_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od23_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od23_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od23_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od23_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od23_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od23_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od23_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od23_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od23_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od23_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od23_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od23_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od23_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od23_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od23_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od23_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od23_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od23_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od23_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od23_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od23_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od23_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od23_s0_26 <|
  checkOddSegFast_nil (by decide)

theorem pcp120_od23_s0 :
    OnRect 1027 1030 2625 2630 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp120_alpha 48 1 23
        48 2 384 8) :=
  pcp120_oddSeg 23 48 2 (by decide) 384 8 (by decide)
    pcp120_od23_s0_boxes rfl pcp120_od23_s0_ok

theorem pcp120_od24_s0_0 :
    pcp120_odBoxOk 24
      ⟨50, 51, 2, 23, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp120_od24_s0_1 :
    pcp120_odBoxOk 24
      ⟨51, 52, 2, 23, 10, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od24_s0_2 :
    pcp120_odBoxOk 24
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od24_s0_3 :
    pcp120_odBoxOk 24
      ⟨53, 55, 2, 22, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od24_s0_4 :
    pcp120_odBoxOk 24
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od24_s0_5 :
    pcp120_odBoxOk 24
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od24_s0_6 :
    pcp120_odBoxOk 24
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od24_s0_7 :
    pcp120_odBoxOk 24
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od24_s0_8 :
    pcp120_odBoxOk 24
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od24_s0_9 :
    pcp120_odBoxOk 24
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od24_s0_10 :
    pcp120_odBoxOk 24
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od24_s0_11 :
    pcp120_odBoxOk 24
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od24_s0_12 :
    pcp120_odBoxOk 24
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od24_s0_13 :
    pcp120_odBoxOk 24
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od24_s0_14 :
    pcp120_odBoxOk 24
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od24_s0_15 :
    pcp120_odBoxOk 24
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od24_s0_16 :
    pcp120_odBoxOk 24
      ⟨79, 83, 2, 9, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od24_s0_17 :
    pcp120_odBoxOk 24
      ⟨83, 87, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od24_s0_18 :
    pcp120_odBoxOk 24
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od24_s0_19 :
    pcp120_odBoxOk 24
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od24_s0_20 :
    pcp120_odBoxOk 24
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp120_od24_s0_boxes : List OddFastBox :=
  [⟨50, 51, 2, 23, 8, 4, true⟩, ⟨51, 52, 2, 23, 10, 0, false⟩, ⟨52, 53, 2, 22, 6, 0, false⟩,
   ⟨53, 55, 2, 22, 8, 0, false⟩, ⟨55, 57, 2, 21, 6, 0, false⟩, ⟨57, 59, 2, 20, 6, 0, false⟩,
   ⟨59, 61, 2, 19, 5, 0, false⟩, ⟨61, 63, 2, 18, 5, 0, false⟩, ⟨63, 65, 2, 17, 5, 0, false⟩,
   ⟨65, 67, 2, 16, 5, 0, false⟩, ⟨67, 69, 2, 15, 5, 0, false⟩, ⟨69, 71, 2, 14, 5, 0, false⟩,
   ⟨71, 73, 2, 13, 5, 0, false⟩, ⟨73, 75, 2, 12, 5, 0, false⟩, ⟨75, 77, 2, 11, 5, 0, false⟩,
   ⟨77, 79, 2, 10, 5, 0, false⟩, ⟨79, 83, 2, 9, 7, 1, false⟩, ⟨83, 87, 2, 7, 6, 0, false⟩,
   ⟨87, 91, 2, 5, 5, 0, false⟩, ⟨182, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp120_od24_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp120_pPos pcp120_pNeg pcp120_pPosCol pcp120_pNegCol
      1027 1030 2625 2630 2000 24 48 1 192 4 50 2 pcp120_od24_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp120_od24_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od24_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od24_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od24_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od24_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od24_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od24_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od24_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od24_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od24_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od24_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od24_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od24_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od24_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od24_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od24_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od24_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od24_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od24_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od24_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od24_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp120_od24_s0 :
    OnRect 1027 1030 2625 2630 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp120_alpha 48 1 24
        50 2 192 4) :=
  pcp120_oddSeg 24 50 2 (by decide) 192 4 (by decide)
    pcp120_od24_s0_boxes rfl pcp120_od24_s0_ok

theorem pcp120_od25_s0_0 :
    pcp120_odBoxOk 25
      ⟨52, 53, 2, 22, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp120_od25_s0_1 :
    pcp120_odBoxOk 25
      ⟨106, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od25_s0_2 :
    pcp120_odBoxOk 25
      ⟨107, 109, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od25_s0_3 :
    pcp120_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od25_s0_4 :
    pcp120_odBoxOk 25
      ⟨111, 113, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od25_s0_5 :
    pcp120_odBoxOk 25
      ⟨113, 115, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od25_s0_6 :
    pcp120_odBoxOk 25
      ⟨115, 117, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od25_s0_7 :
    pcp120_odBoxOk 25
      ⟨117, 119, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od25_s0_8 :
    pcp120_odBoxOk 25
      ⟨119, 121, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od25_s0_9 :
    pcp120_odBoxOk 25
      ⟨121, 123, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od25_s0_10 :
    pcp120_odBoxOk 25
      ⟨123, 125, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od25_s0_11 :
    pcp120_odBoxOk 25
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od25_s0_12 :
    pcp120_odBoxOk 25
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od25_s0_13 :
    pcp120_odBoxOk 25
      ⟨129, 133, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od25_s0_14 :
    pcp120_odBoxOk 25
      ⟨133, 137, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od25_s0_15 :
    pcp120_odBoxOk 25
      ⟨137, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od25_s0_16 :
    pcp120_odBoxOk 25
      ⟨141, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od25_s0_17 :
    pcp120_odBoxOk 25
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od25_s0_18 :
    pcp120_odBoxOk 25
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od25_s0_19 :
    pcp120_odBoxOk 25
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od25_s0_20 :
    pcp120_odBoxOk 25
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od25_s0_21 :
    pcp120_odBoxOk 25
      ⟨161, 169, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od25_s0_22 :
    pcp120_odBoxOk 25
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od25_s0_23 :
    pcp120_odBoxOk 25
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od25_s0_24 :
    pcp120_odBoxOk 25
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp120_od25_s0_boxes : List OddFastBox :=
  [⟨52, 53, 2, 22, 7, 0, true⟩, ⟨106, 107, 4, 22, 5, 0, false⟩, ⟨107, 109, 4, 22, 6, 1, false⟩,
   ⟨109, 111, 4, 21, 6, 1, false⟩, ⟨111, 113, 4, 21, 6, 1, false⟩, ⟨113, 115, 4, 20, 6, 1, false⟩,
   ⟨115, 117, 4, 20, 6, 1, false⟩, ⟨117, 119, 4, 19, 6, 1, false⟩, ⟨119, 121, 4, 19, 6, 1, false⟩,
   ⟨121, 123, 4, 18, 6, 1, false⟩, ⟨123, 125, 4, 18, 6, 1, false⟩, ⟨125, 127, 4, 17, 6, 0, false⟩,
   ⟨127, 129, 4, 17, 6, 0, false⟩, ⟨129, 133, 4, 16, 7, 1, false⟩, ⟨133, 137, 4, 15, 7, 0, false⟩,
   ⟨137, 141, 4, 14, 6, 0, false⟩, ⟨141, 145, 4, 13, 6, 0, false⟩, ⟨145, 149, 4, 12, 5, 0, false⟩,
   ⟨149, 153, 4, 11, 5, 0, false⟩, ⟨153, 157, 4, 10, 5, 0, false⟩, ⟨157, 161, 4, 9, 5, 0, false⟩,
   ⟨161, 169, 4, 8, 7, 0, false⟩, ⟨169, 177, 4, 6, 6, 0, false⟩, ⟨354, 369, 8, 4, 4, 0, false⟩,
   ⟨369, 384, 8, 2, 2, 0, false⟩]
theorem pcp120_od25_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp120_pPos pcp120_pNeg pcp120_pPosCol pcp120_pNegCol
      1027 1030 2625 2630 2000 25 48 1 384 8 52 2 pcp120_od25_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp120_od25_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od25_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od25_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od25_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od25_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od25_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od25_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od25_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od25_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od25_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od25_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od25_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od25_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od25_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od25_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od25_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od25_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od25_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od25_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od25_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od25_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od25_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od25_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od25_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od25_s0_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp120_od25_s0 :
    OnRect 1027 1030 2625 2630 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp120_alpha 48 1 25
        52 2 384 8) :=
  pcp120_oddSeg 25 52 2 (by decide) 384 8 (by decide)
    pcp120_od25_s0_boxes rfl pcp120_od25_s0_ok

theorem pcp120_od26_s0_0 :
    pcp120_odBoxOk 26
      ⟨54, 55, 2, 21, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp120_od26_s0_1 :
    pcp120_odBoxOk 26
      ⟨55, 56, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od26_s0_2 :
    pcp120_odBoxOk 26
      ⟨28, 29, 1, 20, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od26_s0_3 :
    pcp120_odBoxOk 26
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od26_s0_4 :
    pcp120_odBoxOk 26
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od26_s0_5 :
    pcp120_odBoxOk 26
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od26_s0_6 :
    pcp120_odBoxOk 26
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od26_s0_7 :
    pcp120_odBoxOk 26
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od26_s0_8 :
    pcp120_odBoxOk 26
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od26_s0_9 :
    pcp120_odBoxOk 26
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od26_s0_10 :
    pcp120_odBoxOk 26
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od26_s0_11 :
    pcp120_odBoxOk 26
      ⟨37, 39, 1, 11, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od26_s0_12 :
    pcp120_odBoxOk 26
      ⟨39, 41, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od26_s0_13 :
    pcp120_odBoxOk 26
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od26_s0_14 :
    pcp120_odBoxOk 26
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od26_s0_15 :
    pcp120_odBoxOk 26
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od26_s0_16 :
    pcp120_odBoxOk 26
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp120_od26_s0_boxes : List OddFastBox :=
  [⟨54, 55, 2, 21, 7, 4, true⟩, ⟨55, 56, 2, 21, 7, 0, false⟩, ⟨28, 29, 1, 20, 9, 1, false⟩,
   ⟨29, 30, 1, 19, 6, 0, false⟩, ⟨30, 31, 1, 18, 6, 0, false⟩, ⟨31, 32, 1, 17, 5, 0, false⟩,
   ⟨32, 33, 1, 16, 5, 0, false⟩, ⟨33, 34, 1, 15, 5, 0, false⟩, ⟨34, 35, 1, 14, 5, 0, false⟩,
   ⟨35, 36, 1, 13, 5, 0, false⟩, ⟨36, 37, 1, 12, 5, 0, false⟩, ⟨37, 39, 1, 11, 8, 1, false⟩,
   ⟨39, 41, 1, 9, 7, 0, false⟩, ⟨41, 43, 1, 7, 6, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩,
   ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp120_od26_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp120_pPos pcp120_pNeg pcp120_pPosCol pcp120_pNegCol
      1027 1030 2625 2630 2000 26 48 1 96 2 54 2 pcp120_od26_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp120_od26_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od26_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od26_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od26_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od26_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od26_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od26_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od26_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od26_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od26_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od26_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od26_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od26_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od26_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od26_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od26_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od26_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp120_od26_s0 :
    OnRect 1027 1030 2625 2630 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp120_alpha 48 1 26
        54 2 96 2) :=
  pcp120_oddSeg 26 54 2 (by decide) 96 2 (by decide)
    pcp120_od26_s0_boxes rfl pcp120_od26_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
