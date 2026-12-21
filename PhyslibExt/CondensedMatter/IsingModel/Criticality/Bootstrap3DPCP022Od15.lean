/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP022Core

/-!
# Parent Odd Continuum Chunk 15 for `[517/1000,324/625]x[11/8,2767/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp022_od19_s0_0 :
    pcp022_odBoxOk 19
      ⟨40, 41, 2, 28, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od19_s0_1 :
    pcp022_odBoxOk 19
      ⟨82, 83, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od19_s0_2 :
    pcp022_odBoxOk 19
      ⟨83, 84, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od19_s0_3 :
    pcp022_odBoxOk 19
      ⟨42, 43, 2, 27, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od19_s0_4 :
    pcp022_odBoxOk 19
      ⟨43, 44, 2, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od19_s0_5 :
    pcp022_odBoxOk 19
      ⟨44, 45, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od19_s0_6 :
    pcp022_odBoxOk 19
      ⟨45, 46, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od19_s0_7 :
    pcp022_odBoxOk 19
      ⟨46, 47, 2, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od19_s0_8 :
    pcp022_odBoxOk 19
      ⟨47, 48, 2, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od19_s0_9 :
    pcp022_odBoxOk 19
      ⟨48, 49, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od19_s0_10 :
    pcp022_odBoxOk 19
      ⟨49, 50, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od19_s0_11 :
    pcp022_odBoxOk 19
      ⟨25, 26, 1, 23, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od19_s0_12 :
    pcp022_odBoxOk 19
      ⟨26, 27, 1, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od19_s0_13 :
    pcp022_odBoxOk 19
      ⟨27, 28, 1, 21, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od19_s0_14 :
    pcp022_odBoxOk 19
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od19_s0_15 :
    pcp022_odBoxOk 19
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od19_s0_16 :
    pcp022_odBoxOk 19
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od19_s0_17 :
    pcp022_odBoxOk 19
      ⟨31, 33, 1, 17, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od19_s0_18 :
    pcp022_odBoxOk 19
      ⟨33, 35, 1, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od19_s0_19 :
    pcp022_odBoxOk 19
      ⟨35, 37, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od19_s0_20 :
    pcp022_odBoxOk 19
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od19_s0_21 :
    pcp022_odBoxOk 19
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od19_s0_22 :
    pcp022_odBoxOk 19
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od19_s0_23 :
    pcp022_odBoxOk 19
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od19_s0_24 :
    pcp022_odBoxOk 19
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp022_od19_s0_boxes : List OddFastBox :=
  [⟨40, 41, 2, 28, 8, 1, true⟩, ⟨82, 83, 4, 28, 6, 1, false⟩, ⟨83, 84, 4, 28, 6, 1, false⟩,
   ⟨42, 43, 2, 27, 8, 1, false⟩, ⟨43, 44, 2, 27, 6, 1, false⟩, ⟨44, 45, 2, 26, 6, 1, false⟩,
   ⟨45, 46, 2, 26, 6, 1, false⟩, ⟨46, 47, 2, 25, 6, 1, false⟩, ⟨47, 48, 2, 25, 6, 1, false⟩,
   ⟨48, 49, 2, 24, 6, 1, false⟩, ⟨49, 50, 2, 24, 6, 1, false⟩, ⟨25, 26, 1, 23, 8, 1, false⟩,
   ⟨26, 27, 1, 22, 7, 1, false⟩, ⟨27, 28, 1, 21, 8, 0, false⟩, ⟨28, 29, 1, 20, 6, 0, false⟩,
   ⟨29, 30, 1, 19, 6, 0, false⟩, ⟨30, 31, 1, 18, 6, 0, false⟩, ⟨31, 33, 1, 17, 8, 1, false⟩,
   ⟨33, 35, 1, 15, 7, 0, false⟩, ⟨35, 37, 1, 13, 6, 0, false⟩, ⟨37, 39, 1, 11, 6, 0, false⟩,
   ⟨39, 41, 1, 9, 6, 0, false⟩, ⟨41, 43, 1, 7, 5, 0, false⟩, ⟨43, 45, 1, 5, 4, 0, false⟩,
   ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp022_od19_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp022_pPos pcp022_pNeg pcp022_pPosCol pcp022_pNegCol
      5170 5184 13750 13835 10000 19 48 1 48 1 40 2 pcp022_od19_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp022_od19_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od19_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od19_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od19_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od19_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od19_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od19_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od19_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od19_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od19_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od19_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od19_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od19_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od19_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od19_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od19_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od19_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od19_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od19_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od19_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od19_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od19_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od19_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od19_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od19_s0_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp022_od19_s0 :
    OnRect 5170 5184 13750 13835 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp022_alpha 48 1 19
        40 2 48 1) :=
  pcp022_oddSeg 19 40 2 (by decide) 48 1 (by decide)
    pcp022_od19_s0_boxes rfl pcp022_od19_s0_ok

theorem pcp022_od20_s0_0 :
    pcp022_odBoxOk 20
      ⟨84, 85, 4, 27, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od20_s0_1 :
    pcp022_odBoxOk 20
      ⟨85, 86, 4, 27, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od20_s0_2 :
    pcp022_odBoxOk 20
      ⟨86, 87, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od20_s0_3 :
    pcp022_odBoxOk 20
      ⟨87, 89, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od20_s0_4 :
    pcp022_odBoxOk 20
      ⟨89, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od20_s0_5 :
    pcp022_odBoxOk 20
      ⟨91, 93, 4, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od20_s0_6 :
    pcp022_odBoxOk 20
      ⟨93, 95, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od20_s0_7 :
    pcp022_odBoxOk 20
      ⟨95, 97, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od20_s0_8 :
    pcp022_odBoxOk 20
      ⟨97, 99, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od20_s0_9 :
    pcp022_odBoxOk 20
      ⟨99, 101, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od20_s0_10 :
    pcp022_odBoxOk 20
      ⟨101, 103, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od20_s0_11 :
    pcp022_odBoxOk 20
      ⟨103, 107, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od20_s0_12 :
    pcp022_odBoxOk 20
      ⟨107, 111, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od20_s0_13 :
    pcp022_odBoxOk 20
      ⟨111, 115, 4, 21, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od20_s0_14 :
    pcp022_odBoxOk 20
      ⟨115, 119, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od20_s0_15 :
    pcp022_odBoxOk 20
      ⟨119, 123, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od20_s0_16 :
    pcp022_odBoxOk 20
      ⟨123, 127, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od20_s0_17 :
    pcp022_odBoxOk 20
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od20_s0_18 :
    pcp022_odBoxOk 20
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od20_s0_19 :
    pcp022_odBoxOk 20
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od20_s0_20 :
    pcp022_odBoxOk 20
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od20_s0_21 :
    pcp022_odBoxOk 20
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od20_s0_22 :
    pcp022_odBoxOk 20
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od20_s0_23 :
    pcp022_odBoxOk 20
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od20_s0_24 :
    pcp022_odBoxOk 20
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od20_s0_25 :
    pcp022_odBoxOk 20
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od20_s0_26 :
    pcp022_odBoxOk 20
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od20_s0_27 :
    pcp022_odBoxOk 20
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od20_s0_28 :
    pcp022_odBoxOk 20
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od20_s0_29 :
    pcp022_odBoxOk 20
      ⟨175, 179, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od20_s0_30 :
    pcp022_odBoxOk 20
      ⟨179, 183, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od20_s0_31 :
    pcp022_odBoxOk 20
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od20_s0_32 :
    pcp022_odBoxOk 20
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp022_od20_s0_boxes : List OddFastBox :=
  [⟨84, 85, 4, 27, 7, 1, true⟩, ⟨85, 86, 4, 27, 6, 1, true⟩, ⟨86, 87, 4, 27, 5, 1, false⟩,
   ⟨87, 89, 4, 27, 7, 1, false⟩, ⟨89, 91, 4, 26, 6, 1, false⟩, ⟨91, 93, 4, 26, 5, 1, false⟩,
   ⟨93, 95, 4, 25, 5, 1, false⟩, ⟨95, 97, 4, 25, 5, 1, false⟩, ⟨97, 99, 4, 24, 5, 1, false⟩,
   ⟨99, 101, 4, 24, 5, 1, false⟩, ⟨101, 103, 4, 23, 7, 0, false⟩, ⟨103, 107, 4, 23, 7, 1, false⟩,
   ⟨107, 111, 4, 22, 6, 1, false⟩, ⟨111, 115, 4, 21, 5, 1, false⟩, ⟨115, 119, 4, 20, 5, 1, false⟩,
   ⟨119, 123, 4, 19, 7, 0, false⟩, ⟨123, 127, 4, 18, 6, 0, false⟩, ⟨127, 131, 4, 17, 6, 0, false⟩,
   ⟨131, 135, 4, 16, 5, 0, false⟩, ⟨135, 139, 4, 15, 5, 0, false⟩, ⟨139, 143, 4, 14, 5, 0, false⟩,
   ⟨143, 147, 4, 13, 5, 0, false⟩, ⟨147, 151, 4, 12, 5, 0, false⟩, ⟨151, 155, 4, 11, 5, 0, false⟩,
   ⟨155, 159, 4, 10, 5, 0, false⟩, ⟨159, 163, 4, 9, 5, 0, false⟩, ⟨163, 167, 4, 8, 5, 0, false⟩,
   ⟨167, 171, 4, 7, 5, 0, false⟩, ⟨171, 175, 4, 6, 5, 0, false⟩, ⟨175, 179, 4, 5, 4, 0, false⟩,
   ⟨179, 183, 4, 4, 3, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp022_od20_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp022_pPos pcp022_pNeg pcp022_pPosCol pcp022_pNegCol
      5170 5184 13750 13835 10000 20 48 1 192 4 84 4 pcp022_od20_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp022_od20_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od20_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od20_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od20_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od20_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od20_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od20_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od20_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od20_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od20_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od20_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od20_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od20_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od20_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od20_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od20_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od20_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od20_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od20_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od20_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od20_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od20_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od20_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od20_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od20_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od20_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od20_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od20_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od20_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od20_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od20_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od20_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od20_s0_32 <|
  checkOddSegFast_nil (by decide)

theorem pcp022_od20_s0 :
    OnRect 5170 5184 13750 13835 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp022_alpha 48 1 20
        84 4 192 4) :=
  pcp022_oddSeg 20 84 4 (by decide) 192 4 (by decide)
    pcp022_od20_s0_boxes rfl pcp022_od20_s0_ok

theorem pcp022_od21_s0_0 :
    pcp022_odBoxOk 21
      ⟨44, 45, 2, 26, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od21_s0_1 :
    pcp022_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od21_s0_2 :
    pcp022_odBoxOk 21
      ⟨91, 93, 4, 26, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od21_s0_3 :
    pcp022_odBoxOk 21
      ⟨93, 95, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od21_s0_4 :
    pcp022_odBoxOk 21
      ⟨95, 97, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od21_s0_5 :
    pcp022_odBoxOk 21
      ⟨97, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od21_s0_6 :
    pcp022_odBoxOk 21
      ⟨99, 101, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od21_s0_7 :
    pcp022_odBoxOk 21
      ⟨101, 103, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od21_s0_8 :
    pcp022_odBoxOk 21
      ⟨103, 105, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od21_s0_9 :
    pcp022_odBoxOk 21
      ⟨105, 109, 4, 22, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od21_s0_10 :
    pcp022_odBoxOk 21
      ⟨109, 113, 4, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od21_s0_11 :
    pcp022_odBoxOk 21
      ⟨113, 117, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od21_s0_12 :
    pcp022_odBoxOk 21
      ⟨117, 121, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od21_s0_13 :
    pcp022_odBoxOk 21
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od21_s0_14 :
    pcp022_odBoxOk 21
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od21_s0_15 :
    pcp022_odBoxOk 21
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od21_s0_16 :
    pcp022_odBoxOk 21
      ⟨133, 141, 4, 15, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od21_s0_17 :
    pcp022_odBoxOk 21
      ⟨141, 149, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od21_s0_18 :
    pcp022_odBoxOk 21
      ⟨149, 157, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od21_s0_19 :
    pcp022_odBoxOk 21
      ⟨157, 165, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od21_s0_20 :
    pcp022_odBoxOk 21
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od21_s0_21 :
    pcp022_odBoxOk 21
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od21_s0_22 :
    pcp022_odBoxOk 21
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp022_od21_s0_boxes : List OddFastBox :=
  [⟨44, 45, 2, 26, 7, 1, true⟩, ⟨90, 91, 4, 26, 6, 1, false⟩, ⟨91, 93, 4, 26, 8, 1, false⟩,
   ⟨93, 95, 4, 25, 6, 1, false⟩, ⟨95, 97, 4, 25, 6, 1, false⟩, ⟨97, 99, 4, 24, 6, 1, false⟩,
   ⟨99, 101, 4, 24, 6, 1, false⟩, ⟨101, 103, 4, 23, 6, 1, false⟩, ⟨103, 105, 4, 23, 6, 1, false⟩,
   ⟨105, 109, 4, 22, 8, 1, false⟩, ⟨109, 113, 4, 21, 7, 1, false⟩, ⟨113, 117, 4, 20, 6, 1, false⟩,
   ⟨117, 121, 4, 19, 7, 0, false⟩, ⟨121, 125, 4, 18, 6, 0, false⟩, ⟨125, 129, 4, 17, 6, 0, false⟩,
   ⟨129, 133, 4, 16, 6, 0, false⟩, ⟨133, 141, 4, 15, 8, 0, false⟩, ⟨141, 149, 4, 13, 6, 0, false⟩,
   ⟨149, 157, 4, 11, 6, 0, false⟩, ⟨157, 165, 4, 9, 6, 0, false⟩, ⟨165, 173, 4, 7, 5, 0, false⟩,
   ⟨173, 181, 4, 5, 4, 0, false⟩, ⟨181, 192, 4, 3, 3, 0, false⟩]
theorem pcp022_od21_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp022_pPos pcp022_pNeg pcp022_pPosCol pcp022_pNegCol
      5170 5184 13750 13835 10000 21 48 1 192 4 44 2 pcp022_od21_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp022_od21_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od21_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od21_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od21_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od21_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od21_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od21_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od21_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od21_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od21_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od21_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od21_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od21_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od21_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od21_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od21_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od21_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od21_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od21_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od21_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od21_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od21_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od21_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp022_od21_s0 :
    OnRect 5170 5184 13750 13835 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp022_alpha 48 1 21
        44 2 192 4) :=
  pcp022_oddSeg 21 44 2 (by decide) 192 4 (by decide)
    pcp022_od21_s0_boxes rfl pcp022_od21_s0_ok

theorem pcp022_od22_s0_0 :
    pcp022_odBoxOk 22
      ⟨92, 93, 4, 25, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od22_s0_1 :
    pcp022_odBoxOk 22
      ⟨93, 95, 4, 25, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp022_od22_s0_2 :
    pcp022_odBoxOk 22
      ⟨95, 97, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od22_s0_3 :
    pcp022_odBoxOk 22
      ⟨97, 99, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od22_s0_4 :
    pcp022_odBoxOk 22
      ⟨99, 101, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od22_s0_5 :
    pcp022_odBoxOk 22
      ⟨101, 103, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od22_s0_6 :
    pcp022_odBoxOk 22
      ⟨103, 105, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od22_s0_7 :
    pcp022_odBoxOk 22
      ⟨105, 109, 4, 22, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od22_s0_8 :
    pcp022_odBoxOk 22
      ⟨109, 113, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od22_s0_9 :
    pcp022_odBoxOk 22
      ⟨113, 117, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od22_s0_10 :
    pcp022_odBoxOk 22
      ⟨117, 121, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od22_s0_11 :
    pcp022_odBoxOk 22
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od22_s0_12 :
    pcp022_odBoxOk 22
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od22_s0_13 :
    pcp022_odBoxOk 22
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od22_s0_14 :
    pcp022_odBoxOk 22
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od22_s0_15 :
    pcp022_odBoxOk 22
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od22_s0_16 :
    pcp022_odBoxOk 22
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od22_s0_17 :
    pcp022_odBoxOk 22
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od22_s0_18 :
    pcp022_odBoxOk 22
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od22_s0_19 :
    pcp022_odBoxOk 22
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od22_s0_20 :
    pcp022_odBoxOk 22
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od22_s0_21 :
    pcp022_odBoxOk 22
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od22_s0_22 :
    pcp022_odBoxOk 22
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od22_s0_23 :
    pcp022_odBoxOk 22
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od22_s0_24 :
    pcp022_odBoxOk 22
      ⟨173, 177, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od22_s0_25 :
    pcp022_odBoxOk 22
      ⟨177, 181, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od22_s0_26 :
    pcp022_odBoxOk 22
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od22_s0_27 :
    pcp022_odBoxOk 22
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp022_od22_s0_boxes : List OddFastBox :=
  [⟨92, 93, 4, 25, 7, 1, true⟩, ⟨93, 95, 4, 25, 7, 4, true⟩, ⟨95, 97, 4, 25, 7, 1, false⟩,
   ⟨97, 99, 4, 24, 5, 1, false⟩, ⟨99, 101, 4, 24, 5, 1, false⟩, ⟨101, 103, 4, 23, 5, 1, false⟩,
   ⟨103, 105, 4, 23, 5, 1, false⟩, ⟨105, 109, 4, 22, 8, 1, false⟩, ⟨109, 113, 4, 21, 6, 1, false⟩,
   ⟨113, 117, 4, 20, 6, 1, false⟩, ⟨117, 121, 4, 19, 7, 0, false⟩, ⟨121, 125, 4, 18, 6, 0, false⟩,
   ⟨125, 129, 4, 17, 5, 0, false⟩, ⟨129, 133, 4, 16, 5, 0, false⟩, ⟨133, 137, 4, 15, 5, 0, false⟩,
   ⟨137, 141, 4, 14, 5, 0, false⟩, ⟨141, 145, 4, 13, 5, 0, false⟩, ⟨145, 149, 4, 12, 5, 0, false⟩,
   ⟨149, 153, 4, 11, 5, 0, false⟩, ⟨153, 157, 4, 10, 5, 0, false⟩, ⟨157, 161, 4, 9, 5, 0, false⟩,
   ⟨161, 165, 4, 8, 5, 0, false⟩, ⟨165, 169, 4, 7, 5, 0, false⟩, ⟨169, 173, 4, 6, 5, 0, false⟩,
   ⟨173, 177, 4, 5, 4, 0, false⟩, ⟨177, 181, 4, 4, 3, 0, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩,
   ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp022_od22_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp022_pPos pcp022_pNeg pcp022_pPosCol pcp022_pNegCol
      5170 5184 13750 13835 10000 22 48 1 192 4 92 4 pcp022_od22_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp022_od22_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od22_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od22_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od22_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od22_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od22_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od22_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od22_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od22_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od22_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od22_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od22_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od22_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od22_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od22_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od22_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od22_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od22_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od22_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od22_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od22_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od22_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od22_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od22_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od22_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od22_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od22_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od22_s0_27 <|
  checkOddSegFast_nil (by decide)

theorem pcp022_od22_s0 :
    OnRect 5170 5184 13750 13835 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp022_alpha 48 1 22
        92 4 192 4) :=
  pcp022_oddSeg 22 92 4 (by decide) 192 4 (by decide)
    pcp022_od22_s0_boxes rfl pcp022_od22_s0_ok

theorem pcp022_od23_s0_0 :
    pcp022_odBoxOk 23
      ⟨48, 49, 2, 24, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od23_s0_1 :
    pcp022_odBoxOk 23
      ⟨98, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od23_s0_2 :
    pcp022_odBoxOk 23
      ⟨99, 101, 4, 24, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od23_s0_3 :
    pcp022_odBoxOk 23
      ⟨101, 103, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od23_s0_4 :
    pcp022_odBoxOk 23
      ⟨103, 105, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od23_s0_5 :
    pcp022_odBoxOk 23
      ⟨105, 107, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od23_s0_6 :
    pcp022_odBoxOk 23
      ⟨107, 109, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od23_s0_7 :
    pcp022_odBoxOk 23
      ⟨109, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od23_s0_8 :
    pcp022_odBoxOk 23
      ⟨111, 115, 4, 21, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od23_s0_9 :
    pcp022_odBoxOk 23
      ⟨115, 119, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od23_s0_10 :
    pcp022_odBoxOk 23
      ⟨119, 123, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od23_s0_11 :
    pcp022_odBoxOk 23
      ⟨123, 127, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od23_s0_12 :
    pcp022_odBoxOk 23
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od23_s0_13 :
    pcp022_odBoxOk 23
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od23_s0_14 :
    pcp022_odBoxOk 23
      ⟨135, 143, 4, 15, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od23_s0_15 :
    pcp022_odBoxOk 23
      ⟨143, 151, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od23_s0_16 :
    pcp022_odBoxOk 23
      ⟨151, 159, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od23_s0_17 :
    pcp022_odBoxOk 23
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od23_s0_18 :
    pcp022_odBoxOk 23
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od23_s0_19 :
    pcp022_odBoxOk 23
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od23_s0_20 :
    pcp022_odBoxOk 23
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp022_od23_s0_boxes : List OddFastBox :=
  [⟨48, 49, 2, 24, 6, 1, true⟩, ⟨98, 99, 4, 24, 6, 1, false⟩, ⟨99, 101, 4, 24, 8, 1, false⟩,
   ⟨101, 103, 4, 23, 6, 1, false⟩, ⟨103, 105, 4, 23, 6, 1, false⟩, ⟨105, 107, 4, 22, 6, 1, false⟩,
   ⟨107, 109, 4, 22, 6, 1, false⟩, ⟨109, 111, 4, 21, 6, 1, false⟩, ⟨111, 115, 4, 21, 8, 1, false⟩,
   ⟨115, 119, 4, 20, 7, 1, false⟩, ⟨119, 123, 4, 19, 6, 1, false⟩, ⟨123, 127, 4, 18, 7, 0, false⟩,
   ⟨127, 131, 4, 17, 6, 0, false⟩, ⟨131, 135, 4, 16, 6, 0, false⟩, ⟨135, 143, 4, 15, 8, 1, false⟩,
   ⟨143, 151, 4, 13, 7, 0, false⟩, ⟨151, 159, 4, 11, 6, 0, false⟩, ⟨159, 167, 4, 9, 6, 0, false⟩,
   ⟨167, 175, 4, 7, 5, 0, false⟩, ⟨175, 183, 4, 5, 4, 0, false⟩, ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp022_od23_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp022_pPos pcp022_pNeg pcp022_pPosCol pcp022_pNegCol
      5170 5184 13750 13835 10000 23 48 1 192 4 48 2 pcp022_od23_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp022_od23_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od23_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od23_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od23_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od23_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od23_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od23_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od23_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od23_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od23_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od23_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od23_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od23_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od23_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od23_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od23_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od23_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od23_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od23_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od23_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od23_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp022_od23_s0 :
    OnRect 5170 5184 13750 13835 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp022_alpha 48 1 23
        48 2 192 4) :=
  pcp022_oddSeg 23 48 2 (by decide) 192 4 (by decide)
    pcp022_od23_s0_boxes rfl pcp022_od23_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
