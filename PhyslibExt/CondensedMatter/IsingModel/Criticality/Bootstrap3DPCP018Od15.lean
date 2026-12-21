/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP018Core

/-!
# Parent Odd Continuum Chunk 15 for `[517/1000,324/625]x[2113/1600,133/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp018_od19_s0_0 :
    pcp018_odBoxOk 19
      ⟨40, 41, 2, 28, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od19_s0_1 :
    pcp018_odBoxOk 19
      ⟨82, 83, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od19_s0_2 :
    pcp018_odBoxOk 19
      ⟨83, 84, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od19_s0_3 :
    pcp018_odBoxOk 19
      ⟨42, 43, 2, 27, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od19_s0_4 :
    pcp018_odBoxOk 19
      ⟨43, 44, 2, 27, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od19_s0_5 :
    pcp018_odBoxOk 19
      ⟨44, 45, 2, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od19_s0_6 :
    pcp018_odBoxOk 19
      ⟨45, 46, 2, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od19_s0_7 :
    pcp018_odBoxOk 19
      ⟨46, 47, 2, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od19_s0_8 :
    pcp018_odBoxOk 19
      ⟨47, 48, 2, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od19_s0_9 :
    pcp018_odBoxOk 19
      ⟨48, 49, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od19_s0_10 :
    pcp018_odBoxOk 19
      ⟨49, 50, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od19_s0_11 :
    pcp018_odBoxOk 19
      ⟨50, 51, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od19_s0_12 :
    pcp018_odBoxOk 19
      ⟨51, 52, 2, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od19_s0_13 :
    pcp018_odBoxOk 19
      ⟨26, 27, 1, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od19_s0_14 :
    pcp018_odBoxOk 19
      ⟨27, 28, 1, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od19_s0_15 :
    pcp018_odBoxOk 19
      ⟨28, 29, 1, 20, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od19_s0_16 :
    pcp018_odBoxOk 19
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od19_s0_17 :
    pcp018_odBoxOk 19
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od19_s0_18 :
    pcp018_odBoxOk 19
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od19_s0_19 :
    pcp018_odBoxOk 19
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od19_s0_20 :
    pcp018_odBoxOk 19
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od19_s0_21 :
    pcp018_odBoxOk 19
      ⟨34, 36, 1, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od19_s0_22 :
    pcp018_odBoxOk 19
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od19_s0_23 :
    pcp018_odBoxOk 19
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od19_s0_24 :
    pcp018_odBoxOk 19
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od19_s0_25 :
    pcp018_odBoxOk 19
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od19_s0_26 :
    pcp018_odBoxOk 19
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od19_s0_27 :
    pcp018_odBoxOk 19
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp018_od19_s0_boxes : List OddFastBox :=
  [⟨40, 41, 2, 28, 10, 1, true⟩, ⟨82, 83, 4, 28, 6, 1, false⟩, ⟨83, 84, 4, 28, 6, 1, false⟩,
   ⟨42, 43, 2, 27, 8, 1, false⟩, ⟨43, 44, 2, 27, 8, 1, false⟩, ⟨44, 45, 2, 26, 7, 1, false⟩,
   ⟨45, 46, 2, 26, 7, 1, false⟩, ⟨46, 47, 2, 25, 6, 1, false⟩, ⟨47, 48, 2, 25, 6, 1, false⟩,
   ⟨48, 49, 2, 24, 6, 1, false⟩, ⟨49, 50, 2, 24, 6, 1, false⟩, ⟨50, 51, 2, 23, 6, 1, false⟩,
   ⟨51, 52, 2, 23, 5, 1, false⟩, ⟨26, 27, 1, 22, 7, 1, false⟩, ⟨27, 28, 1, 21, 6, 1, false⟩,
   ⟨28, 29, 1, 20, 8, 0, false⟩, ⟨29, 30, 1, 19, 6, 0, false⟩, ⟨30, 31, 1, 18, 6, 0, false⟩,
   ⟨31, 32, 1, 17, 6, 0, false⟩, ⟨32, 33, 1, 16, 5, 0, false⟩, ⟨33, 34, 1, 15, 5, 0, false⟩,
   ⟨34, 36, 1, 14, 7, 1, false⟩, ⟨36, 38, 1, 12, 6, 0, false⟩, ⟨38, 40, 1, 10, 6, 0, false⟩,
   ⟨40, 42, 1, 8, 5, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp018_od19_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp018_pPos pcp018_pNeg pcp018_pPosCol pcp018_pNegCol
      20680 20736 52825 53200 40000 19 48 1 48 1 40 2 pcp018_od19_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp018_od19_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od19_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od19_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od19_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od19_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od19_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od19_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od19_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od19_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od19_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od19_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od19_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od19_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od19_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od19_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od19_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od19_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od19_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od19_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od19_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od19_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od19_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od19_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od19_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od19_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od19_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od19_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od19_s0_27 <|
  checkOddSegFast_nil (by decide)

theorem pcp018_od19_s0 :
    OnRect 20680 20736 52825 53200 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp018_alpha 48 1 19
        40 2 48 1) :=
  pcp018_oddSeg 19 40 2 (by decide) 48 1 (by decide)
    pcp018_od19_s0_boxes rfl pcp018_od19_s0_ok

theorem pcp018_od20_s0_0 :
    pcp018_odBoxOk 20
      ⟨84, 85, 4, 27, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od20_s0_1 :
    pcp018_odBoxOk 20
      ⟨85, 86, 4, 27, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od20_s0_2 :
    pcp018_odBoxOk 20
      ⟨86, 87, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od20_s0_3 :
    pcp018_odBoxOk 20
      ⟨87, 89, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od20_s0_4 :
    pcp018_odBoxOk 20
      ⟨89, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od20_s0_5 :
    pcp018_odBoxOk 20
      ⟨91, 93, 4, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od20_s0_6 :
    pcp018_odBoxOk 20
      ⟨93, 95, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od20_s0_7 :
    pcp018_odBoxOk 20
      ⟨95, 97, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od20_s0_8 :
    pcp018_odBoxOk 20
      ⟨97, 99, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od20_s0_9 :
    pcp018_odBoxOk 20
      ⟨99, 101, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od20_s0_10 :
    pcp018_odBoxOk 20
      ⟨101, 103, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od20_s0_11 :
    pcp018_odBoxOk 20
      ⟨103, 105, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od20_s0_12 :
    pcp018_odBoxOk 20
      ⟨105, 109, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od20_s0_13 :
    pcp018_odBoxOk 20
      ⟨109, 113, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od20_s0_14 :
    pcp018_odBoxOk 20
      ⟨113, 117, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od20_s0_15 :
    pcp018_odBoxOk 20
      ⟨117, 121, 4, 19, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od20_s0_16 :
    pcp018_odBoxOk 20
      ⟨121, 125, 4, 18, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od20_s0_17 :
    pcp018_odBoxOk 20
      ⟨125, 129, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od20_s0_18 :
    pcp018_odBoxOk 20
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od20_s0_19 :
    pcp018_odBoxOk 20
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od20_s0_20 :
    pcp018_odBoxOk 20
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od20_s0_21 :
    pcp018_odBoxOk 20
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od20_s0_22 :
    pcp018_odBoxOk 20
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od20_s0_23 :
    pcp018_odBoxOk 20
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od20_s0_24 :
    pcp018_odBoxOk 20
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od20_s0_25 :
    pcp018_odBoxOk 20
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od20_s0_26 :
    pcp018_odBoxOk 20
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od20_s0_27 :
    pcp018_odBoxOk 20
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od20_s0_28 :
    pcp018_odBoxOk 20
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od20_s0_29 :
    pcp018_odBoxOk 20
      ⟨173, 177, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od20_s0_30 :
    pcp018_odBoxOk 20
      ⟨177, 181, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od20_s0_31 :
    pcp018_odBoxOk 20
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od20_s0_32 :
    pcp018_odBoxOk 20
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp018_od20_s0_boxes : List OddFastBox :=
  [⟨84, 85, 4, 27, 7, 1, true⟩, ⟨85, 86, 4, 27, 6, 1, true⟩, ⟨86, 87, 4, 27, 5, 1, false⟩,
   ⟨87, 89, 4, 27, 7, 1, false⟩, ⟨89, 91, 4, 26, 6, 1, false⟩, ⟨91, 93, 4, 26, 5, 1, false⟩,
   ⟨93, 95, 4, 25, 5, 1, false⟩, ⟨95, 97, 4, 25, 5, 1, false⟩, ⟨97, 99, 4, 24, 5, 1, false⟩,
   ⟨99, 101, 4, 24, 5, 1, false⟩, ⟨101, 103, 4, 23, 5, 1, false⟩, ⟨103, 105, 4, 23, 7, 0, false⟩,
   ⟨105, 109, 4, 22, 7, 1, false⟩, ⟨109, 113, 4, 21, 6, 1, false⟩, ⟨113, 117, 4, 20, 6, 1, false⟩,
   ⟨117, 121, 4, 19, 5, 1, false⟩, ⟨121, 125, 4, 18, 5, 1, false⟩, ⟨125, 129, 4, 17, 7, 0, false⟩,
   ⟨129, 133, 4, 16, 6, 0, false⟩, ⟨133, 137, 4, 15, 6, 0, false⟩, ⟨137, 141, 4, 14, 5, 0, false⟩,
   ⟨141, 145, 4, 13, 5, 0, false⟩, ⟨145, 149, 4, 12, 5, 0, false⟩, ⟨149, 153, 4, 11, 5, 0, false⟩,
   ⟨153, 157, 4, 10, 5, 0, false⟩, ⟨157, 161, 4, 9, 5, 0, false⟩, ⟨161, 165, 4, 8, 5, 0, false⟩,
   ⟨165, 169, 4, 7, 5, 0, false⟩, ⟨169, 173, 4, 6, 5, 0, false⟩, ⟨173, 177, 4, 5, 4, 0, false⟩,
   ⟨177, 181, 4, 4, 3, 0, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp018_od20_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp018_pPos pcp018_pNeg pcp018_pPosCol pcp018_pNegCol
      20680 20736 52825 53200 40000 20 48 1 192 4 84 4 pcp018_od20_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp018_od20_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od20_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od20_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od20_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od20_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od20_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od20_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od20_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od20_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od20_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od20_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od20_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od20_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od20_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od20_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od20_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od20_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od20_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od20_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od20_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od20_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od20_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od20_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od20_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od20_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od20_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od20_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od20_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od20_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od20_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od20_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od20_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od20_s0_32 <|
  checkOddSegFast_nil (by decide)

theorem pcp018_od20_s0 :
    OnRect 20680 20736 52825 53200 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp018_alpha 48 1 20
        84 4 192 4) :=
  pcp018_oddSeg 20 84 4 (by decide) 192 4 (by decide)
    pcp018_od20_s0_boxes rfl pcp018_od20_s0_ok

theorem pcp018_od21_s0_0 :
    pcp018_odBoxOk 21
      ⟨44, 45, 2, 26, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od21_s0_1 :
    pcp018_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od21_s0_2 :
    pcp018_odBoxOk 21
      ⟨91, 93, 4, 26, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od21_s0_3 :
    pcp018_odBoxOk 21
      ⟨93, 95, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od21_s0_4 :
    pcp018_odBoxOk 21
      ⟨95, 97, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od21_s0_5 :
    pcp018_odBoxOk 21
      ⟨97, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od21_s0_6 :
    pcp018_odBoxOk 21
      ⟨99, 101, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od21_s0_7 :
    pcp018_odBoxOk 21
      ⟨101, 103, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od21_s0_8 :
    pcp018_odBoxOk 21
      ⟨103, 105, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od21_s0_9 :
    pcp018_odBoxOk 21
      ⟨105, 107, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od21_s0_10 :
    pcp018_odBoxOk 21
      ⟨107, 109, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od21_s0_11 :
    pcp018_odBoxOk 21
      ⟨109, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od21_s0_12 :
    pcp018_odBoxOk 21
      ⟨111, 115, 4, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od21_s0_13 :
    pcp018_odBoxOk 21
      ⟨115, 119, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od21_s0_14 :
    pcp018_odBoxOk 21
      ⟨119, 123, 4, 19, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od21_s0_15 :
    pcp018_odBoxOk 21
      ⟨123, 127, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od21_s0_16 :
    pcp018_odBoxOk 21
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od21_s0_17 :
    pcp018_odBoxOk 21
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od21_s0_18 :
    pcp018_odBoxOk 21
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od21_s0_19 :
    pcp018_odBoxOk 21
      ⟨139, 147, 4, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od21_s0_20 :
    pcp018_odBoxOk 21
      ⟨147, 155, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od21_s0_21 :
    pcp018_odBoxOk 21
      ⟨155, 163, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od21_s0_22 :
    pcp018_odBoxOk 21
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od21_s0_23 :
    pcp018_odBoxOk 21
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od21_s0_24 :
    pcp018_odBoxOk 21
      ⟨179, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp018_od21_s0_boxes : List OddFastBox :=
  [⟨44, 45, 2, 26, 8, 1, true⟩, ⟨90, 91, 4, 26, 6, 1, false⟩, ⟨91, 93, 4, 26, 8, 1, false⟩,
   ⟨93, 95, 4, 25, 7, 1, false⟩, ⟨95, 97, 4, 25, 7, 1, false⟩, ⟨97, 99, 4, 24, 6, 1, false⟩,
   ⟨99, 101, 4, 24, 6, 1, false⟩, ⟨101, 103, 4, 23, 6, 1, false⟩, ⟨103, 105, 4, 23, 6, 1, false⟩,
   ⟨105, 107, 4, 22, 6, 1, false⟩, ⟨107, 109, 4, 22, 6, 1, false⟩, ⟨109, 111, 4, 21, 6, 1, false⟩,
   ⟨111, 115, 4, 21, 7, 1, false⟩, ⟨115, 119, 4, 20, 6, 1, false⟩, ⟨119, 123, 4, 19, 8, 0, false⟩,
   ⟨123, 127, 4, 18, 6, 0, false⟩, ⟨127, 131, 4, 17, 6, 0, false⟩, ⟨131, 135, 4, 16, 6, 0, false⟩,
   ⟨135, 139, 4, 15, 5, 0, false⟩, ⟨139, 147, 4, 14, 7, 1, false⟩, ⟨147, 155, 4, 12, 6, 0, false⟩,
   ⟨155, 163, 4, 10, 6, 0, false⟩, ⟨163, 171, 4, 8, 6, 0, false⟩, ⟨171, 179, 4, 6, 5, 0, false⟩,
   ⟨179, 192, 4, 4, 4, 0, false⟩]
theorem pcp018_od21_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp018_pPos pcp018_pNeg pcp018_pPosCol pcp018_pNegCol
      20680 20736 52825 53200 40000 21 48 1 192 4 44 2 pcp018_od21_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp018_od21_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od21_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od21_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od21_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od21_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od21_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od21_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od21_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od21_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od21_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od21_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od21_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od21_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od21_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od21_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od21_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od21_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od21_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od21_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od21_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od21_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od21_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od21_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od21_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od21_s0_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp018_od21_s0 :
    OnRect 20680 20736 52825 53200 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp018_alpha 48 1 21
        44 2 192 4) :=
  pcp018_oddSeg 21 44 2 (by decide) 192 4 (by decide)
    pcp018_od21_s0_boxes rfl pcp018_od21_s0_ok

theorem pcp018_od22_s0_0 :
    pcp018_odBoxOk 22
      ⟨92, 93, 4, 25, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od22_s0_1 :
    pcp018_odBoxOk 22
      ⟨93, 95, 4, 25, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp018_od22_s0_2 :
    pcp018_odBoxOk 22
      ⟨95, 97, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od22_s0_3 :
    pcp018_odBoxOk 22
      ⟨97, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od22_s0_4 :
    pcp018_odBoxOk 22
      ⟨99, 101, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od22_s0_5 :
    pcp018_odBoxOk 22
      ⟨101, 103, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od22_s0_6 :
    pcp018_odBoxOk 22
      ⟨103, 105, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od22_s0_7 :
    pcp018_odBoxOk 22
      ⟨105, 107, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od22_s0_8 :
    pcp018_odBoxOk 22
      ⟨107, 111, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od22_s0_9 :
    pcp018_odBoxOk 22
      ⟨111, 115, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od22_s0_10 :
    pcp018_odBoxOk 22
      ⟨115, 119, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od22_s0_11 :
    pcp018_odBoxOk 22
      ⟨119, 123, 4, 19, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od22_s0_12 :
    pcp018_odBoxOk 22
      ⟨123, 127, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od22_s0_13 :
    pcp018_odBoxOk 22
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od22_s0_14 :
    pcp018_odBoxOk 22
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od22_s0_15 :
    pcp018_odBoxOk 22
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od22_s0_16 :
    pcp018_odBoxOk 22
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od22_s0_17 :
    pcp018_odBoxOk 22
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od22_s0_18 :
    pcp018_odBoxOk 22
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od22_s0_19 :
    pcp018_odBoxOk 22
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od22_s0_20 :
    pcp018_odBoxOk 22
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od22_s0_21 :
    pcp018_odBoxOk 22
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od22_s0_22 :
    pcp018_odBoxOk 22
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od22_s0_23 :
    pcp018_odBoxOk 22
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od22_s0_24 :
    pcp018_odBoxOk 22
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od22_s0_25 :
    pcp018_odBoxOk 22
      ⟨175, 179, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od22_s0_26 :
    pcp018_odBoxOk 22
      ⟨179, 183, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od22_s0_27 :
    pcp018_odBoxOk 22
      ⟨183, 191, 4, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od22_s0_28 :
    pcp018_odBoxOk 22
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp018_od22_s0_boxes : List OddFastBox :=
  [⟨92, 93, 4, 25, 7, 1, true⟩, ⟨93, 95, 4, 25, 8, 4, true⟩, ⟨95, 97, 4, 25, 7, 1, false⟩,
   ⟨97, 99, 4, 24, 6, 1, false⟩, ⟨99, 101, 4, 24, 5, 1, false⟩, ⟨101, 103, 4, 23, 5, 1, false⟩,
   ⟨103, 105, 4, 23, 5, 1, false⟩, ⟨105, 107, 4, 22, 5, 1, false⟩, ⟨107, 111, 4, 22, 7, 1, false⟩,
   ⟨111, 115, 4, 21, 6, 1, false⟩, ⟨115, 119, 4, 20, 6, 1, false⟩, ⟨119, 123, 4, 19, 5, 1, false⟩,
   ⟨123, 127, 4, 18, 7, 0, false⟩, ⟨127, 131, 4, 17, 6, 0, false⟩, ⟨131, 135, 4, 16, 6, 0, false⟩,
   ⟨135, 139, 4, 15, 5, 0, false⟩, ⟨139, 143, 4, 14, 5, 0, false⟩, ⟨143, 147, 4, 13, 5, 0, false⟩,
   ⟨147, 151, 4, 12, 5, 0, false⟩, ⟨151, 155, 4, 11, 5, 0, false⟩, ⟨155, 159, 4, 10, 5, 0, false⟩,
   ⟨159, 163, 4, 9, 5, 0, false⟩, ⟨163, 167, 4, 8, 5, 0, false⟩, ⟨167, 171, 4, 7, 5, 0, false⟩,
   ⟨171, 175, 4, 6, 5, 0, false⟩, ⟨175, 179, 4, 5, 4, 0, false⟩, ⟨179, 183, 4, 4, 3, 0, false⟩,
   ⟨183, 191, 4, 3, 3, 1, false⟩, ⟨191, 192, 4, 1, 1, 0, false⟩]
theorem pcp018_od22_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp018_pPos pcp018_pNeg pcp018_pPosCol pcp018_pNegCol
      20680 20736 52825 53200 40000 22 48 1 192 4 92 4 pcp018_od22_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp018_od22_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od22_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od22_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od22_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od22_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od22_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od22_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od22_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od22_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od22_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od22_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od22_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od22_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od22_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od22_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od22_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od22_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od22_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od22_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od22_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od22_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od22_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od22_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od22_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od22_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od22_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od22_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od22_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od22_s0_28 <|
  checkOddSegFast_nil (by decide)

theorem pcp018_od22_s0 :
    OnRect 20680 20736 52825 53200 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp018_alpha 48 1 22
        92 4 192 4) :=
  pcp018_oddSeg 22 92 4 (by decide) 192 4 (by decide)
    pcp018_od22_s0_boxes rfl pcp018_od22_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
