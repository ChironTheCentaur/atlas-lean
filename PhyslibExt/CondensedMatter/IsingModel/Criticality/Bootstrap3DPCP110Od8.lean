/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP110Core

/-!
# Parent Odd Continuum Chunk 8 for `[10347/20000,324/625]x[2517/2000,63/50]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp110_od8_s0_0 :
    pcp110_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_1 :
    pcp110_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_2 :
    pcp110_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_3 :
    pcp110_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_4 :
    pcp110_odBoxOk 8
      ⟨152, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_5 :
    pcp110_odBoxOk 8
      ⟨153, 155, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_6 :
    pcp110_odBoxOk 8
      ⟨155, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_7 :
    pcp110_odBoxOk 8
      ⟨157, 159, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_8 :
    pcp110_odBoxOk 8
      ⟨159, 161, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_9 :
    pcp110_odBoxOk 8
      ⟨161, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_10 :
    pcp110_odBoxOk 8
      ⟨163, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_11 :
    pcp110_odBoxOk 8
      ⟨165, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_12 :
    pcp110_odBoxOk 8
      ⟨167, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_13 :
    pcp110_odBoxOk 8
      ⟨169, 171, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_14 :
    pcp110_odBoxOk 8
      ⟨171, 173, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_15 :
    pcp110_odBoxOk 8
      ⟨173, 177, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_16 :
    pcp110_odBoxOk 8
      ⟨177, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_17 :
    pcp110_odBoxOk 8
      ⟨181, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_18 :
    pcp110_odBoxOk 8
      ⟨185, 189, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_19 :
    pcp110_odBoxOk 8
      ⟨189, 193, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_20 :
    pcp110_odBoxOk 8
      ⟨193, 197, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_21 :
    pcp110_odBoxOk 8
      ⟨197, 201, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_22 :
    pcp110_odBoxOk 8
      ⟨201, 205, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_23 :
    pcp110_odBoxOk 8
      ⟨205, 213, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_24 :
    pcp110_odBoxOk 8
      ⟨213, 221, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_25 :
    pcp110_odBoxOk 8
      ⟨221, 229, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_26 :
    pcp110_odBoxOk 8
      ⟨229, 237, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_27 :
    pcp110_odBoxOk 8
      ⟨237, 245, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_28 :
    pcp110_odBoxOk 8
      ⟨245, 253, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_29 :
    pcp110_odBoxOk 8
      ⟨253, 261, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_30 :
    pcp110_odBoxOk 8
      ⟨261, 269, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_31 :
    pcp110_odBoxOk 8
      ⟨269, 277, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_32 :
    pcp110_odBoxOk 8
      ⟨277, 293, 16, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_33 :
    pcp110_odBoxOk 8
      ⟨293, 309, 16, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_34 :
    pcp110_odBoxOk 8
      ⟨309, 325, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_35 :
    pcp110_odBoxOk 8
      ⟨325, 341, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_36 :
    pcp110_odBoxOk 8
      ⟨341, 357, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_37 :
    pcp110_odBoxOk 8
      ⟨357, 373, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_38 :
    pcp110_odBoxOk 8
      ⟨373, 389, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_39 :
    pcp110_odBoxOk 8
      ⟨389, 405, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_40 :
    pcp110_odBoxOk 8
      ⟨405, 437, 16, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_41 :
    pcp110_odBoxOk 8
      ⟨437, 469, 16, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_42 :
    pcp110_odBoxOk 8
      ⟨469, 501, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_43 :
    pcp110_odBoxOk 8
      ⟨501, 533, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_44 :
    pcp110_odBoxOk 8
      ⟨533, 565, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_45 :
    pcp110_odBoxOk 8
      ⟨565, 597, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_46 :
    pcp110_odBoxOk 8
      ⟨597, 629, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_47 :
    pcp110_odBoxOk 8
      ⟨629, 661, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_48 :
    pcp110_odBoxOk 8
      ⟨661, 693, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_49 :
    pcp110_odBoxOk 8
      ⟨693, 757, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od8_s0_50 :
    pcp110_odBoxOk 8
      ⟨757, 768, 16, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp110_od8_s0_boxes : List OddFastBox :=
  [⟨72, 73, 8, 39, 8, 1, true⟩, ⟨73, 74, 8, 39, 8, 1, true⟩, ⟨74, 75, 8, 39, 9, 1, true⟩,
   ⟨75, 76, 8, 39, 9, 1, true⟩, ⟨152, 153, 16, 39, 7, 1, false⟩, ⟨153, 155, 16, 39, 10, 1, false⟩,
   ⟨155, 157, 16, 39, 9, 1, false⟩, ⟨157, 159, 16, 39, 8, 1, false⟩,
   ⟨159, 161, 16, 39, 8, 1, false⟩, ⟨161, 163, 16, 38, 7, 1, false⟩,
   ⟨163, 165, 16, 38, 7, 1, false⟩, ⟨165, 167, 16, 38, 7, 1, false⟩,
   ⟨167, 169, 16, 38, 7, 1, false⟩, ⟨169, 171, 16, 38, 6, 1, false⟩,
   ⟨171, 173, 16, 38, 6, 1, false⟩, ⟨173, 177, 16, 38, 9, 1, false⟩,
   ⟨177, 181, 16, 37, 7, 1, false⟩, ⟨181, 185, 16, 37, 7, 1, false⟩,
   ⟨185, 189, 16, 37, 6, 1, false⟩, ⟨189, 193, 16, 37, 6, 1, false⟩,
   ⟨193, 197, 16, 36, 6, 1, false⟩, ⟨197, 201, 16, 36, 5, 1, false⟩,
   ⟨201, 205, 16, 36, 5, 1, false⟩, ⟨205, 213, 16, 36, 9, 1, false⟩,
   ⟨213, 221, 16, 35, 7, 1, false⟩, ⟨221, 229, 16, 35, 6, 1, false⟩,
   ⟨229, 237, 16, 34, 7, 0, false⟩, ⟨237, 245, 16, 34, 6, 0, false⟩,
   ⟨245, 253, 16, 33, 5, 0, false⟩, ⟨253, 261, 16, 33, 5, 0, false⟩,
   ⟨261, 269, 16, 32, 5, 0, false⟩, ⟨269, 277, 16, 32, 5, 0, false⟩,
   ⟨277, 293, 16, 31, 6, 1, false⟩, ⟨293, 309, 16, 30, 6, 0, false⟩,
   ⟨309, 325, 16, 29, 5, 0, false⟩, ⟨325, 341, 16, 28, 5, 0, false⟩,
   ⟨341, 357, 16, 27, 5, 0, false⟩, ⟨357, 373, 16, 26, 4, 0, false⟩,
   ⟨373, 389, 16, 25, 4, 0, false⟩, ⟨389, 405, 16, 24, 4, 0, false⟩,
   ⟨405, 437, 16, 23, 7, 0, false⟩, ⟨437, 469, 16, 21, 6, 0, false⟩,
   ⟨469, 501, 16, 19, 5, 0, false⟩, ⟨501, 533, 16, 17, 5, 0, false⟩,
   ⟨533, 565, 16, 15, 5, 0, false⟩, ⟨565, 597, 16, 13, 4, 0, false⟩,
   ⟨597, 629, 16, 11, 4, 0, false⟩, ⟨629, 661, 16, 9, 4, 0, false⟩,
   ⟨661, 693, 16, 7, 4, 0, false⟩, ⟨693, 757, 16, 5, 5, 0, false⟩, ⟨757, 768, 16, 1, 1, 0, false⟩]
theorem pcp110_od8_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp110_pPos pcp110_pNeg pcp110_pPosCol pcp110_pNegCol
      10347 10368 25170 25200 20000 8 48 1 768 16 72 8 pcp110_od8_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od8_s0_50 <|
  checkOddSegFast_nil (by decide)

theorem pcp110_od8_s0 :
    OnRect 10347 10368 25170 25200 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp110_alpha 48 1 8
        72 8 768 16) :=
  pcp110_oddSeg 8 72 8 (by decide) 768 16 (by decide)
    pcp110_od8_s0_boxes rfl pcp110_od8_s0_ok

theorem pcp110_od9_s0_0 :
    pcp110_odBoxOk 9
      ⟨80, 81, 8, 38, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_1 :
    pcp110_odBoxOk 9
      ⟨81, 82, 8, 38, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_2 :
    pcp110_odBoxOk 9
      ⟨82, 83, 8, 38, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_3 :
    pcp110_odBoxOk 9
      ⟨83, 84, 8, 38, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_4 :
    pcp110_odBoxOk 9
      ⟨84, 85, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_5 :
    pcp110_odBoxOk 9
      ⟨85, 86, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_6 :
    pcp110_odBoxOk 9
      ⟨86, 87, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_7 :
    pcp110_odBoxOk 9
      ⟨87, 88, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_8 :
    pcp110_odBoxOk 9
      ⟨88, 89, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_9 :
    pcp110_odBoxOk 9
      ⟨89, 91, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_10 :
    pcp110_odBoxOk 9
      ⟨91, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_11 :
    pcp110_odBoxOk 9
      ⟨93, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_12 :
    pcp110_odBoxOk 9
      ⟨95, 97, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_13 :
    pcp110_odBoxOk 9
      ⟨97, 99, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_14 :
    pcp110_odBoxOk 9
      ⟨99, 101, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_15 :
    pcp110_odBoxOk 9
      ⟨101, 103, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_16 :
    pcp110_odBoxOk 9
      ⟨103, 105, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_17 :
    pcp110_odBoxOk 9
      ⟨105, 107, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_18 :
    pcp110_odBoxOk 9
      ⟨107, 109, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_19 :
    pcp110_odBoxOk 9
      ⟨109, 113, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_20 :
    pcp110_odBoxOk 9
      ⟨113, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_21 :
    pcp110_odBoxOk 9
      ⟨117, 121, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_22 :
    pcp110_odBoxOk 9
      ⟨121, 125, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_23 :
    pcp110_odBoxOk 9
      ⟨125, 129, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_24 :
    pcp110_odBoxOk 9
      ⟨129, 133, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_25 :
    pcp110_odBoxOk 9
      ⟨133, 137, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_26 :
    pcp110_odBoxOk 9
      ⟨137, 141, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_27 :
    pcp110_odBoxOk 9
      ⟨141, 145, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_28 :
    pcp110_odBoxOk 9
      ⟨145, 149, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_29 :
    pcp110_odBoxOk 9
      ⟨149, 153, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_30 :
    pcp110_odBoxOk 9
      ⟨153, 161, 8, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_31 :
    pcp110_odBoxOk 9
      ⟨161, 169, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_32 :
    pcp110_odBoxOk 9
      ⟨169, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_33 :
    pcp110_odBoxOk 9
      ⟨177, 185, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_34 :
    pcp110_odBoxOk 9
      ⟨185, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_35 :
    pcp110_odBoxOk 9
      ⟨193, 201, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_36 :
    pcp110_odBoxOk 9
      ⟨201, 209, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_37 :
    pcp110_odBoxOk 9
      ⟨209, 217, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_38 :
    pcp110_odBoxOk 9
      ⟨217, 225, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_39 :
    pcp110_odBoxOk 9
      ⟨225, 233, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_40 :
    pcp110_odBoxOk 9
      ⟨233, 241, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_41 :
    pcp110_odBoxOk 9
      ⟨241, 257, 8, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_42 :
    pcp110_odBoxOk 9
      ⟨257, 273, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_43 :
    pcp110_odBoxOk 9
      ⟨273, 289, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_44 :
    pcp110_odBoxOk 9
      ⟨289, 305, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_45 :
    pcp110_odBoxOk 9
      ⟨305, 321, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_46 :
    pcp110_odBoxOk 9
      ⟨321, 337, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_47 :
    pcp110_odBoxOk 9
      ⟨337, 353, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_48 :
    pcp110_odBoxOk 9
      ⟨706, 737, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od9_s0_49 :
    pcp110_odBoxOk 9
      ⟨737, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp110_od9_s0_boxes : List OddFastBox :=
  [⟨80, 81, 8, 38, 8, 1, true⟩, ⟨81, 82, 8, 38, 9, 1, true⟩, ⟨82, 83, 8, 38, 12, 1, true⟩,
   ⟨83, 84, 8, 38, 10, 1, true⟩, ⟨84, 85, 8, 38, 8, 1, false⟩, ⟨85, 86, 8, 38, 7, 1, false⟩,
   ⟨86, 87, 8, 38, 7, 1, false⟩, ⟨87, 88, 8, 38, 6, 1, false⟩, ⟨88, 89, 8, 37, 6, 1, false⟩,
   ⟨89, 91, 8, 37, 8, 1, false⟩, ⟨91, 93, 8, 37, 7, 1, false⟩, ⟨93, 95, 8, 37, 6, 1, false⟩,
   ⟨95, 97, 8, 37, 6, 1, false⟩, ⟨97, 99, 8, 36, 6, 1, false⟩, ⟨99, 101, 8, 36, 6, 1, false⟩,
   ⟨101, 103, 8, 36, 5, 1, false⟩, ⟨103, 105, 8, 36, 5, 1, false⟩, ⟨105, 107, 8, 35, 5, 1, false⟩,
   ⟨107, 109, 8, 35, 7, 0, false⟩, ⟨109, 113, 8, 35, 7, 1, false⟩, ⟨113, 117, 8, 34, 6, 1, false⟩,
   ⟨117, 121, 8, 34, 6, 1, false⟩, ⟨121, 125, 8, 33, 6, 0, false⟩, ⟨125, 129, 8, 33, 6, 0, false⟩,
   ⟨129, 133, 8, 32, 5, 0, false⟩, ⟨133, 137, 8, 32, 5, 0, false⟩, ⟨137, 141, 8, 31, 5, 0, false⟩,
   ⟨141, 145, 8, 31, 5, 0, false⟩, ⟨145, 149, 8, 30, 5, 0, false⟩, ⟨149, 153, 8, 30, 4, 0, false⟩,
   ⟨153, 161, 8, 29, 7, 1, false⟩, ⟨161, 169, 8, 28, 6, 0, false⟩, ⟨169, 177, 8, 27, 5, 0, false⟩,
   ⟨177, 185, 8, 26, 5, 0, false⟩, ⟨185, 193, 8, 25, 5, 0, false⟩, ⟨193, 201, 8, 24, 5, 0, false⟩,
   ⟨201, 209, 8, 23, 4, 0, false⟩, ⟨209, 217, 8, 22, 4, 0, false⟩, ⟨217, 225, 8, 21, 4, 0, false⟩,
   ⟨225, 233, 8, 20, 4, 0, false⟩, ⟨233, 241, 8, 19, 4, 0, false⟩, ⟨241, 257, 8, 18, 6, 0, false⟩,
   ⟨257, 273, 8, 16, 5, 0, false⟩, ⟨273, 289, 8, 14, 5, 0, false⟩, ⟨289, 305, 8, 12, 5, 0, false⟩,
   ⟨305, 321, 8, 10, 5, 0, false⟩, ⟨321, 337, 8, 8, 4, 0, false⟩, ⟨337, 353, 8, 6, 4, 0, false⟩,
   ⟨706, 737, 16, 4, 4, 0, false⟩, ⟨737, 768, 16, 2, 2, 0, false⟩]
theorem pcp110_od9_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp110_pPos pcp110_pNeg pcp110_pPosCol pcp110_pNegCol
      10347 10368 25170 25200 20000 9 48 1 768 16 80 8 pcp110_od9_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od9_s0_49 <|
  checkOddSegFast_nil (by decide)

theorem pcp110_od9_s0 :
    OnRect 10347 10368 25170 25200 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp110_alpha 48 1 9
        80 8 768 16) :=
  pcp110_oddSeg 9 80 8 (by decide) 768 16 (by decide)
    pcp110_od9_s0_boxes rfl pcp110_od9_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
