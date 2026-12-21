/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP106Core

/-!
# Parent Odd Continuum Chunk 7 for `[103/200,1031/2000]x[2793/2000,1397/1000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp106_od7_s0_0 :
    pcp106_odBoxOk 7
      ⟨64, 65, 8, 40, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_1 :
    pcp106_odBoxOk 7
      ⟨65, 66, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_2 :
    pcp106_odBoxOk 7
      ⟨66, 67, 8, 40, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_3 :
    pcp106_odBoxOk 7
      ⟨134, 135, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_4 :
    pcp106_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_5 :
    pcp106_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_6 :
    pcp106_odBoxOk 7
      ⟨137, 138, 16, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_7 :
    pcp106_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_8 :
    pcp106_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_9 :
    pcp106_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_10 :
    pcp106_odBoxOk 7
      ⟨279, 280, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_11 :
    pcp106_odBoxOk 7
      ⟨560, 561, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_12 :
    pcp106_odBoxOk 7
      ⟨561, 562, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_13 :
    pcp106_odBoxOk 7
      ⟨562, 563, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_14 :
    pcp106_odBoxOk 7
      ⟨563, 564, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_15 :
    pcp106_odBoxOk 7
      ⟨282, 283, 32, 40, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_16 :
    pcp106_odBoxOk 7
      ⟨283, 284, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_17 :
    pcp106_odBoxOk 7
      ⟨284, 285, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_18 :
    pcp106_odBoxOk 7
      ⟨285, 286, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_19 :
    pcp106_odBoxOk 7
      ⟨143, 144, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_20 :
    pcp106_odBoxOk 7
      ⟨144, 145, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_21 :
    pcp106_odBoxOk 7
      ⟨145, 146, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_22 :
    pcp106_odBoxOk 7
      ⟨146, 147, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_23 :
    pcp106_odBoxOk 7
      ⟨147, 149, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_24 :
    pcp106_odBoxOk 7
      ⟨149, 151, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_25 :
    pcp106_odBoxOk 7
      ⟨151, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_26 :
    pcp106_odBoxOk 7
      ⟨153, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_27 :
    pcp106_odBoxOk 7
      ⟨155, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_28 :
    pcp106_odBoxOk 7
      ⟨157, 159, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_29 :
    pcp106_odBoxOk 7
      ⟨159, 163, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_30 :
    pcp106_odBoxOk 7
      ⟨163, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_31 :
    pcp106_odBoxOk 7
      ⟨167, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_32 :
    pcp106_odBoxOk 7
      ⟨171, 175, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_33 :
    pcp106_odBoxOk 7
      ⟨175, 179, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_34 :
    pcp106_odBoxOk 7
      ⟨179, 183, 16, 37, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_35 :
    pcp106_odBoxOk 7
      ⟨183, 187, 16, 37, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_36 :
    pcp106_odBoxOk 7
      ⟨187, 191, 16, 37, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_37 :
    pcp106_odBoxOk 7
      ⟨191, 195, 16, 37, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_38 :
    pcp106_odBoxOk 7
      ⟨195, 199, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_39 :
    pcp106_odBoxOk 7
      ⟨199, 207, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_40 :
    pcp106_odBoxOk 7
      ⟨207, 215, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_41 :
    pcp106_odBoxOk 7
      ⟨215, 223, 16, 35, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_42 :
    pcp106_odBoxOk 7
      ⟨223, 231, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_43 :
    pcp106_odBoxOk 7
      ⟨231, 239, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_44 :
    pcp106_odBoxOk 7
      ⟨239, 247, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_45 :
    pcp106_odBoxOk 7
      ⟨247, 255, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_46 :
    pcp106_odBoxOk 7
      ⟨255, 263, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_47 :
    pcp106_odBoxOk 7
      ⟨263, 271, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_48 :
    pcp106_odBoxOk 7
      ⟨271, 279, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_49 :
    pcp106_odBoxOk 7
      ⟨279, 287, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_50 :
    pcp106_odBoxOk 7
      ⟨287, 295, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_51 :
    pcp106_odBoxOk 7
      ⟨295, 303, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_52 :
    pcp106_odBoxOk 7
      ⟨303, 311, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_53 :
    pcp106_odBoxOk 7
      ⟨311, 319, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_54 :
    pcp106_odBoxOk 7
      ⟨319, 327, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_55 :
    pcp106_odBoxOk 7
      ⟨327, 343, 16, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_56 :
    pcp106_odBoxOk 7
      ⟨343, 359, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_57 :
    pcp106_odBoxOk 7
      ⟨359, 375, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_58 :
    pcp106_odBoxOk 7
      ⟨375, 391, 16, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_59 :
    pcp106_odBoxOk 7
      ⟨391, 407, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_60 :
    pcp106_odBoxOk 7
      ⟨407, 423, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_61 :
    pcp106_odBoxOk 7
      ⟨423, 439, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_62 :
    pcp106_odBoxOk 7
      ⟨439, 455, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_63 :
    pcp106_odBoxOk 7
      ⟨455, 471, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_64 :
    pcp106_odBoxOk 7
      ⟨471, 487, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_65 :
    pcp106_odBoxOk 7
      ⟨487, 503, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_66 :
    pcp106_odBoxOk 7
      ⟨503, 519, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_67 :
    pcp106_odBoxOk 7
      ⟨519, 535, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_68 :
    pcp106_odBoxOk 7
      ⟨535, 551, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_69 :
    pcp106_odBoxOk 7
      ⟨551, 567, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_70 :
    pcp106_odBoxOk 7
      ⟨567, 599, 16, 13, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_71 :
    pcp106_odBoxOk 7
      ⟨599, 631, 16, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_72 :
    pcp106_odBoxOk 7
      ⟨631, 663, 16, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_73 :
    pcp106_odBoxOk 7
      ⟨663, 695, 16, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_74 :
    pcp106_odBoxOk 7
      ⟨695, 727, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od7_s0_75 :
    pcp106_odBoxOk 7
      ⟨727, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp106_od7_s0_boxes : List OddFastBox :=
  [⟨64, 65, 8, 40, 12, 1, true⟩, ⟨65, 66, 8, 40, 10, 1, true⟩, ⟨66, 67, 8, 40, 11, 1, true⟩,
   ⟨134, 135, 16, 40, 8, 1, true⟩, ⟨135, 136, 16, 40, 9, 1, true⟩,
   ⟨136, 137, 16, 40, 10, 1, false⟩, ⟨137, 138, 16, 40, 12, 1, false⟩,
   ⟨276, 277, 32, 40, 9, 1, false⟩, ⟨277, 278, 32, 40, 10, 1, false⟩,
   ⟨278, 279, 32, 40, 10, 1, false⟩, ⟨279, 280, 32, 40, 12, 1, false⟩,
   ⟨560, 561, 64, 40, 10, 1, false⟩, ⟨561, 562, 64, 40, 11, 1, false⟩,
   ⟨562, 563, 64, 40, 11, 1, false⟩, ⟨563, 564, 64, 40, 11, 1, false⟩,
   ⟨282, 283, 32, 40, 14, 1, false⟩, ⟨283, 284, 32, 40, 11, 1, false⟩,
   ⟨284, 285, 32, 40, 10, 1, false⟩, ⟨285, 286, 32, 40, 10, 1, false⟩,
   ⟨143, 144, 16, 40, 11, 1, false⟩, ⟨144, 145, 16, 39, 9, 1, false⟩,
   ⟨145, 146, 16, 39, 8, 1, false⟩, ⟨146, 147, 16, 39, 8, 1, false⟩,
   ⟨147, 149, 16, 39, 11, 1, false⟩, ⟨149, 151, 16, 39, 8, 1, false⟩,
   ⟨151, 153, 16, 39, 7, 1, false⟩, ⟨153, 155, 16, 39, 7, 1, false⟩,
   ⟨155, 157, 16, 39, 7, 1, false⟩, ⟨157, 159, 16, 39, 6, 1, false⟩,
   ⟨159, 163, 16, 39, 9, 1, false⟩, ⟨163, 167, 16, 38, 7, 1, false⟩,
   ⟨167, 171, 16, 38, 7, 1, false⟩, ⟨171, 175, 16, 38, 6, 1, false⟩,
   ⟨175, 179, 16, 38, 6, 1, false⟩, ⟨179, 183, 16, 37, 9, 0, false⟩,
   ⟨183, 187, 16, 37, 7, 0, false⟩, ⟨187, 191, 16, 37, 6, 0, false⟩,
   ⟨191, 195, 16, 37, 6, 0, false⟩, ⟨195, 199, 16, 36, 6, 0, false⟩,
   ⟨199, 207, 16, 36, 9, 1, false⟩, ⟨207, 215, 16, 36, 7, 1, false⟩,
   ⟨215, 223, 16, 35, 7, 0, false⟩, ⟨223, 231, 16, 35, 6, 0, false⟩,
   ⟨231, 239, 16, 34, 6, 0, false⟩, ⟨239, 247, 16, 34, 6, 0, false⟩,
   ⟨247, 255, 16, 33, 5, 0, false⟩, ⟨255, 263, 16, 33, 5, 0, false⟩,
   ⟨263, 271, 16, 32, 5, 0, false⟩, ⟨271, 279, 16, 32, 5, 0, false⟩,
   ⟨279, 287, 16, 31, 5, 0, false⟩, ⟨287, 295, 16, 31, 5, 0, false⟩,
   ⟨295, 303, 16, 30, 5, 0, false⟩, ⟨303, 311, 16, 30, 5, 0, false⟩,
   ⟨311, 319, 16, 29, 5, 0, false⟩, ⟨319, 327, 16, 29, 4, 0, false⟩,
   ⟨327, 343, 16, 28, 7, 1, false⟩, ⟨343, 359, 16, 27, 6, 0, false⟩,
   ⟨359, 375, 16, 26, 6, 0, false⟩, ⟨375, 391, 16, 25, 6, 0, false⟩,
   ⟨391, 407, 16, 24, 5, 0, false⟩, ⟨407, 423, 16, 23, 5, 0, false⟩,
   ⟨423, 439, 16, 22, 5, 0, false⟩, ⟨439, 455, 16, 21, 5, 0, false⟩,
   ⟨455, 471, 16, 20, 5, 0, false⟩, ⟨471, 487, 16, 19, 5, 0, false⟩,
   ⟨487, 503, 16, 18, 5, 0, false⟩, ⟨503, 519, 16, 17, 5, 0, false⟩,
   ⟨519, 535, 16, 16, 4, 0, false⟩, ⟨535, 551, 16, 15, 4, 0, false⟩,
   ⟨551, 567, 16, 14, 4, 0, false⟩, ⟨567, 599, 16, 13, 8, 0, false⟩,
   ⟨599, 631, 16, 11, 6, 0, false⟩, ⟨631, 663, 16, 9, 6, 0, false⟩,
   ⟨663, 695, 16, 7, 5, 0, false⟩, ⟨695, 727, 16, 5, 5, 0, false⟩, ⟨727, 768, 16, 3, 3, 0, false⟩]
theorem pcp106_od7_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp106_pPos pcp106_pNeg pcp106_pPosCol pcp106_pNegCol
      1030 1031 2793 2794 2000 7 48 1 768 16 64 8 pcp106_od7_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od7_s0_75 <|
  checkOddSegFast_nil (by decide)

theorem pcp106_od7_s0 :
    OnRect 1030 1031 2793 2794 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp106_alpha 48 1 7
        64 8 768 16) :=
  pcp106_oddSeg 7 64 8 (by decide) 768 16 (by decide)
    pcp106_od7_s0_boxes rfl pcp106_od7_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
