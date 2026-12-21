/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP000Core

/-!
# Parent Odd Continuum Chunk 15 for `[103/200,517/1000]x[174/125,5577/4000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp000_od25_s0_0 :
    pcp000_odBoxOk 25
      ⟨52, 53, 2, 22, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od25_s0_1 :
    pcp000_odBoxOk 25
      ⟨106, 107, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od25_s0_2 :
    pcp000_odBoxOk 25
      ⟨107, 109, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od25_s0_3 :
    pcp000_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od25_s0_4 :
    pcp000_odBoxOk 25
      ⟨111, 113, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od25_s0_5 :
    pcp000_odBoxOk 25
      ⟨113, 117, 4, 20, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od25_s0_6 :
    pcp000_odBoxOk 25
      ⟨117, 121, 4, 19, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od25_s0_7 :
    pcp000_odBoxOk 25
      ⟨121, 125, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od25_s0_8 :
    pcp000_odBoxOk 25
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od25_s0_9 :
    pcp000_odBoxOk 25
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od25_s0_10 :
    pcp000_odBoxOk 25
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od25_s0_11 :
    pcp000_odBoxOk 25
      ⟨137, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od25_s0_12 :
    pcp000_odBoxOk 25
      ⟨141, 149, 4, 13, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od25_s0_13 :
    pcp000_odBoxOk 25
      ⟨149, 157, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od25_s0_14 :
    pcp000_odBoxOk 25
      ⟨157, 165, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od25_s0_15 :
    pcp000_odBoxOk 25
      ⟨165, 173, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od25_s0_16 :
    pcp000_odBoxOk 25
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od25_s0_17 :
    pcp000_odBoxOk 25
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp000_od25_s0_boxes : List OddFastBox :=
  [⟨52, 53, 2, 22, 9, 1, true⟩, ⟨106, 107, 4, 22, 6, 1, false⟩, ⟨107, 109, 4, 22, 7, 1, false⟩,
   ⟨109, 111, 4, 21, 6, 1, false⟩, ⟨111, 113, 4, 21, 6, 1, false⟩, ⟨113, 117, 4, 20, 8, 1, false⟩,
   ⟨117, 121, 4, 19, 9, 0, false⟩, ⟨121, 125, 4, 18, 7, 0, false⟩, ⟨125, 129, 4, 17, 6, 0, false⟩,
   ⟨129, 133, 4, 16, 6, 0, false⟩, ⟨133, 137, 4, 15, 6, 0, false⟩, ⟨137, 141, 4, 14, 6, 0, false⟩,
   ⟨141, 149, 4, 13, 8, 0, false⟩, ⟨149, 157, 4, 11, 7, 0, false⟩, ⟨157, 165, 4, 9, 6, 0, false⟩,
   ⟨165, 173, 4, 7, 6, 0, false⟩, ⟨173, 181, 4, 5, 5, 0, false⟩, ⟨181, 192, 4, 3, 3, 0, false⟩]
theorem pcp000_od25_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 25 48 1 192 4 52 2 pcp000_od25_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od25_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od25_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od25_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od25_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od25_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od25_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od25_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od25_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od25_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od25_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od25_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od25_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od25_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od25_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od25_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od25_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od25_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od25_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp000_od25_s0 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 25
        52 2 192 4) :=
  pcp000_oddSeg 25 52 2 (by decide) 192 4 (by decide)
    pcp000_od25_s0_boxes rfl pcp000_od25_s0_ok

theorem pcp000_od26_s0_0 :
    pcp000_odBoxOk 26
      ⟨54, 55, 2, 21, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp000_od26_s0_1 :
    pcp000_odBoxOk 26
      ⟨110, 111, 4, 21, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od26_s0_2 :
    pcp000_odBoxOk 26
      ⟨111, 113, 4, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od26_s0_3 :
    pcp000_odBoxOk 26
      ⟨113, 115, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od26_s0_4 :
    pcp000_odBoxOk 26
      ⟨115, 117, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od26_s0_5 :
    pcp000_odBoxOk 26
      ⟨117, 119, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od26_s0_6 :
    pcp000_odBoxOk 26
      ⟨119, 121, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od26_s0_7 :
    pcp000_odBoxOk 26
      ⟨121, 123, 4, 18, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od26_s0_8 :
    pcp000_odBoxOk 26
      ⟨123, 125, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od26_s0_9 :
    pcp000_odBoxOk 26
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od26_s0_10 :
    pcp000_odBoxOk 26
      ⟨127, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od26_s0_11 :
    pcp000_odBoxOk 26
      ⟨129, 133, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od26_s0_12 :
    pcp000_odBoxOk 26
      ⟨133, 137, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od26_s0_13 :
    pcp000_odBoxOk 26
      ⟨137, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od26_s0_14 :
    pcp000_odBoxOk 26
      ⟨141, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od26_s0_15 :
    pcp000_odBoxOk 26
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od26_s0_16 :
    pcp000_odBoxOk 26
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od26_s0_17 :
    pcp000_odBoxOk 26
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od26_s0_18 :
    pcp000_odBoxOk 26
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od26_s0_19 :
    pcp000_odBoxOk 26
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od26_s0_20 :
    pcp000_odBoxOk 26
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od26_s0_21 :
    pcp000_odBoxOk 26
      ⟨169, 177, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od26_s0_22 :
    pcp000_odBoxOk 26
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od26_s0_23 :
    pcp000_odBoxOk 26
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp000_od26_s0_boxes : List OddFastBox :=
  [⟨54, 55, 2, 21, 7, 4, true⟩, ⟨110, 111, 4, 21, 5, 1, false⟩, ⟨111, 113, 4, 21, 7, 1, false⟩,
   ⟨113, 115, 4, 20, 6, 1, false⟩, ⟨115, 117, 4, 20, 6, 1, false⟩, ⟨117, 119, 4, 19, 6, 1, false⟩,
   ⟨119, 121, 4, 19, 6, 1, false⟩, ⟨121, 123, 4, 18, 5, 1, false⟩, ⟨123, 125, 4, 18, 7, 0, false⟩,
   ⟨125, 127, 4, 17, 6, 0, false⟩, ⟨127, 129, 4, 17, 5, 0, false⟩, ⟨129, 133, 4, 16, 7, 1, false⟩,
   ⟨133, 137, 4, 15, 6, 1, false⟩, ⟨137, 141, 4, 14, 6, 0, false⟩, ⟨141, 145, 4, 13, 6, 0, false⟩,
   ⟨145, 149, 4, 12, 5, 0, false⟩, ⟨149, 153, 4, 11, 5, 0, false⟩, ⟨153, 157, 4, 10, 5, 0, false⟩,
   ⟨157, 161, 4, 9, 5, 0, false⟩, ⟨161, 165, 4, 8, 5, 0, false⟩, ⟨165, 169, 4, 7, 5, 0, false⟩,
   ⟨169, 177, 4, 6, 6, 1, false⟩, ⟨354, 369, 8, 4, 4, 0, false⟩, ⟨369, 384, 8, 2, 2, 0, false⟩]
theorem pcp000_od26_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 26 48 1 384 8 54 2 pcp000_od26_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od26_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od26_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od26_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od26_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od26_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od26_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od26_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od26_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od26_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od26_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od26_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od26_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od26_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od26_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od26_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od26_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od26_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od26_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od26_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od26_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od26_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od26_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od26_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od26_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp000_od26_s0 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 26
        54 2 384 8) :=
  pcp000_oddSeg 26 54 2 (by decide) 384 8 (by decide)
    pcp000_od26_s0_boxes rfl pcp000_od26_s0_ok

theorem pcp000_od27_s0_0 :
    pcp000_odBoxOk 27
      ⟨56, 57, 2, 20, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od27_s0_1 :
    pcp000_odBoxOk 27
      ⟨114, 115, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od27_s0_2 :
    pcp000_odBoxOk 27
      ⟨115, 117, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od27_s0_3 :
    pcp000_odBoxOk 27
      ⟨117, 119, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od27_s0_4 :
    pcp000_odBoxOk 27
      ⟨119, 123, 4, 19, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od27_s0_5 :
    pcp000_odBoxOk 27
      ⟨123, 127, 4, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od27_s0_6 :
    pcp000_odBoxOk 27
      ⟨127, 131, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od27_s0_7 :
    pcp000_odBoxOk 27
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od27_s0_8 :
    pcp000_odBoxOk 27
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od27_s0_9 :
    pcp000_odBoxOk 27
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od27_s0_10 :
    pcp000_odBoxOk 27
      ⟨143, 151, 4, 13, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od27_s0_11 :
    pcp000_odBoxOk 27
      ⟨151, 159, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od27_s0_12 :
    pcp000_odBoxOk 27
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od27_s0_13 :
    pcp000_odBoxOk 27
      ⟨167, 175, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od27_s0_14 :
    pcp000_odBoxOk 27
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od27_s0_15 :
    pcp000_odBoxOk 27
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp000_od27_s0_boxes : List OddFastBox :=
  [⟨56, 57, 2, 20, 8, 1, true⟩, ⟨114, 115, 4, 20, 6, 1, false⟩, ⟨115, 117, 4, 20, 7, 1, false⟩,
   ⟨117, 119, 4, 19, 6, 1, false⟩, ⟨119, 123, 4, 19, 9, 1, false⟩, ⟨123, 127, 4, 18, 7, 1, false⟩,
   ⟨127, 131, 4, 17, 7, 0, false⟩, ⟨131, 135, 4, 16, 6, 0, false⟩, ⟨135, 139, 4, 15, 6, 0, false⟩,
   ⟨139, 143, 4, 14, 6, 0, false⟩, ⟨143, 151, 4, 13, 8, 1, false⟩, ⟨151, 159, 4, 11, 7, 0, false⟩,
   ⟨159, 167, 4, 9, 6, 0, false⟩, ⟨167, 175, 4, 7, 6, 0, false⟩, ⟨175, 183, 4, 5, 5, 0, false⟩,
   ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp000_od27_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 27 48 1 192 4 56 2 pcp000_od27_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od27_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od27_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od27_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od27_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od27_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od27_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od27_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od27_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od27_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od27_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od27_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od27_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od27_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od27_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od27_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od27_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp000_od27_s0 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 27
        56 2 192 4) :=
  pcp000_oddSeg 27 56 2 (by decide) 192 4 (by decide)
    pcp000_od27_s0_boxes rfl pcp000_od27_s0_ok

theorem pcp000_od28_s0_0 :
    pcp000_odBoxOk 28
      ⟨58, 59, 2, 19, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp000_od28_s0_1 :
    pcp000_odBoxOk 28
      ⟨118, 119, 4, 19, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od28_s0_2 :
    pcp000_odBoxOk 28
      ⟨119, 121, 4, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od28_s0_3 :
    pcp000_odBoxOk 28
      ⟨121, 123, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od28_s0_4 :
    pcp000_odBoxOk 28
      ⟨123, 125, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od28_s0_5 :
    pcp000_odBoxOk 28
      ⟨125, 127, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od28_s0_6 :
    pcp000_odBoxOk 28
      ⟨127, 129, 4, 17, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od28_s0_7 :
    pcp000_odBoxOk 28
      ⟨129, 131, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od28_s0_8 :
    pcp000_odBoxOk 28
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od28_s0_9 :
    pcp000_odBoxOk 28
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od28_s0_10 :
    pcp000_odBoxOk 28
      ⟨135, 139, 4, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od28_s0_11 :
    pcp000_odBoxOk 28
      ⟨139, 143, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od28_s0_12 :
    pcp000_odBoxOk 28
      ⟨143, 147, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od28_s0_13 :
    pcp000_odBoxOk 28
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od28_s0_14 :
    pcp000_odBoxOk 28
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od28_s0_15 :
    pcp000_odBoxOk 28
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od28_s0_16 :
    pcp000_odBoxOk 28
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od28_s0_17 :
    pcp000_odBoxOk 28
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od28_s0_18 :
    pcp000_odBoxOk 28
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od28_s0_19 :
    pcp000_odBoxOk 28
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od28_s0_20 :
    pcp000_odBoxOk 28
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od28_s0_21 :
    pcp000_odBoxOk 28
      ⟨366, 375, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od28_s0_22 :
    pcp000_odBoxOk 28
      ⟨375, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp000_od28_s0_boxes : List OddFastBox :=
  [⟨58, 59, 2, 19, 7, 4, true⟩, ⟨118, 119, 4, 19, 5, 1, false⟩, ⟨119, 121, 4, 19, 7, 1, false⟩,
   ⟨121, 123, 4, 18, 6, 1, false⟩, ⟨123, 125, 4, 18, 6, 1, false⟩, ⟨125, 127, 4, 17, 6, 1, false⟩,
   ⟨127, 129, 4, 17, 5, 1, false⟩, ⟨129, 131, 4, 16, 7, 0, false⟩, ⟨131, 133, 4, 16, 6, 0, false⟩,
   ⟨133, 135, 4, 15, 6, 0, false⟩, ⟨135, 139, 4, 15, 7, 1, false⟩, ⟨139, 143, 4, 14, 6, 1, false⟩,
   ⟨143, 147, 4, 13, 7, 0, false⟩, ⟨147, 151, 4, 12, 6, 0, false⟩, ⟨151, 155, 4, 11, 5, 0, false⟩,
   ⟨155, 159, 4, 10, 5, 0, false⟩, ⟨159, 163, 4, 9, 5, 0, false⟩, ⟨163, 167, 4, 8, 5, 0, false⟩,
   ⟨167, 171, 4, 7, 5, 0, false⟩, ⟨171, 175, 4, 6, 5, 0, false⟩, ⟨175, 183, 4, 5, 5, 0, false⟩,
   ⟨366, 375, 8, 3, 3, 0, false⟩, ⟨375, 384, 8, 2, 2, 0, false⟩]
theorem pcp000_od28_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 28 48 1 384 8 58 2 pcp000_od28_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od28_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od28_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od28_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od28_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od28_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od28_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od28_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od28_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od28_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od28_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od28_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od28_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od28_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od28_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od28_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od28_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od28_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od28_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od28_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od28_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od28_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od28_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od28_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp000_od28_s0 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 28
        58 2 384 8) :=
  pcp000_oddSeg 28 58 2 (by decide) 384 8 (by decide)
    pcp000_od28_s0_boxes rfl pcp000_od28_s0_ok

theorem pcp000_od29_s0_0 :
    pcp000_odBoxOk 29
      ⟨60, 61, 2, 18, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od29_s0_1 :
    pcp000_odBoxOk 29
      ⟨122, 123, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od29_s0_2 :
    pcp000_odBoxOk 29
      ⟨123, 125, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od29_s0_3 :
    pcp000_odBoxOk 29
      ⟨125, 127, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od29_s0_4 :
    pcp000_odBoxOk 29
      ⟨127, 131, 4, 17, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od29_s0_5 :
    pcp000_odBoxOk 29
      ⟨131, 135, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od29_s0_6 :
    pcp000_odBoxOk 29
      ⟨135, 139, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od29_s0_7 :
    pcp000_odBoxOk 29
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od29_s0_8 :
    pcp000_odBoxOk 29
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od29_s0_9 :
    pcp000_odBoxOk 29
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od29_s0_10 :
    pcp000_odBoxOk 29
      ⟨151, 159, 4, 11, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od29_s0_11 :
    pcp000_odBoxOk 29
      ⟨159, 167, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od29_s0_12 :
    pcp000_odBoxOk 29
      ⟨167, 175, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od29_s0_13 :
    pcp000_odBoxOk 29
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od29_s0_14 :
    pcp000_odBoxOk 29
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp000_od29_s0_boxes : List OddFastBox :=
  [⟨60, 61, 2, 18, 8, 1, true⟩, ⟨122, 123, 4, 18, 6, 1, false⟩, ⟨123, 125, 4, 18, 6, 1, false⟩,
   ⟨125, 127, 4, 17, 6, 1, false⟩, ⟨127, 131, 4, 17, 8, 1, false⟩, ⟨131, 135, 4, 16, 8, 0, false⟩,
   ⟨135, 139, 4, 15, 7, 0, false⟩, ⟨139, 143, 4, 14, 6, 0, false⟩, ⟨143, 147, 4, 13, 6, 0, false⟩,
   ⟨147, 151, 4, 12, 6, 0, false⟩, ⟨151, 159, 4, 11, 9, 0, false⟩, ⟨159, 167, 4, 9, 7, 0, false⟩,
   ⟨167, 175, 4, 7, 6, 0, false⟩, ⟨175, 183, 4, 5, 5, 0, false⟩, ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp000_od29_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 29 48 1 192 4 60 2 pcp000_od29_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od29_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od29_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od29_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od29_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od29_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od29_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od29_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od29_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od29_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od29_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od29_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od29_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od29_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od29_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od29_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp000_od29_s0 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 29
        60 2 192 4) :=
  pcp000_oddSeg 29 60 2 (by decide) 192 4 (by decide)
    pcp000_od29_s0_boxes rfl pcp000_od29_s0_ok

theorem pcp000_od30_s0_0 :
    pcp000_odBoxOk 30
      ⟨62, 63, 2, 17, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od30_s0_1 :
    pcp000_odBoxOk 30
      ⟨63, 64, 2, 17, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od30_s0_2 :
    pcp000_odBoxOk 30
      ⟨64, 65, 2, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od30_s0_3 :
    pcp000_odBoxOk 30
      ⟨65, 66, 2, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od30_s0_4 :
    pcp000_odBoxOk 30
      ⟨66, 67, 2, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od30_s0_5 :
    pcp000_odBoxOk 30
      ⟨67, 68, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od30_s0_6 :
    pcp000_odBoxOk 30
      ⟨68, 69, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od30_s0_7 :
    pcp000_odBoxOk 30
      ⟨69, 70, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od30_s0_8 :
    pcp000_odBoxOk 30
      ⟨35, 36, 1, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od30_s0_9 :
    pcp000_odBoxOk 30
      ⟨36, 37, 1, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od30_s0_10 :
    pcp000_odBoxOk 30
      ⟨37, 38, 1, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od30_s0_11 :
    pcp000_odBoxOk 30
      ⟨38, 39, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od30_s0_12 :
    pcp000_odBoxOk 30
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od30_s0_13 :
    pcp000_odBoxOk 30
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od30_s0_14 :
    pcp000_odBoxOk 30
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od30_s0_15 :
    pcp000_odBoxOk 30
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od30_s0_16 :
    pcp000_odBoxOk 30
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od30_s0_17 :
    pcp000_odBoxOk 30
      ⟨44, 45, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od30_s0_18 :
    pcp000_odBoxOk 30
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od30_s0_19 :
    pcp000_odBoxOk 30
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp000_od30_s0_boxes : List OddFastBox :=
  [⟨62, 63, 2, 17, 10, 1, true⟩, ⟨63, 64, 2, 17, 11, 1, false⟩, ⟨64, 65, 2, 16, 6, 1, false⟩,
   ⟨65, 66, 2, 16, 6, 1, false⟩, ⟨66, 67, 2, 15, 6, 1, false⟩, ⟨67, 68, 2, 15, 7, 0, false⟩,
   ⟨68, 69, 2, 14, 7, 0, false⟩, ⟨69, 70, 2, 14, 6, 0, false⟩, ⟨35, 36, 1, 13, 7, 1, false⟩,
   ⟨36, 37, 1, 12, 7, 1, false⟩, ⟨37, 38, 1, 11, 7, 0, false⟩, ⟨38, 39, 1, 10, 6, 0, false⟩,
   ⟨39, 40, 1, 9, 5, 0, false⟩, ⟨40, 41, 1, 8, 5, 0, false⟩, ⟨41, 42, 1, 7, 5, 0, false⟩,
   ⟨42, 43, 1, 6, 5, 0, false⟩, ⟨43, 44, 1, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 3, 0, false⟩,
   ⟨45, 47, 1, 3, 3, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp000_od30_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 30 48 1 48 1 62 2 pcp000_od30_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od30_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od30_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od30_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od30_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od30_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od30_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od30_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od30_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od30_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od30_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od30_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od30_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od30_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od30_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od30_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od30_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od30_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od30_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od30_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od30_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp000_od30_s0 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 30
        62 2 48 1) :=
  pcp000_oddSeg 30 62 2 (by decide) 48 1 (by decide)
    pcp000_od30_s0_boxes rfl pcp000_od30_s0_ok

theorem pcp000_od31_s0_0 :
    pcp000_odBoxOk 31
      ⟨64, 65, 2, 16, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od31_s0_1 :
    pcp000_odBoxOk 31
      ⟨130, 131, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od31_s0_2 :
    pcp000_odBoxOk 31
      ⟨131, 133, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od31_s0_3 :
    pcp000_odBoxOk 31
      ⟨133, 135, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od31_s0_4 :
    pcp000_odBoxOk 31
      ⟨135, 139, 4, 15, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od31_s0_5 :
    pcp000_odBoxOk 31
      ⟨139, 143, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od31_s0_6 :
    pcp000_odBoxOk 31
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od31_s0_7 :
    pcp000_odBoxOk 31
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od31_s0_8 :
    pcp000_odBoxOk 31
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od31_s0_9 :
    pcp000_odBoxOk 31
      ⟨155, 163, 4, 10, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od31_s0_10 :
    pcp000_odBoxOk 31
      ⟨163, 171, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od31_s0_11 :
    pcp000_odBoxOk 31
      ⟨171, 179, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od31_s0_12 :
    pcp000_odBoxOk 31
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od31_s0_13 :
    pcp000_odBoxOk 31
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp000_od31_s0_boxes : List OddFastBox :=
  [⟨64, 65, 2, 16, 8, 1, true⟩, ⟨130, 131, 4, 16, 6, 1, false⟩, ⟨131, 133, 4, 16, 6, 1, false⟩,
   ⟨133, 135, 4, 15, 7, 0, false⟩, ⟨135, 139, 4, 15, 8, 1, false⟩, ⟨139, 143, 4, 14, 7, 0, false⟩,
   ⟨143, 147, 4, 13, 6, 0, false⟩, ⟨147, 151, 4, 12, 6, 0, false⟩, ⟨151, 155, 4, 11, 6, 0, false⟩,
   ⟨155, 163, 4, 10, 8, 1, false⟩, ⟨163, 171, 4, 8, 7, 0, false⟩, ⟨171, 179, 4, 6, 6, 0, false⟩,
   ⟨358, 371, 8, 4, 4, 0, false⟩, ⟨371, 384, 8, 2, 2, 0, false⟩]
theorem pcp000_od31_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 31 48 1 384 8 64 2 pcp000_od31_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od31_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od31_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od31_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od31_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od31_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od31_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od31_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od31_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od31_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od31_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od31_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od31_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od31_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od31_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp000_od31_s0 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 31
        64 2 384 8) :=
  pcp000_oddSeg 31 64 2 (by decide) 384 8 (by decide)
    pcp000_od31_s0_boxes rfl pcp000_od31_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
