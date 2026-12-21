/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP006Core

/-!
# Parent Odd Continuum Chunk 11 for `[103/200,517/1000]x[139/100,557/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp006_od11_s0_0 :
    pcp006_odBoxOk 11
      ⟨96, 97, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_1 :
    pcp006_odBoxOk 11
      ⟨97, 98, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_2 :
    pcp006_odBoxOk 11
      ⟨98, 99, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_3 :
    pcp006_odBoxOk 11
      ⟨99, 100, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_4 :
    pcp006_odBoxOk 11
      ⟨100, 101, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_5 :
    pcp006_odBoxOk 11
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_6 :
    pcp006_odBoxOk 11
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_7 :
    pcp006_odBoxOk 11
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_8 :
    pcp006_odBoxOk 11
      ⟨104, 105, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_9 :
    pcp006_odBoxOk 11
      ⟨105, 107, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_10 :
    pcp006_odBoxOk 11
      ⟨107, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_11 :
    pcp006_odBoxOk 11
      ⟨109, 111, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_12 :
    pcp006_odBoxOk 11
      ⟨111, 113, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_13 :
    pcp006_odBoxOk 11
      ⟨113, 115, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_14 :
    pcp006_odBoxOk 11
      ⟨115, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_15 :
    pcp006_odBoxOk 11
      ⟨117, 121, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_16 :
    pcp006_odBoxOk 11
      ⟨121, 125, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_17 :
    pcp006_odBoxOk 11
      ⟨125, 129, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_18 :
    pcp006_odBoxOk 11
      ⟨129, 133, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_19 :
    pcp006_odBoxOk 11
      ⟨133, 137, 8, 32, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_20 :
    pcp006_odBoxOk 11
      ⟨137, 141, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_21 :
    pcp006_odBoxOk 11
      ⟨141, 145, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_22 :
    pcp006_odBoxOk 11
      ⟨145, 149, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_23 :
    pcp006_odBoxOk 11
      ⟨149, 153, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_24 :
    pcp006_odBoxOk 11
      ⟨153, 161, 8, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_25 :
    pcp006_odBoxOk 11
      ⟨161, 169, 8, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_26 :
    pcp006_odBoxOk 11
      ⟨169, 177, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_27 :
    pcp006_odBoxOk 11
      ⟨177, 185, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_28 :
    pcp006_odBoxOk 11
      ⟨185, 193, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_29 :
    pcp006_odBoxOk 11
      ⟨193, 201, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_30 :
    pcp006_odBoxOk 11
      ⟨201, 209, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_31 :
    pcp006_odBoxOk 11
      ⟨209, 217, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_32 :
    pcp006_odBoxOk 11
      ⟨217, 225, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_33 :
    pcp006_odBoxOk 11
      ⟨225, 233, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_34 :
    pcp006_odBoxOk 11
      ⟨233, 241, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_35 :
    pcp006_odBoxOk 11
      ⟨241, 249, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_36 :
    pcp006_odBoxOk 11
      ⟨249, 257, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_37 :
    pcp006_odBoxOk 11
      ⟨257, 265, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_38 :
    pcp006_odBoxOk 11
      ⟨265, 281, 8, 15, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_39 :
    pcp006_odBoxOk 11
      ⟨281, 297, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_40 :
    pcp006_odBoxOk 11
      ⟨297, 313, 8, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_41 :
    pcp006_odBoxOk 11
      ⟨313, 329, 8, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_42 :
    pcp006_odBoxOk 11
      ⟨329, 345, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_43 :
    pcp006_odBoxOk 11
      ⟨345, 361, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od11_s0_44 :
    pcp006_odBoxOk 11
      ⟨361, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp006_od11_s0_boxes : List OddFastBox :=
  [⟨96, 97, 8, 36, 8, 1, true⟩, ⟨97, 98, 8, 36, 8, 1, true⟩, ⟨98, 99, 8, 36, 8, 1, true⟩,
   ⟨99, 100, 8, 36, 8, 1, true⟩, ⟨100, 101, 8, 36, 8, 1, false⟩, ⟨101, 102, 8, 36, 7, 1, false⟩,
   ⟨102, 103, 8, 36, 7, 1, false⟩, ⟨103, 104, 8, 36, 7, 1, false⟩, ⟨104, 105, 8, 35, 7, 1, false⟩,
   ⟨105, 107, 8, 35, 8, 1, false⟩, ⟨107, 109, 8, 35, 7, 1, false⟩, ⟨109, 111, 8, 35, 7, 1, false⟩,
   ⟨111, 113, 8, 35, 6, 1, false⟩, ⟨113, 115, 8, 34, 6, 1, false⟩, ⟨115, 117, 8, 34, 6, 1, false⟩,
   ⟨117, 121, 8, 34, 8, 1, false⟩, ⟨121, 125, 8, 33, 7, 1, false⟩, ⟨125, 129, 8, 33, 6, 1, false⟩,
   ⟨129, 133, 8, 32, 6, 1, false⟩, ⟨133, 137, 8, 32, 8, 0, false⟩, ⟨137, 141, 8, 31, 6, 0, false⟩,
   ⟨141, 145, 8, 31, 6, 0, false⟩, ⟨145, 149, 8, 30, 5, 0, false⟩, ⟨149, 153, 8, 30, 5, 0, false⟩,
   ⟨153, 161, 8, 29, 8, 1, false⟩, ⟨161, 169, 8, 28, 6, 1, false⟩, ⟨169, 177, 8, 27, 6, 0, false⟩,
   ⟨177, 185, 8, 26, 6, 0, false⟩, ⟨185, 193, 8, 25, 6, 0, false⟩, ⟨193, 201, 8, 24, 5, 0, false⟩,
   ⟨201, 209, 8, 23, 5, 0, false⟩, ⟨209, 217, 8, 22, 5, 0, false⟩, ⟨217, 225, 8, 21, 5, 0, false⟩,
   ⟨225, 233, 8, 20, 5, 0, false⟩, ⟨233, 241, 8, 19, 5, 0, false⟩, ⟨241, 249, 8, 18, 5, 0, false⟩,
   ⟨249, 257, 8, 17, 5, 0, false⟩, ⟨257, 265, 8, 16, 4, 0, false⟩, ⟨265, 281, 8, 15, 8, 1, false⟩,
   ⟨281, 297, 8, 13, 6, 0, false⟩, ⟨297, 313, 8, 11, 6, 0, false⟩, ⟨313, 329, 8, 9, 6, 0, false⟩,
   ⟨329, 345, 8, 7, 5, 0, false⟩, ⟨345, 361, 8, 5, 4, 0, false⟩, ⟨361, 384, 8, 3, 3, 0, false⟩]
theorem pcp006_od11_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 11 48 1 384 8 96 8 pcp006_od11_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od11_s0_44 <|
  checkOddSegFast_nil (by decide)

theorem pcp006_od11_s0 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 11
        96 8 384 8) :=
  pcp006_oddSeg 11 96 8 (by decide) 384 8 (by decide)
    pcp006_od11_s0_boxes rfl pcp006_od11_s0_ok

theorem pcp006_od12_s0_0 :
    pcp006_odBoxOk 12
      ⟨52, 53, 4, 35, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_1 :
    pcp006_odBoxOk 12
      ⟨53, 54, 4, 35, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_2 :
    pcp006_odBoxOk 12
      ⟨54, 55, 4, 35, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_3 :
    pcp006_odBoxOk 12
      ⟨55, 56, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_4 :
    pcp006_odBoxOk 12
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_5 :
    pcp006_odBoxOk 12
      ⟨57, 58, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_6 :
    pcp006_odBoxOk 12
      ⟨58, 59, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_7 :
    pcp006_odBoxOk 12
      ⟨59, 60, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_8 :
    pcp006_odBoxOk 12
      ⟨60, 61, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_9 :
    pcp006_odBoxOk 12
      ⟨61, 62, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_10 :
    pcp006_odBoxOk 12
      ⟨62, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_11 :
    pcp006_odBoxOk 12
      ⟨63, 64, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_12 :
    pcp006_odBoxOk 12
      ⟨64, 65, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_13 :
    pcp006_odBoxOk 12
      ⟨65, 66, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_14 :
    pcp006_odBoxOk 12
      ⟨66, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_15 :
    pcp006_odBoxOk 12
      ⟨67, 68, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_16 :
    pcp006_odBoxOk 12
      ⟨68, 69, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_17 :
    pcp006_odBoxOk 12
      ⟨69, 70, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_18 :
    pcp006_odBoxOk 12
      ⟨70, 71, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_19 :
    pcp006_odBoxOk 12
      ⟨71, 73, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_20 :
    pcp006_odBoxOk 12
      ⟨73, 75, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_21 :
    pcp006_odBoxOk 12
      ⟨75, 77, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_22 :
    pcp006_odBoxOk 12
      ⟨77, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_23 :
    pcp006_odBoxOk 12
      ⟨79, 81, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_24 :
    pcp006_odBoxOk 12
      ⟨81, 83, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_25 :
    pcp006_odBoxOk 12
      ⟨83, 85, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_26 :
    pcp006_odBoxOk 12
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_27 :
    pcp006_odBoxOk 12
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_28 :
    pcp006_odBoxOk 12
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_29 :
    pcp006_odBoxOk 12
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_30 :
    pcp006_odBoxOk 12
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_31 :
    pcp006_odBoxOk 12
      ⟨95, 99, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_32 :
    pcp006_odBoxOk 12
      ⟨99, 103, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_33 :
    pcp006_odBoxOk 12
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_34 :
    pcp006_odBoxOk 12
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_35 :
    pcp006_odBoxOk 12
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_36 :
    pcp006_odBoxOk 12
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_37 :
    pcp006_odBoxOk 12
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_38 :
    pcp006_odBoxOk 12
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_39 :
    pcp006_odBoxOk 12
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_40 :
    pcp006_odBoxOk 12
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_41 :
    pcp006_odBoxOk 12
      ⟨135, 139, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_42 :
    pcp006_odBoxOk 12
      ⟨139, 143, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_43 :
    pcp006_odBoxOk 12
      ⟨143, 147, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_44 :
    pcp006_odBoxOk 12
      ⟨147, 151, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_45 :
    pcp006_odBoxOk 12
      ⟨151, 159, 4, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_46 :
    pcp006_odBoxOk 12
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_47 :
    pcp006_odBoxOk 12
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_48 :
    pcp006_odBoxOk 12
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od12_s0_49 :
    pcp006_odBoxOk 12
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp006_od12_s0_boxes : List OddFastBox :=
  [⟨52, 53, 4, 35, 8, 1, true⟩, ⟨53, 54, 4, 35, 8, 1, true⟩, ⟨54, 55, 4, 35, 9, 1, false⟩,
   ⟨55, 56, 4, 35, 8, 1, false⟩, ⟨56, 57, 4, 34, 7, 1, false⟩, ⟨57, 58, 4, 34, 7, 1, false⟩,
   ⟨58, 59, 4, 34, 7, 1, false⟩, ⟨59, 60, 4, 34, 7, 1, false⟩, ⟨60, 61, 4, 33, 7, 1, false⟩,
   ⟨61, 62, 4, 33, 7, 1, false⟩, ⟨62, 63, 4, 33, 7, 1, false⟩, ⟨63, 64, 4, 33, 6, 1, false⟩,
   ⟨64, 65, 4, 32, 6, 1, false⟩, ⟨65, 66, 4, 32, 6, 1, false⟩, ⟨66, 67, 4, 32, 6, 1, false⟩,
   ⟨67, 68, 4, 32, 5, 1, false⟩, ⟨68, 69, 4, 31, 5, 1, false⟩, ⟨69, 70, 4, 31, 5, 1, false⟩,
   ⟨70, 71, 4, 31, 5, 1, false⟩, ⟨71, 73, 4, 31, 7, 1, false⟩, ⟨73, 75, 4, 30, 7, 1, false⟩,
   ⟨75, 77, 4, 30, 6, 1, false⟩, ⟨77, 79, 4, 29, 6, 1, false⟩, ⟨79, 81, 4, 29, 5, 1, false⟩,
   ⟨81, 83, 4, 28, 5, 1, false⟩, ⟨83, 85, 4, 28, 7, 0, false⟩, ⟨85, 87, 4, 27, 5, 0, false⟩,
   ⟨87, 89, 4, 27, 5, 0, false⟩, ⟨89, 91, 4, 26, 5, 0, false⟩, ⟨91, 93, 4, 26, 5, 0, false⟩,
   ⟨93, 95, 4, 25, 5, 0, false⟩, ⟨95, 99, 4, 25, 7, 1, false⟩, ⟨99, 103, 4, 24, 6, 1, false⟩,
   ⟨103, 107, 4, 23, 6, 0, false⟩, ⟨107, 111, 4, 22, 5, 0, false⟩, ⟨111, 115, 4, 21, 5, 0, false⟩,
   ⟨115, 119, 4, 20, 5, 0, false⟩, ⟨119, 123, 4, 19, 5, 0, false⟩, ⟨123, 127, 4, 18, 5, 0, false⟩,
   ⟨127, 131, 4, 17, 5, 0, false⟩, ⟨131, 135, 4, 16, 5, 0, false⟩, ⟨135, 139, 4, 15, 4, 0, false⟩,
   ⟨139, 143, 4, 14, 4, 0, false⟩, ⟨143, 147, 4, 13, 4, 0, false⟩, ⟨147, 151, 4, 12, 4, 0, false⟩,
   ⟨151, 159, 4, 11, 7, 1, false⟩, ⟨159, 167, 4, 9, 6, 0, false⟩, ⟨167, 175, 4, 7, 5, 0, false⟩,
   ⟨175, 183, 4, 5, 5, 0, false⟩, ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp006_od12_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 12 48 1 192 4 52 4 pcp006_od12_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od12_s0_49 <|
  checkOddSegFast_nil (by decide)

theorem pcp006_od12_s0 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 12
        52 4 192 4) :=
  pcp006_oddSeg 12 52 4 (by decide) 192 4 (by decide)
    pcp006_od12_s0_boxes rfl pcp006_od12_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
