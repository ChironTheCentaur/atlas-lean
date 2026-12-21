/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP020Core

/-!
# Parent Odd Continuum Chunk 10 for `[103/200,517/1000]x[127/100,32/25]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp020_od11_s0_0 :
    pcp020_odBoxOk 11
      ⟨96, 97, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_1 :
    pcp020_odBoxOk 11
      ⟨97, 98, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_2 :
    pcp020_odBoxOk 11
      ⟨98, 99, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_3 :
    pcp020_odBoxOk 11
      ⟨99, 100, 8, 36, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_4 :
    pcp020_odBoxOk 11
      ⟨100, 101, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_5 :
    pcp020_odBoxOk 11
      ⟨101, 102, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_6 :
    pcp020_odBoxOk 11
      ⟨51, 52, 4, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_7 :
    pcp020_odBoxOk 11
      ⟨52, 53, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_8 :
    pcp020_odBoxOk 11
      ⟨53, 54, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_9 :
    pcp020_odBoxOk 11
      ⟨54, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_10 :
    pcp020_odBoxOk 11
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_11 :
    pcp020_odBoxOk 11
      ⟨56, 57, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_12 :
    pcp020_odBoxOk 11
      ⟨57, 58, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_13 :
    pcp020_odBoxOk 11
      ⟨58, 59, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_14 :
    pcp020_odBoxOk 11
      ⟨59, 60, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_15 :
    pcp020_odBoxOk 11
      ⟨60, 61, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_16 :
    pcp020_odBoxOk 11
      ⟨61, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_17 :
    pcp020_odBoxOk 11
      ⟨63, 65, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_18 :
    pcp020_odBoxOk 11
      ⟨65, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_19 :
    pcp020_odBoxOk 11
      ⟨67, 69, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_20 :
    pcp020_odBoxOk 11
      ⟨69, 71, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_21 :
    pcp020_odBoxOk 11
      ⟨71, 73, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_22 :
    pcp020_odBoxOk 11
      ⟨73, 75, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_23 :
    pcp020_odBoxOk 11
      ⟨75, 77, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_24 :
    pcp020_odBoxOk 11
      ⟨77, 79, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_25 :
    pcp020_odBoxOk 11
      ⟨79, 81, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_26 :
    pcp020_odBoxOk 11
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_27 :
    pcp020_odBoxOk 11
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_28 :
    pcp020_odBoxOk 11
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_29 :
    pcp020_odBoxOk 11
      ⟨87, 91, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_30 :
    pcp020_odBoxOk 11
      ⟨91, 95, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_31 :
    pcp020_odBoxOk 11
      ⟨95, 99, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_32 :
    pcp020_odBoxOk 11
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_33 :
    pcp020_odBoxOk 11
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_34 :
    pcp020_odBoxOk 11
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_35 :
    pcp020_odBoxOk 11
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_36 :
    pcp020_odBoxOk 11
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_37 :
    pcp020_odBoxOk 11
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_38 :
    pcp020_odBoxOk 11
      ⟨123, 127, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_39 :
    pcp020_odBoxOk 11
      ⟨127, 131, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_40 :
    pcp020_odBoxOk 11
      ⟨131, 135, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_41 :
    pcp020_odBoxOk 11
      ⟨135, 139, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_42 :
    pcp020_odBoxOk 11
      ⟨139, 143, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_43 :
    pcp020_odBoxOk 11
      ⟨143, 151, 4, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_44 :
    pcp020_odBoxOk 11
      ⟨151, 159, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_45 :
    pcp020_odBoxOk 11
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_46 :
    pcp020_odBoxOk 11
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_47 :
    pcp020_odBoxOk 11
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od11_s0_48 :
    pcp020_odBoxOk 11
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp020_od11_s0_boxes : List OddFastBox :=
  [⟨96, 97, 8, 36, 7, 1, true⟩, ⟨97, 98, 8, 36, 7, 1, true⟩, ⟨98, 99, 8, 36, 7, 1, true⟩,
   ⟨99, 100, 8, 36, 6, 1, true⟩, ⟨100, 101, 8, 36, 6, 1, false⟩, ⟨101, 102, 8, 36, 6, 1, false⟩,
   ⟨51, 52, 4, 36, 9, 1, false⟩, ⟨52, 53, 4, 35, 7, 1, false⟩, ⟨53, 54, 4, 35, 7, 1, false⟩,
   ⟨54, 55, 4, 35, 6, 1, false⟩, ⟨55, 56, 4, 35, 6, 1, false⟩, ⟨56, 57, 4, 34, 5, 1, false⟩,
   ⟨57, 58, 4, 34, 5, 1, false⟩, ⟨58, 59, 4, 34, 5, 1, false⟩, ⟨59, 60, 4, 34, 5, 1, false⟩,
   ⟨60, 61, 4, 33, 5, 1, false⟩, ⟨61, 63, 4, 33, 7, 1, false⟩, ⟨63, 65, 4, 33, 6, 1, false⟩,
   ⟨65, 67, 4, 32, 6, 1, false⟩, ⟨67, 69, 4, 32, 5, 1, false⟩, ⟨69, 71, 4, 31, 5, 1, false⟩,
   ⟨71, 73, 4, 31, 5, 1, false⟩, ⟨73, 75, 4, 30, 5, 1, false⟩, ⟨75, 77, 4, 30, 5, 1, false⟩,
   ⟨77, 79, 4, 29, 5, 1, false⟩, ⟨79, 81, 4, 29, 5, 1, false⟩, ⟨81, 83, 4, 28, 6, 0, false⟩,
   ⟨83, 85, 4, 28, 5, 0, false⟩, ⟨85, 87, 4, 27, 5, 0, false⟩, ⟨87, 91, 4, 27, 7, 1, false⟩,
   ⟨91, 95, 4, 26, 6, 1, false⟩, ⟨95, 99, 4, 25, 5, 1, false⟩, ⟨99, 103, 4, 24, 6, 0, false⟩,
   ⟨103, 107, 4, 23, 5, 0, false⟩, ⟨107, 111, 4, 22, 5, 0, false⟩, ⟨111, 115, 4, 21, 5, 0, false⟩,
   ⟨115, 119, 4, 20, 5, 0, false⟩, ⟨119, 123, 4, 19, 5, 0, false⟩, ⟨123, 127, 4, 18, 4, 0, false⟩,
   ⟨127, 131, 4, 17, 4, 0, false⟩, ⟨131, 135, 4, 16, 4, 0, false⟩, ⟨135, 139, 4, 15, 4, 0, false⟩,
   ⟨139, 143, 4, 14, 4, 0, false⟩, ⟨143, 151, 4, 13, 6, 1, false⟩, ⟨151, 159, 4, 11, 6, 0, false⟩,
   ⟨159, 167, 4, 9, 5, 0, false⟩, ⟨167, 175, 4, 7, 5, 0, false⟩, ⟨175, 183, 4, 5, 4, 0, false⟩,
   ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp020_od11_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp020_pPos pcp020_pNeg pcp020_pPosCol pcp020_pNegCol
      515 517 1270 1280 1000 11 48 1 192 4 96 8 pcp020_od11_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od11_s0_48 <|
  checkOddSegFast_nil (by decide)

theorem pcp020_od11_s0 :
    OnRect 515 517 1270 1280 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp020_alpha 48 1 11
        96 8 192 4) :=
  pcp020_oddSeg 11 96 8 (by decide) 192 4 (by decide)
    pcp020_od11_s0_boxes rfl pcp020_od11_s0_ok

theorem pcp020_od12_s0_0 :
    pcp020_odBoxOk 12
      ⟨52, 53, 4, 35, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od12_s0_1 :
    pcp020_odBoxOk 12
      ⟨53, 54, 4, 35, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od12_s0_2 :
    pcp020_odBoxOk 12
      ⟨54, 55, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od12_s0_3 :
    pcp020_odBoxOk 12
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od12_s0_4 :
    pcp020_odBoxOk 12
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od12_s0_5 :
    pcp020_odBoxOk 12
      ⟨57, 59, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od12_s0_6 :
    pcp020_odBoxOk 12
      ⟨59, 61, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od12_s0_7 :
    pcp020_odBoxOk 12
      ⟨61, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od12_s0_8 :
    pcp020_odBoxOk 12
      ⟨63, 65, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od12_s0_9 :
    pcp020_odBoxOk 12
      ⟨65, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od12_s0_10 :
    pcp020_odBoxOk 12
      ⟨67, 69, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od12_s0_11 :
    pcp020_odBoxOk 12
      ⟨69, 73, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od12_s0_12 :
    pcp020_odBoxOk 12
      ⟨73, 77, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od12_s0_13 :
    pcp020_odBoxOk 12
      ⟨77, 81, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od12_s0_14 :
    pcp020_odBoxOk 12
      ⟨81, 85, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od12_s0_15 :
    pcp020_odBoxOk 12
      ⟨85, 89, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od12_s0_16 :
    pcp020_odBoxOk 12
      ⟨89, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od12_s0_17 :
    pcp020_odBoxOk 12
      ⟨93, 101, 4, 25, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od12_s0_18 :
    pcp020_odBoxOk 12
      ⟨101, 109, 4, 23, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od12_s0_19 :
    pcp020_odBoxOk 12
      ⟨109, 117, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od12_s0_20 :
    pcp020_odBoxOk 12
      ⟨117, 125, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od12_s0_21 :
    pcp020_odBoxOk 12
      ⟨125, 133, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od12_s0_22 :
    pcp020_odBoxOk 12
      ⟨133, 141, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od12_s0_23 :
    pcp020_odBoxOk 12
      ⟨141, 149, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od12_s0_24 :
    pcp020_odBoxOk 12
      ⟨149, 165, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od12_s0_25 :
    pcp020_odBoxOk 12
      ⟨165, 181, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od12_s0_26 :
    pcp020_odBoxOk 12
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp020_od12_s0_boxes : List OddFastBox :=
  [⟨52, 53, 4, 35, 7, 1, true⟩, ⟨53, 54, 4, 35, 7, 1, true⟩, ⟨54, 55, 4, 35, 7, 1, false⟩,
   ⟨55, 56, 4, 35, 6, 1, false⟩, ⟨56, 57, 4, 34, 6, 1, false⟩, ⟨57, 59, 4, 34, 8, 1, false⟩,
   ⟨59, 61, 4, 34, 7, 1, false⟩, ⟨61, 63, 4, 33, 6, 1, false⟩, ⟨63, 65, 4, 33, 6, 1, false⟩,
   ⟨65, 67, 4, 32, 6, 1, false⟩, ⟨67, 69, 4, 32, 5, 1, false⟩, ⟨69, 73, 4, 31, 7, 1, false⟩,
   ⟨73, 77, 4, 30, 6, 1, false⟩, ⟨77, 81, 4, 29, 6, 1, false⟩, ⟨81, 85, 4, 28, 6, 1, false⟩,
   ⟨85, 89, 4, 27, 5, 1, false⟩, ⟨89, 93, 4, 26, 6, 0, false⟩, ⟨93, 101, 4, 25, 8, 1, false⟩,
   ⟨101, 109, 4, 23, 8, 0, false⟩, ⟨109, 117, 4, 21, 6, 0, false⟩, ⟨117, 125, 4, 19, 6, 0, false⟩,
   ⟨125, 133, 4, 17, 5, 0, false⟩, ⟨133, 141, 4, 15, 5, 0, false⟩, ⟨141, 149, 4, 13, 5, 0, false⟩,
   ⟨149, 165, 4, 11, 7, 0, false⟩, ⟨165, 181, 4, 7, 6, 0, false⟩, ⟨181, 192, 4, 3, 3, 0, false⟩]
theorem pcp020_od12_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp020_pPos pcp020_pNeg pcp020_pPosCol pcp020_pNegCol
      515 517 1270 1280 1000 12 48 1 192 4 52 4 pcp020_od12_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp020_od12_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od12_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od12_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od12_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od12_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od12_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od12_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od12_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od12_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od12_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od12_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od12_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od12_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od12_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od12_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od12_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od12_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od12_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od12_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od12_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od12_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od12_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od12_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od12_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od12_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od12_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od12_s0_26 <|
  checkOddSegFast_nil (by decide)

theorem pcp020_od12_s0 :
    OnRect 515 517 1270 1280 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp020_alpha 48 1 12
        52 4 192 4) :=
  pcp020_oddSeg 12 52 4 (by decide) 192 4 (by decide)
    pcp020_od12_s0_boxes rfl pcp020_od12_s0_ok

theorem pcp020_od13_s0_0 :
    pcp020_odBoxOk 13
      ⟨56, 57, 4, 34, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_1 :
    pcp020_odBoxOk 13
      ⟨57, 58, 4, 34, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_2 :
    pcp020_odBoxOk 13
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_3 :
    pcp020_odBoxOk 13
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_4 :
    pcp020_odBoxOk 13
      ⟨60, 61, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_5 :
    pcp020_odBoxOk 13
      ⟨61, 62, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_6 :
    pcp020_odBoxOk 13
      ⟨62, 63, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_7 :
    pcp020_odBoxOk 13
      ⟨63, 64, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_8 :
    pcp020_odBoxOk 13
      ⟨32, 33, 2, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_9 :
    pcp020_odBoxOk 13
      ⟨33, 34, 2, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_10 :
    pcp020_odBoxOk 13
      ⟨34, 35, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_11 :
    pcp020_odBoxOk 13
      ⟨35, 36, 2, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_12 :
    pcp020_odBoxOk 13
      ⟨36, 37, 2, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_13 :
    pcp020_odBoxOk 13
      ⟨37, 38, 2, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_14 :
    pcp020_odBoxOk 13
      ⟨38, 39, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_15 :
    pcp020_odBoxOk 13
      ⟨39, 40, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_16 :
    pcp020_odBoxOk 13
      ⟨40, 41, 2, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_17 :
    pcp020_odBoxOk 13
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_18 :
    pcp020_odBoxOk 13
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_19 :
    pcp020_odBoxOk 13
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_20 :
    pcp020_odBoxOk 13
      ⟨22, 23, 1, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_21 :
    pcp020_odBoxOk 13
      ⟨23, 24, 1, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_22 :
    pcp020_odBoxOk 13
      ⟨24, 25, 1, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_23 :
    pcp020_odBoxOk 13
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_24 :
    pcp020_odBoxOk 13
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_25 :
    pcp020_odBoxOk 13
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_26 :
    pcp020_odBoxOk 13
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_27 :
    pcp020_odBoxOk 13
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_28 :
    pcp020_odBoxOk 13
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_29 :
    pcp020_odBoxOk 13
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_30 :
    pcp020_odBoxOk 13
      ⟨32, 33, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_31 :
    pcp020_odBoxOk 13
      ⟨33, 34, 1, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_32 :
    pcp020_odBoxOk 13
      ⟨34, 35, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_33 :
    pcp020_odBoxOk 13
      ⟨35, 36, 1, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_34 :
    pcp020_odBoxOk 13
      ⟨36, 38, 1, 12, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_35 :
    pcp020_odBoxOk 13
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_36 :
    pcp020_odBoxOk 13
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_37 :
    pcp020_odBoxOk 13
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_38 :
    pcp020_odBoxOk 13
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od13_s0_39 :
    pcp020_odBoxOk 13
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp020_od13_s0_boxes : List OddFastBox :=
  [⟨56, 57, 4, 34, 7, 1, true⟩, ⟨57, 58, 4, 34, 7, 1, true⟩, ⟨58, 59, 4, 34, 6, 1, false⟩,
   ⟨59, 60, 4, 34, 6, 1, false⟩, ⟨60, 61, 4, 33, 5, 1, false⟩, ⟨61, 62, 4, 33, 5, 1, false⟩,
   ⟨62, 63, 4, 33, 5, 1, false⟩, ⟨63, 64, 4, 33, 5, 1, false⟩, ⟨32, 33, 2, 32, 7, 1, false⟩,
   ⟨33, 34, 2, 32, 6, 1, false⟩, ⟨34, 35, 2, 31, 6, 1, false⟩, ⟨35, 36, 2, 31, 5, 1, false⟩,
   ⟨36, 37, 2, 30, 5, 1, false⟩, ⟨37, 38, 2, 30, 5, 1, false⟩, ⟨38, 39, 2, 29, 5, 1, false⟩,
   ⟨39, 40, 2, 29, 5, 1, false⟩, ⟨40, 41, 2, 28, 5, 1, false⟩, ⟨41, 42, 2, 28, 6, 0, false⟩,
   ⟨42, 43, 2, 27, 5, 0, false⟩, ⟨43, 44, 2, 27, 5, 0, false⟩, ⟨22, 23, 1, 26, 7, 1, false⟩,
   ⟨23, 24, 1, 25, 6, 1, false⟩, ⟨24, 25, 1, 24, 5, 1, false⟩, ⟨25, 26, 1, 23, 6, 0, false⟩,
   ⟨26, 27, 1, 22, 5, 0, false⟩, ⟨27, 28, 1, 21, 5, 0, false⟩, ⟨28, 29, 1, 20, 5, 0, false⟩,
   ⟨29, 30, 1, 19, 5, 0, false⟩, ⟨30, 31, 1, 18, 5, 0, false⟩, ⟨31, 32, 1, 17, 5, 0, false⟩,
   ⟨32, 33, 1, 16, 4, 0, false⟩, ⟨33, 34, 1, 15, 4, 0, false⟩, ⟨34, 35, 1, 14, 4, 0, false⟩,
   ⟨35, 36, 1, 13, 4, 0, false⟩, ⟨36, 38, 1, 12, 6, 1, false⟩, ⟨38, 40, 1, 10, 6, 0, false⟩,
   ⟨40, 42, 1, 8, 5, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp020_od13_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp020_pPos pcp020_pNeg pcp020_pPosCol pcp020_pNegCol
      515 517 1270 1280 1000 13 48 1 48 1 56 4 pcp020_od13_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od13_s0_39 <|
  checkOddSegFast_nil (by decide)

theorem pcp020_od13_s0 :
    OnRect 515 517 1270 1280 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp020_alpha 48 1 13
        56 4 48 1) :=
  pcp020_oddSeg 13 56 4 (by decide) 48 1 (by decide)
    pcp020_od13_s0_boxes rfl pcp020_od13_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
