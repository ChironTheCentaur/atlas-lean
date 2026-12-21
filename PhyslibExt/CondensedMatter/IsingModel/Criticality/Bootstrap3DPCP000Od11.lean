/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP000Core

/-!
# Parent Odd Continuum Chunk 11 for `[103/200,517/1000]x[174/125,5577/4000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp000_od11_s0_0 :
    pcp000_odBoxOk 11
      ⟨96, 97, 8, 36, 9, 4, true⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_1 :
    pcp000_odBoxOk 11
      ⟨97, 98, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_2 :
    pcp000_odBoxOk 11
      ⟨98, 99, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_3 :
    pcp000_odBoxOk 11
      ⟨99, 100, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_4 :
    pcp000_odBoxOk 11
      ⟨100, 101, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_5 :
    pcp000_odBoxOk 11
      ⟨101, 102, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_6 :
    pcp000_odBoxOk 11
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_7 :
    pcp000_odBoxOk 11
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_8 :
    pcp000_odBoxOk 11
      ⟨104, 105, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_9 :
    pcp000_odBoxOk 11
      ⟨105, 107, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_10 :
    pcp000_odBoxOk 11
      ⟨107, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_11 :
    pcp000_odBoxOk 11
      ⟨109, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_12 :
    pcp000_odBoxOk 11
      ⟨111, 113, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_13 :
    pcp000_odBoxOk 11
      ⟨113, 115, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_14 :
    pcp000_odBoxOk 11
      ⟨115, 119, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_15 :
    pcp000_odBoxOk 11
      ⟨119, 123, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_16 :
    pcp000_odBoxOk 11
      ⟨123, 127, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_17 :
    pcp000_odBoxOk 11
      ⟨127, 131, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_18 :
    pcp000_odBoxOk 11
      ⟨131, 135, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_19 :
    pcp000_odBoxOk 11
      ⟨135, 139, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_20 :
    pcp000_odBoxOk 11
      ⟨139, 143, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_21 :
    pcp000_odBoxOk 11
      ⟨143, 151, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_22 :
    pcp000_odBoxOk 11
      ⟨151, 159, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_23 :
    pcp000_odBoxOk 11
      ⟨159, 167, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_24 :
    pcp000_odBoxOk 11
      ⟨167, 175, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_25 :
    pcp000_odBoxOk 11
      ⟨175, 183, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_26 :
    pcp000_odBoxOk 11
      ⟨183, 191, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_27 :
    pcp000_odBoxOk 11
      ⟨191, 199, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_28 :
    pcp000_odBoxOk 11
      ⟨199, 207, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_29 :
    pcp000_odBoxOk 11
      ⟨207, 215, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_30 :
    pcp000_odBoxOk 11
      ⟨215, 223, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_31 :
    pcp000_odBoxOk 11
      ⟨223, 231, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_32 :
    pcp000_odBoxOk 11
      ⟨231, 247, 8, 20, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_33 :
    pcp000_odBoxOk 11
      ⟨247, 263, 8, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_34 :
    pcp000_odBoxOk 11
      ⟨263, 279, 8, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_35 :
    pcp000_odBoxOk 11
      ⟨279, 295, 8, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_36 :
    pcp000_odBoxOk 11
      ⟨295, 311, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_37 :
    pcp000_odBoxOk 11
      ⟨311, 327, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_38 :
    pcp000_odBoxOk 11
      ⟨327, 343, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_39 :
    pcp000_odBoxOk 11
      ⟨343, 359, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od11_s0_40 :
    pcp000_odBoxOk 11
      ⟨359, 384, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp000_od11_s0_boxes : List OddFastBox :=
  [⟨96, 97, 8, 36, 9, 4, true⟩, ⟨97, 98, 8, 36, 8, 1, true⟩, ⟨98, 99, 8, 36, 8, 1, true⟩,
   ⟨99, 100, 8, 36, 8, 1, true⟩, ⟨100, 101, 8, 36, 8, 1, false⟩, ⟨101, 102, 8, 36, 8, 1, false⟩,
   ⟨102, 103, 8, 36, 7, 1, false⟩, ⟨103, 104, 8, 36, 7, 1, false⟩, ⟨104, 105, 8, 35, 7, 1, false⟩,
   ⟨105, 107, 8, 35, 8, 1, false⟩, ⟨107, 109, 8, 35, 7, 1, false⟩, ⟨109, 111, 8, 35, 6, 1, false⟩,
   ⟨111, 113, 8, 35, 6, 1, false⟩, ⟨113, 115, 8, 34, 6, 1, false⟩, ⟨115, 119, 8, 34, 7, 1, false⟩,
   ⟨119, 123, 8, 34, 6, 1, false⟩, ⟨123, 127, 8, 33, 6, 1, false⟩, ⟨127, 131, 8, 33, 6, 1, false⟩,
   ⟨131, 135, 8, 32, 5, 1, false⟩, ⟨135, 139, 8, 32, 6, 0, false⟩, ⟨139, 143, 8, 31, 6, 0, false⟩,
   ⟨143, 151, 8, 31, 7, 1, false⟩, ⟨151, 159, 8, 30, 6, 1, false⟩, ⟨159, 167, 8, 29, 6, 0, false⟩,
   ⟨167, 175, 8, 28, 6, 0, false⟩, ⟨175, 183, 8, 27, 6, 0, false⟩, ⟨183, 191, 8, 26, 5, 0, false⟩,
   ⟨191, 199, 8, 25, 5, 0, false⟩, ⟨199, 207, 8, 24, 5, 0, false⟩, ⟨207, 215, 8, 23, 5, 0, false⟩,
   ⟨215, 223, 8, 22, 5, 0, false⟩, ⟨223, 231, 8, 21, 5, 0, false⟩, ⟨231, 247, 8, 20, 8, 0, false⟩,
   ⟨247, 263, 8, 18, 6, 0, false⟩, ⟨263, 279, 8, 16, 6, 0, false⟩, ⟨279, 295, 8, 14, 6, 0, false⟩,
   ⟨295, 311, 8, 12, 5, 0, false⟩, ⟨311, 327, 8, 10, 5, 0, false⟩, ⟨327, 343, 8, 8, 5, 0, false⟩,
   ⟨343, 359, 8, 6, 5, 0, false⟩, ⟨359, 384, 8, 4, 4, 0, false⟩]
theorem pcp000_od11_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 11 48 1 384 8 96 8 pcp000_od11_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od11_s0_40 <|
  checkOddSegFast_nil (by decide)

theorem pcp000_od11_s0 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 11
        96 8 384 8) :=
  pcp000_oddSeg 11 96 8 (by decide) 384 8 (by decide)
    pcp000_od11_s0_boxes rfl pcp000_od11_s0_ok

theorem pcp000_od12_s0_0 :
    pcp000_odBoxOk 12
      ⟨52, 53, 4, 35, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_1 :
    pcp000_odBoxOk 12
      ⟨53, 54, 4, 35, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_2 :
    pcp000_odBoxOk 12
      ⟨108, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_3 :
    pcp000_odBoxOk 12
      ⟨109, 111, 8, 35, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_4 :
    pcp000_odBoxOk 12
      ⟨111, 112, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_5 :
    pcp000_odBoxOk 12
      ⟨112, 113, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_6 :
    pcp000_odBoxOk 12
      ⟨113, 114, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_7 :
    pcp000_odBoxOk 12
      ⟨114, 115, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_8 :
    pcp000_odBoxOk 12
      ⟨115, 116, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_9 :
    pcp000_odBoxOk 12
      ⟨116, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_10 :
    pcp000_odBoxOk 12
      ⟨117, 118, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_11 :
    pcp000_odBoxOk 12
      ⟨118, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_12 :
    pcp000_odBoxOk 12
      ⟨119, 120, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_13 :
    pcp000_odBoxOk 12
      ⟨120, 121, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_14 :
    pcp000_odBoxOk 12
      ⟨121, 122, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_15 :
    pcp000_odBoxOk 12
      ⟨122, 123, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_16 :
    pcp000_odBoxOk 12
      ⟨123, 124, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_17 :
    pcp000_odBoxOk 12
      ⟨124, 125, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_18 :
    pcp000_odBoxOk 12
      ⟨125, 126, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_19 :
    pcp000_odBoxOk 12
      ⟨63, 64, 4, 33, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_20 :
    pcp000_odBoxOk 12
      ⟨64, 65, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_21 :
    pcp000_odBoxOk 12
      ⟨65, 66, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_22 :
    pcp000_odBoxOk 12
      ⟨66, 67, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_23 :
    pcp000_odBoxOk 12
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_24 :
    pcp000_odBoxOk 12
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_25 :
    pcp000_odBoxOk 12
      ⟨69, 70, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_26 :
    pcp000_odBoxOk 12
      ⟨70, 71, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_27 :
    pcp000_odBoxOk 12
      ⟨71, 72, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_28 :
    pcp000_odBoxOk 12
      ⟨72, 73, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_29 :
    pcp000_odBoxOk 12
      ⟨73, 74, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_30 :
    pcp000_odBoxOk 12
      ⟨74, 75, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_31 :
    pcp000_odBoxOk 12
      ⟨75, 77, 4, 30, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_32 :
    pcp000_odBoxOk 12
      ⟨77, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_33 :
    pcp000_odBoxOk 12
      ⟨79, 81, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_34 :
    pcp000_odBoxOk 12
      ⟨81, 83, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_35 :
    pcp000_odBoxOk 12
      ⟨83, 85, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_36 :
    pcp000_odBoxOk 12
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_37 :
    pcp000_odBoxOk 12
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_38 :
    pcp000_odBoxOk 12
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_39 :
    pcp000_odBoxOk 12
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_40 :
    pcp000_odBoxOk 12
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_41 :
    pcp000_odBoxOk 12
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_42 :
    pcp000_odBoxOk 12
      ⟨97, 101, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_43 :
    pcp000_odBoxOk 12
      ⟨101, 105, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_44 :
    pcp000_odBoxOk 12
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_45 :
    pcp000_odBoxOk 12
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_46 :
    pcp000_odBoxOk 12
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_47 :
    pcp000_odBoxOk 12
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_48 :
    pcp000_odBoxOk 12
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_49 :
    pcp000_odBoxOk 12
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_50 :
    pcp000_odBoxOk 12
      ⟨129, 133, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_51 :
    pcp000_odBoxOk 12
      ⟨133, 137, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_52 :
    pcp000_odBoxOk 12
      ⟨137, 141, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_53 :
    pcp000_odBoxOk 12
      ⟨141, 145, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_54 :
    pcp000_odBoxOk 12
      ⟨145, 149, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_55 :
    pcp000_odBoxOk 12
      ⟨149, 157, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_56 :
    pcp000_odBoxOk 12
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_57 :
    pcp000_odBoxOk 12
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_58 :
    pcp000_odBoxOk 12
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_59 :
    pcp000_odBoxOk 12
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od12_s0_60 :
    pcp000_odBoxOk 12
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp000_od12_s0_boxes : List OddFastBox :=
  [⟨52, 53, 4, 35, 8, 1, true⟩, ⟨53, 54, 4, 35, 8, 1, true⟩, ⟨108, 109, 8, 35, 6, 1, false⟩,
   ⟨109, 111, 8, 35, 12, 1, false⟩, ⟨111, 112, 8, 35, 6, 1, false⟩,
   ⟨112, 113, 8, 34, 6, 1, false⟩, ⟨113, 114, 8, 34, 6, 1, false⟩, ⟨114, 115, 8, 34, 6, 1, false⟩,
   ⟨115, 116, 8, 34, 6, 1, false⟩, ⟨116, 117, 8, 34, 6, 1, false⟩, ⟨117, 118, 8, 34, 6, 1, false⟩,
   ⟨118, 119, 8, 34, 6, 1, false⟩, ⟨119, 120, 8, 34, 6, 1, false⟩, ⟨120, 121, 8, 33, 6, 1, false⟩,
   ⟨121, 122, 8, 33, 6, 1, false⟩, ⟨122, 123, 8, 33, 6, 1, false⟩, ⟨123, 124, 8, 33, 6, 1, false⟩,
   ⟨124, 125, 8, 33, 6, 1, false⟩, ⟨125, 126, 8, 33, 6, 1, false⟩, ⟨63, 64, 4, 33, 9, 1, false⟩,
   ⟨64, 65, 4, 32, 7, 1, false⟩, ⟨65, 66, 4, 32, 7, 1, false⟩, ⟨66, 67, 4, 32, 7, 1, false⟩,
   ⟨67, 68, 4, 32, 6, 1, false⟩, ⟨68, 69, 4, 31, 6, 1, false⟩, ⟨69, 70, 4, 31, 6, 1, false⟩,
   ⟨70, 71, 4, 31, 5, 1, false⟩, ⟨71, 72, 4, 31, 5, 1, false⟩, ⟨72, 73, 4, 30, 5, 1, false⟩,
   ⟨73, 74, 4, 30, 5, 1, false⟩, ⟨74, 75, 4, 30, 5, 1, false⟩, ⟨75, 77, 4, 30, 8, 1, false⟩,
   ⟨77, 79, 4, 29, 6, 1, false⟩, ⟨79, 81, 4, 29, 6, 1, false⟩, ⟨81, 83, 4, 28, 5, 1, false⟩,
   ⟨83, 85, 4, 28, 5, 1, false⟩, ⟨85, 87, 4, 27, 6, 0, false⟩, ⟨87, 89, 4, 27, 5, 0, false⟩,
   ⟨89, 91, 4, 26, 5, 0, false⟩, ⟨91, 93, 4, 26, 5, 0, false⟩, ⟨93, 95, 4, 25, 5, 0, false⟩,
   ⟨95, 97, 4, 25, 5, 0, false⟩, ⟨97, 101, 4, 24, 7, 1, false⟩, ⟨101, 105, 4, 23, 7, 0, false⟩,
   ⟨105, 109, 4, 22, 5, 0, false⟩, ⟨109, 113, 4, 21, 5, 0, false⟩, ⟨113, 117, 4, 20, 5, 0, false⟩,
   ⟨117, 121, 4, 19, 5, 0, false⟩, ⟨121, 125, 4, 18, 5, 0, false⟩, ⟨125, 129, 4, 17, 5, 0, false⟩,
   ⟨129, 133, 4, 16, 4, 0, false⟩, ⟨133, 137, 4, 15, 4, 0, false⟩, ⟨137, 141, 4, 14, 4, 0, false⟩,
   ⟨141, 145, 4, 13, 4, 0, false⟩, ⟨145, 149, 4, 12, 4, 0, false⟩, ⟨149, 157, 4, 11, 7, 0, false⟩,
   ⟨157, 165, 4, 9, 5, 0, false⟩, ⟨165, 173, 4, 7, 5, 0, false⟩, ⟨173, 181, 4, 5, 5, 0, false⟩,
   ⟨362, 373, 8, 3, 3, 0, false⟩, ⟨373, 384, 8, 2, 2, 0, false⟩]
theorem pcp000_od12_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 12 48 1 384 8 52 4 pcp000_od12_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od12_s0_60 <|
  checkOddSegFast_nil (by decide)

theorem pcp000_od12_s0 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 12
        52 4 384 8) :=
  pcp000_oddSeg 12 52 4 (by decide) 384 8 (by decide)
    pcp000_od12_s0_boxes rfl pcp000_od12_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
