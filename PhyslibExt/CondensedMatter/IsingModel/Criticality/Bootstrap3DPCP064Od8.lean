/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP064Core

/-!
# Parent Odd Continuum Chunk 8 for `[103/200,517/1000]x[63/50,127/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp064_od8_s0_0 :
    pcp064_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_1 :
    pcp064_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_2 :
    pcp064_odBoxOk 8
      ⟨74, 75, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_3 :
    pcp064_odBoxOk 8
      ⟨150, 151, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_4 :
    pcp064_odBoxOk 8
      ⟨151, 152, 16, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_5 :
    pcp064_odBoxOk 8
      ⟨152, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_6 :
    pcp064_odBoxOk 8
      ⟨153, 154, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_7 :
    pcp064_odBoxOk 8
      ⟨154, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_8 :
    pcp064_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_9 :
    pcp064_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_10 :
    pcp064_odBoxOk 8
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_11 :
    pcp064_odBoxOk 8
      ⟨158, 159, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_12 :
    pcp064_odBoxOk 8
      ⟨159, 160, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_13 :
    pcp064_odBoxOk 8
      ⟨160, 161, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_14 :
    pcp064_odBoxOk 8
      ⟨161, 162, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_15 :
    pcp064_odBoxOk 8
      ⟨81, 82, 8, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_16 :
    pcp064_odBoxOk 8
      ⟨82, 83, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_17 :
    pcp064_odBoxOk 8
      ⟨83, 84, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_18 :
    pcp064_odBoxOk 8
      ⟨84, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_19 :
    pcp064_odBoxOk 8
      ⟨85, 86, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_20 :
    pcp064_odBoxOk 8
      ⟨43, 44, 4, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_21 :
    pcp064_odBoxOk 8
      ⟨44, 45, 4, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_22 :
    pcp064_odBoxOk 8
      ⟨45, 46, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_23 :
    pcp064_odBoxOk 8
      ⟨46, 47, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_24 :
    pcp064_odBoxOk 8
      ⟨47, 48, 4, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_25 :
    pcp064_odBoxOk 8
      ⟨48, 49, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_26 :
    pcp064_odBoxOk 8
      ⟨49, 51, 4, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_27 :
    pcp064_odBoxOk 8
      ⟨51, 53, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_28 :
    pcp064_odBoxOk 8
      ⟨53, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_29 :
    pcp064_odBoxOk 8
      ⟨55, 57, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_30 :
    pcp064_odBoxOk 8
      ⟨57, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_31 :
    pcp064_odBoxOk 8
      ⟨59, 61, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_32 :
    pcp064_odBoxOk 8
      ⟨61, 63, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_33 :
    pcp064_odBoxOk 8
      ⟨63, 67, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_34 :
    pcp064_odBoxOk 8
      ⟨67, 71, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_35 :
    pcp064_odBoxOk 8
      ⟨71, 75, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_36 :
    pcp064_odBoxOk 8
      ⟨75, 79, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_37 :
    pcp064_odBoxOk 8
      ⟨79, 83, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_38 :
    pcp064_odBoxOk 8
      ⟨83, 87, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_39 :
    pcp064_odBoxOk 8
      ⟨87, 95, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_40 :
    pcp064_odBoxOk 8
      ⟨95, 103, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_41 :
    pcp064_odBoxOk 8
      ⟨103, 111, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_42 :
    pcp064_odBoxOk 8
      ⟨111, 119, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_43 :
    pcp064_odBoxOk 8
      ⟨119, 127, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_44 :
    pcp064_odBoxOk 8
      ⟨127, 135, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_45 :
    pcp064_odBoxOk 8
      ⟨135, 143, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_46 :
    pcp064_odBoxOk 8
      ⟨143, 159, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_47 :
    pcp064_odBoxOk 8
      ⟨159, 175, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_48 :
    pcp064_odBoxOk 8
      ⟨175, 191, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od8_s0_49 :
    pcp064_odBoxOk 8
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp064_od8_s0_boxes : List OddFastBox :=
  [⟨72, 73, 8, 39, 9, 1, true⟩, ⟨73, 74, 8, 39, 9, 1, true⟩, ⟨74, 75, 8, 39, 10, 1, true⟩,
   ⟨150, 151, 16, 39, 8, 1, true⟩, ⟨151, 152, 16, 39, 9, 1, true⟩,
   ⟨152, 153, 16, 39, 9, 1, false⟩, ⟨153, 154, 16, 39, 9, 1, false⟩,
   ⟨154, 155, 16, 39, 9, 1, false⟩, ⟨155, 156, 16, 39, 9, 1, false⟩,
   ⟨156, 157, 16, 39, 9, 1, false⟩, ⟨157, 158, 16, 39, 9, 1, false⟩,
   ⟨158, 159, 16, 39, 9, 1, false⟩, ⟨159, 160, 16, 39, 9, 1, false⟩,
   ⟨160, 161, 16, 38, 8, 1, false⟩, ⟨161, 162, 16, 38, 8, 1, false⟩, ⟨81, 82, 8, 38, 9, 1, false⟩,
   ⟨82, 83, 8, 38, 8, 1, false⟩, ⟨83, 84, 8, 38, 8, 1, false⟩, ⟨84, 85, 8, 38, 7, 1, false⟩,
   ⟨85, 86, 8, 38, 7, 1, false⟩, ⟨43, 44, 4, 38, 10, 1, false⟩, ⟨44, 45, 4, 37, 8, 1, false⟩,
   ⟨45, 46, 4, 37, 7, 1, false⟩, ⟨46, 47, 4, 37, 7, 1, false⟩, ⟨47, 48, 4, 37, 6, 1, false⟩,
   ⟨48, 49, 4, 36, 6, 1, false⟩, ⟨49, 51, 4, 36, 9, 1, false⟩, ⟨51, 53, 4, 36, 7, 1, false⟩,
   ⟨53, 55, 4, 35, 6, 1, false⟩, ⟨55, 57, 4, 35, 6, 1, false⟩, ⟨57, 59, 4, 34, 6, 1, false⟩,
   ⟨59, 61, 4, 34, 5, 1, false⟩, ⟨61, 63, 4, 33, 5, 1, false⟩, ⟨63, 67, 4, 33, 7, 1, false⟩,
   ⟨67, 71, 4, 32, 6, 1, false⟩, ⟨71, 75, 4, 31, 6, 1, false⟩, ⟨75, 79, 4, 30, 5, 1, false⟩,
   ⟨79, 83, 4, 29, 7, 0, false⟩, ⟨83, 87, 4, 28, 6, 0, false⟩, ⟨87, 95, 4, 27, 7, 1, false⟩,
   ⟨95, 103, 4, 25, 7, 0, false⟩, ⟨103, 111, 4, 23, 6, 0, false⟩, ⟨111, 119, 4, 21, 5, 0, false⟩,
   ⟨119, 127, 4, 19, 5, 0, false⟩, ⟨127, 135, 4, 17, 5, 0, false⟩, ⟨135, 143, 4, 15, 5, 0, false⟩,
   ⟨143, 159, 4, 13, 7, 0, false⟩, ⟨159, 175, 4, 9, 6, 0, false⟩, ⟨175, 191, 4, 5, 4, 0, false⟩,
   ⟨191, 192, 4, 1, 1, 0, false⟩]
theorem pcp064_od8_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp064_pPos pcp064_pNeg pcp064_pPosCol pcp064_pNegCol
      515 517 1260 1270 1000 8 48 1 192 4 72 8 pcp064_od8_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od8_s0_49 <|
  checkOddSegFast_nil (by decide)

theorem pcp064_od8_s0 :
    OnRect 515 517 1260 1270 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp064_alpha 48 1 8
        72 8 192 4) :=
  pcp064_oddSeg 8 72 8 (by decide) 192 4 (by decide)
    pcp064_od8_s0_boxes rfl pcp064_od8_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
