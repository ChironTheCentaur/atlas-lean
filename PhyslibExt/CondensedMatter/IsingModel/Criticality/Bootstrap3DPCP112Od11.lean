/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP112Core

/-!
# Parent Odd Continuum Chunk 11 for `[517/1000,324/625]x[27/20,541/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp112_od11_s0_0 :
    pcp112_odBoxOk 11
      ⟨96, 97, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_1 :
    pcp112_odBoxOk 11
      ⟨97, 98, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_2 :
    pcp112_odBoxOk 11
      ⟨98, 99, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_3 :
    pcp112_odBoxOk 11
      ⟨99, 100, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_4 :
    pcp112_odBoxOk 11
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_5 :
    pcp112_odBoxOk 11
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_6 :
    pcp112_odBoxOk 11
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_7 :
    pcp112_odBoxOk 11
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_8 :
    pcp112_odBoxOk 11
      ⟨104, 105, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_9 :
    pcp112_odBoxOk 11
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_10 :
    pcp112_odBoxOk 11
      ⟨106, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_11 :
    pcp112_odBoxOk 11
      ⟨107, 108, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_12 :
    pcp112_odBoxOk 11
      ⟨108, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_13 :
    pcp112_odBoxOk 11
      ⟨109, 111, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_14 :
    pcp112_odBoxOk 11
      ⟨111, 113, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_15 :
    pcp112_odBoxOk 11
      ⟨113, 115, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_16 :
    pcp112_odBoxOk 11
      ⟨115, 117, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_17 :
    pcp112_odBoxOk 11
      ⟨117, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_18 :
    pcp112_odBoxOk 11
      ⟨119, 121, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_19 :
    pcp112_odBoxOk 11
      ⟨121, 123, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_20 :
    pcp112_odBoxOk 11
      ⟨123, 125, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_21 :
    pcp112_odBoxOk 11
      ⟨125, 127, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_22 :
    pcp112_odBoxOk 11
      ⟨127, 129, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_23 :
    pcp112_odBoxOk 11
      ⟨129, 133, 8, 32, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_24 :
    pcp112_odBoxOk 11
      ⟨133, 137, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_25 :
    pcp112_odBoxOk 11
      ⟨137, 141, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_26 :
    pcp112_odBoxOk 11
      ⟨141, 145, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_27 :
    pcp112_odBoxOk 11
      ⟨145, 149, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_28 :
    pcp112_odBoxOk 11
      ⟨149, 153, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_29 :
    pcp112_odBoxOk 11
      ⟨153, 157, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_30 :
    pcp112_odBoxOk 11
      ⟨157, 161, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_31 :
    pcp112_odBoxOk 11
      ⟨161, 165, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_32 :
    pcp112_odBoxOk 11
      ⟨165, 169, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_33 :
    pcp112_odBoxOk 11
      ⟨169, 177, 8, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_34 :
    pcp112_odBoxOk 11
      ⟨177, 185, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_35 :
    pcp112_odBoxOk 11
      ⟨185, 193, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_36 :
    pcp112_odBoxOk 11
      ⟨193, 201, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_37 :
    pcp112_odBoxOk 11
      ⟨201, 209, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_38 :
    pcp112_odBoxOk 11
      ⟨209, 217, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_39 :
    pcp112_odBoxOk 11
      ⟨217, 225, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_40 :
    pcp112_odBoxOk 11
      ⟨225, 233, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_41 :
    pcp112_odBoxOk 11
      ⟨233, 241, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_42 :
    pcp112_odBoxOk 11
      ⟨241, 257, 8, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_43 :
    pcp112_odBoxOk 11
      ⟨257, 273, 8, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_44 :
    pcp112_odBoxOk 11
      ⟨273, 289, 8, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_45 :
    pcp112_odBoxOk 11
      ⟨289, 305, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_46 :
    pcp112_odBoxOk 11
      ⟨305, 321, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_47 :
    pcp112_odBoxOk 11
      ⟨321, 337, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_48 :
    pcp112_odBoxOk 11
      ⟨337, 353, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_49 :
    pcp112_odBoxOk 11
      ⟨706, 737, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od11_s0_50 :
    pcp112_odBoxOk 11
      ⟨737, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp112_od11_s0_boxes : List OddFastBox :=
  [⟨96, 97, 8, 36, 7, 1, true⟩, ⟨97, 98, 8, 36, 7, 1, true⟩, ⟨98, 99, 8, 36, 7, 1, true⟩,
   ⟨99, 100, 8, 36, 7, 1, true⟩, ⟨100, 101, 8, 36, 7, 1, false⟩, ⟨101, 102, 8, 36, 7, 1, false⟩,
   ⟨102, 103, 8, 36, 7, 1, false⟩, ⟨103, 104, 8, 36, 7, 1, false⟩, ⟨104, 105, 8, 35, 7, 1, false⟩,
   ⟨105, 106, 8, 35, 6, 1, false⟩, ⟨106, 107, 8, 35, 6, 1, false⟩, ⟨107, 108, 8, 35, 6, 1, false⟩,
   ⟨108, 109, 8, 35, 6, 1, false⟩, ⟨109, 111, 8, 35, 9, 1, false⟩, ⟨111, 113, 8, 35, 8, 1, false⟩,
   ⟨113, 115, 8, 34, 7, 1, false⟩, ⟨115, 117, 8, 34, 7, 1, false⟩, ⟨117, 119, 8, 34, 6, 1, false⟩,
   ⟨119, 121, 8, 34, 6, 1, false⟩, ⟨121, 123, 8, 33, 6, 1, false⟩, ⟨123, 125, 8, 33, 6, 1, false⟩,
   ⟨125, 127, 8, 33, 6, 1, false⟩, ⟨127, 129, 8, 33, 6, 1, false⟩, ⟨129, 133, 8, 32, 8, 1, false⟩,
   ⟨133, 137, 8, 32, 7, 1, false⟩, ⟨137, 141, 8, 31, 6, 1, false⟩, ⟨141, 145, 8, 31, 6, 1, false⟩,
   ⟨145, 149, 8, 30, 6, 1, false⟩, ⟨149, 153, 8, 30, 6, 0, false⟩, ⟨153, 157, 8, 29, 6, 0, false⟩,
   ⟨157, 161, 8, 29, 6, 0, false⟩, ⟨161, 165, 8, 28, 6, 0, false⟩, ⟨165, 169, 8, 28, 5, 0, false⟩,
   ⟨169, 177, 8, 27, 7, 1, false⟩, ⟨177, 185, 8, 26, 6, 0, false⟩, ⟨185, 193, 8, 25, 6, 0, false⟩,
   ⟨193, 201, 8, 24, 6, 0, false⟩, ⟨201, 209, 8, 23, 5, 0, false⟩, ⟨209, 217, 8, 22, 5, 0, false⟩,
   ⟨217, 225, 8, 21, 5, 0, false⟩, ⟨225, 233, 8, 20, 5, 0, false⟩, ⟨233, 241, 8, 19, 4, 0, false⟩,
   ⟨241, 257, 8, 18, 7, 0, false⟩, ⟨257, 273, 8, 16, 6, 0, false⟩, ⟨273, 289, 8, 14, 6, 0, false⟩,
   ⟨289, 305, 8, 12, 5, 0, false⟩, ⟨305, 321, 8, 10, 5, 0, false⟩, ⟨321, 337, 8, 8, 5, 0, false⟩,
   ⟨337, 353, 8, 6, 4, 0, false⟩, ⟨706, 737, 16, 4, 4, 0, false⟩, ⟨737, 768, 16, 2, 2, 0, false⟩]
theorem pcp112_od11_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp112_pPos pcp112_pNeg pcp112_pPosCol pcp112_pNegCol
      5170 5184 13500 13525 10000 11 48 1 768 16 96 8 pcp112_od11_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od11_s0_50 <|
  checkOddSegFast_nil (by decide)

theorem pcp112_od11_s0 :
    OnRect 5170 5184 13500 13525 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp112_alpha 48 1 11
        96 8 768 16) :=
  pcp112_oddSeg 11 96 8 (by decide) 768 16 (by decide)
    pcp112_od11_s0_boxes rfl pcp112_od11_s0_ok

theorem pcp112_od12_s0_0 :
    pcp112_odBoxOk 12
      ⟨104, 105, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_1 :
    pcp112_odBoxOk 12
      ⟨105, 106, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_2 :
    pcp112_odBoxOk 12
      ⟨106, 107, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_3 :
    pcp112_odBoxOk 12
      ⟨107, 108, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_4 :
    pcp112_odBoxOk 12
      ⟨108, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_5 :
    pcp112_odBoxOk 12
      ⟨109, 110, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_6 :
    pcp112_odBoxOk 12
      ⟨110, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_7 :
    pcp112_odBoxOk 12
      ⟨111, 112, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_8 :
    pcp112_odBoxOk 12
      ⟨112, 113, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_9 :
    pcp112_odBoxOk 12
      ⟨113, 114, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_10 :
    pcp112_odBoxOk 12
      ⟨57, 58, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_11 :
    pcp112_odBoxOk 12
      ⟨58, 59, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_12 :
    pcp112_odBoxOk 12
      ⟨59, 60, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_13 :
    pcp112_odBoxOk 12
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_14 :
    pcp112_odBoxOk 12
      ⟨61, 62, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_15 :
    pcp112_odBoxOk 12
      ⟨62, 63, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_16 :
    pcp112_odBoxOk 12
      ⟨63, 64, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_17 :
    pcp112_odBoxOk 12
      ⟨64, 65, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_18 :
    pcp112_odBoxOk 12
      ⟨65, 66, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_19 :
    pcp112_odBoxOk 12
      ⟨66, 67, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_20 :
    pcp112_odBoxOk 12
      ⟨67, 68, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_21 :
    pcp112_odBoxOk 12
      ⟨68, 69, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_22 :
    pcp112_odBoxOk 12
      ⟨69, 70, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_23 :
    pcp112_odBoxOk 12
      ⟨70, 71, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_24 :
    pcp112_odBoxOk 12
      ⟨71, 72, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_25 :
    pcp112_odBoxOk 12
      ⟨36, 37, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_26 :
    pcp112_odBoxOk 12
      ⟨37, 38, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_27 :
    pcp112_odBoxOk 12
      ⟨38, 39, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_28 :
    pcp112_odBoxOk 12
      ⟨39, 40, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_29 :
    pcp112_odBoxOk 12
      ⟨40, 41, 2, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_30 :
    pcp112_odBoxOk 12
      ⟨41, 42, 2, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_31 :
    pcp112_odBoxOk 12
      ⟨42, 43, 2, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_32 :
    pcp112_odBoxOk 12
      ⟨43, 44, 2, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_33 :
    pcp112_odBoxOk 12
      ⟨44, 45, 2, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_34 :
    pcp112_odBoxOk 12
      ⟨45, 46, 2, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_35 :
    pcp112_odBoxOk 12
      ⟨46, 47, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_36 :
    pcp112_odBoxOk 12
      ⟨47, 48, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_37 :
    pcp112_odBoxOk 12
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_38 :
    pcp112_odBoxOk 12
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_39 :
    pcp112_odBoxOk 12
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_40 :
    pcp112_odBoxOk 12
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_41 :
    pcp112_odBoxOk 12
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_42 :
    pcp112_odBoxOk 12
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_43 :
    pcp112_odBoxOk 12
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_44 :
    pcp112_odBoxOk 12
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_45 :
    pcp112_odBoxOk 12
      ⟨28, 29, 1, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_46 :
    pcp112_odBoxOk 12
      ⟨29, 30, 1, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_47 :
    pcp112_odBoxOk 12
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_48 :
    pcp112_odBoxOk 12
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_49 :
    pcp112_odBoxOk 12
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_50 :
    pcp112_odBoxOk 12
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_51 :
    pcp112_odBoxOk 12
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_52 :
    pcp112_odBoxOk 12
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_53 :
    pcp112_odBoxOk 12
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_54 :
    pcp112_odBoxOk 12
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_55 :
    pcp112_odBoxOk 12
      ⟨38, 39, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_56 :
    pcp112_odBoxOk 12
      ⟨39, 40, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_57 :
    pcp112_odBoxOk 12
      ⟨40, 41, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_58 :
    pcp112_odBoxOk 12
      ⟨41, 42, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_59 :
    pcp112_odBoxOk 12
      ⟨42, 44, 1, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_60 :
    pcp112_odBoxOk 12
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp112_od12_s0_61 :
    pcp112_odBoxOk 12
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp112_od12_s0_boxes : List OddFastBox :=
  [⟨104, 105, 8, 35, 7, 1, true⟩, ⟨105, 106, 8, 35, 7, 1, true⟩, ⟨106, 107, 8, 35, 7, 1, true⟩,
   ⟨107, 108, 8, 35, 7, 1, true⟩, ⟨108, 109, 8, 35, 7, 1, false⟩, ⟨109, 110, 8, 35, 6, 1, false⟩,
   ⟨110, 111, 8, 35, 6, 1, false⟩, ⟨111, 112, 8, 35, 6, 1, false⟩, ⟨112, 113, 8, 34, 6, 1, false⟩,
   ⟨113, 114, 8, 34, 5, 1, false⟩, ⟨57, 58, 4, 34, 8, 1, false⟩, ⟨58, 59, 4, 34, 7, 1, false⟩,
   ⟨59, 60, 4, 34, 7, 1, false⟩, ⟨60, 61, 4, 33, 6, 1, false⟩, ⟨61, 62, 4, 33, 6, 1, false⟩,
   ⟨62, 63, 4, 33, 5, 1, false⟩, ⟨63, 64, 4, 33, 5, 1, false⟩, ⟨64, 65, 4, 32, 5, 1, false⟩,
   ⟨65, 66, 4, 32, 5, 1, false⟩, ⟨66, 67, 4, 32, 5, 1, false⟩, ⟨67, 68, 4, 32, 5, 1, false⟩,
   ⟨68, 69, 4, 31, 5, 1, false⟩, ⟨69, 70, 4, 31, 5, 1, false⟩, ⟨70, 71, 4, 31, 5, 1, false⟩,
   ⟨71, 72, 4, 31, 5, 1, false⟩, ⟨36, 37, 2, 30, 7, 1, false⟩, ⟨37, 38, 2, 30, 7, 1, false⟩,
   ⟨38, 39, 2, 29, 6, 1, false⟩, ⟨39, 40, 2, 29, 6, 1, false⟩, ⟨40, 41, 2, 28, 5, 1, false⟩,
   ⟨41, 42, 2, 28, 5, 1, false⟩, ⟨42, 43, 2, 27, 5, 1, false⟩, ⟨43, 44, 2, 27, 5, 1, false⟩,
   ⟨44, 45, 2, 26, 5, 1, false⟩, ⟨45, 46, 2, 26, 5, 1, false⟩, ⟨46, 47, 2, 25, 7, 0, false⟩,
   ⟨47, 48, 2, 25, 6, 0, false⟩, ⟨48, 49, 2, 24, 5, 0, false⟩, ⟨49, 50, 2, 24, 5, 0, false⟩,
   ⟨50, 51, 2, 23, 5, 0, false⟩, ⟨51, 52, 2, 23, 5, 0, false⟩, ⟨52, 53, 2, 22, 5, 0, false⟩,
   ⟨53, 54, 2, 22, 5, 0, false⟩, ⟨54, 55, 2, 21, 5, 0, false⟩, ⟨55, 56, 2, 21, 5, 0, false⟩,
   ⟨28, 29, 1, 20, 7, 1, false⟩, ⟨29, 30, 1, 19, 6, 1, false⟩, ⟨30, 31, 1, 18, 6, 0, false⟩,
   ⟨31, 32, 1, 17, 5, 0, false⟩, ⟨32, 33, 1, 16, 5, 0, false⟩, ⟨33, 34, 1, 15, 5, 0, false⟩,
   ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩, ⟨36, 37, 1, 12, 5, 0, false⟩,
   ⟨37, 38, 1, 11, 5, 0, false⟩, ⟨38, 39, 1, 10, 4, 0, false⟩, ⟨39, 40, 1, 9, 4, 0, false⟩,
   ⟨40, 41, 1, 8, 4, 0, false⟩, ⟨41, 42, 1, 7, 4, 0, false⟩, ⟨42, 44, 1, 6, 6, 1, false⟩,
   ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp112_od12_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp112_pPos pcp112_pNeg pcp112_pPosCol pcp112_pNegCol
      5170 5184 13500 13525 10000 12 48 1 48 1 104 8 pcp112_od12_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp112_od12_s0_61 <|
  checkOddSegFast_nil (by decide)

theorem pcp112_od12_s0 :
    OnRect 5170 5184 13500 13525 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp112_alpha 48 1 12
        104 8 48 1) :=
  pcp112_oddSeg 12 104 8 (by decide) 48 1 (by decide)
    pcp112_od12_s0_boxes rfl pcp112_od12_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
