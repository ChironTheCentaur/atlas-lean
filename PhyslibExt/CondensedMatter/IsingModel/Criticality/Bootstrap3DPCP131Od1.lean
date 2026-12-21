/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP131Core

/-!
# Parent Odd Continuum Chunk 1 for `[64/125,2051/4000]x[273/200,2187/1600]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp131_od1_s0_0 :
    pcp131_odBoxOk 1
      ⟨32, 33, 16, 46, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_1 :
    pcp131_odBoxOk 1
      ⟨33, 35, 16, 46, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_2 :
    pcp131_odBoxOk 1
      ⟨35, 37, 16, 46, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_3 :
    pcp131_odBoxOk 1
      ⟨37, 39, 16, 46, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_4 :
    pcp131_odBoxOk 1
      ⟨39, 41, 16, 46, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_5 :
    pcp131_odBoxOk 1
      ⟨41, 42, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_6 :
    pcp131_odBoxOk 1
      ⟨42, 43, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_7 :
    pcp131_odBoxOk 1
      ⟨43, 44, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_8 :
    pcp131_odBoxOk 1
      ⟨22, 23, 8, 46, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_9 :
    pcp131_odBoxOk 1
      ⟨23, 24, 8, 46, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_10 :
    pcp131_odBoxOk 1
      ⟨24, 25, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_11 :
    pcp131_odBoxOk 1
      ⟨25, 26, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_12 :
    pcp131_odBoxOk 1
      ⟨26, 27, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_13 :
    pcp131_odBoxOk 1
      ⟨27, 28, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_14 :
    pcp131_odBoxOk 1
      ⟨28, 29, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_15 :
    pcp131_odBoxOk 1
      ⟨29, 30, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_16 :
    pcp131_odBoxOk 1
      ⟨30, 31, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_17 :
    pcp131_odBoxOk 1
      ⟨31, 32, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_18 :
    pcp131_odBoxOk 1
      ⟨32, 33, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_19 :
    pcp131_odBoxOk 1
      ⟨33, 34, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_20 :
    pcp131_odBoxOk 1
      ⟨34, 35, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_21 :
    pcp131_odBoxOk 1
      ⟨35, 36, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_22 :
    pcp131_odBoxOk 1
      ⟨36, 37, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_23 :
    pcp131_odBoxOk 1
      ⟨37, 38, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_24 :
    pcp131_odBoxOk 1
      ⟨38, 39, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_25 :
    pcp131_odBoxOk 1
      ⟨39, 40, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_26 :
    pcp131_odBoxOk 1
      ⟨40, 41, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_27 :
    pcp131_odBoxOk 1
      ⟨41, 42, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_28 :
    pcp131_odBoxOk 1
      ⟨42, 43, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_29 :
    pcp131_odBoxOk 1
      ⟨43, 44, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_30 :
    pcp131_odBoxOk 1
      ⟨44, 45, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_31 :
    pcp131_odBoxOk 1
      ⟨45, 46, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_32 :
    pcp131_odBoxOk 1
      ⟨46, 47, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_33 :
    pcp131_odBoxOk 1
      ⟨47, 49, 8, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_34 :
    pcp131_odBoxOk 1
      ⟨49, 51, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_35 :
    pcp131_odBoxOk 1
      ⟨51, 53, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_36 :
    pcp131_odBoxOk 1
      ⟨53, 55, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_37 :
    pcp131_odBoxOk 1
      ⟨55, 57, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_38 :
    pcp131_odBoxOk 1
      ⟨57, 59, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_39 :
    pcp131_odBoxOk 1
      ⟨59, 61, 8, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_40 :
    pcp131_odBoxOk 1
      ⟨61, 63, 8, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_41 :
    pcp131_odBoxOk 1
      ⟨63, 65, 8, 41, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_42 :
    pcp131_odBoxOk 1
      ⟨65, 67, 8, 40, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_43 :
    pcp131_odBoxOk 1
      ⟨67, 69, 8, 40, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_44 :
    pcp131_odBoxOk 1
      ⟨69, 71, 8, 40, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_45 :
    pcp131_odBoxOk 1
      ⟨71, 75, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_46 :
    pcp131_odBoxOk 1
      ⟨75, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_47 :
    pcp131_odBoxOk 1
      ⟨79, 83, 8, 39, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_48 :
    pcp131_odBoxOk 1
      ⟨83, 87, 8, 38, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_49 :
    pcp131_odBoxOk 1
      ⟨87, 91, 8, 38, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_50 :
    pcp131_odBoxOk 1
      ⟨91, 95, 8, 37, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_51 :
    pcp131_odBoxOk 1
      ⟨95, 99, 8, 37, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_52 :
    pcp131_odBoxOk 1
      ⟨99, 103, 8, 36, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_53 :
    pcp131_odBoxOk 1
      ⟨103, 107, 8, 36, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_54 :
    pcp131_odBoxOk 1
      ⟨107, 111, 8, 35, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_55 :
    pcp131_odBoxOk 1
      ⟨111, 115, 8, 35, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_56 :
    pcp131_odBoxOk 1
      ⟨115, 123, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_57 :
    pcp131_odBoxOk 1
      ⟨123, 131, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_58 :
    pcp131_odBoxOk 1
      ⟨131, 139, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_59 :
    pcp131_odBoxOk 1
      ⟨139, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_60 :
    pcp131_odBoxOk 1
      ⟨147, 155, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_61 :
    pcp131_odBoxOk 1
      ⟨155, 163, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_62 :
    pcp131_odBoxOk 1
      ⟨163, 171, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_63 :
    pcp131_odBoxOk 1
      ⟨171, 179, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_64 :
    pcp131_odBoxOk 1
      ⟨179, 187, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_65 :
    pcp131_odBoxOk 1
      ⟨187, 195, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_66 :
    pcp131_odBoxOk 1
      ⟨195, 203, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_67 :
    pcp131_odBoxOk 1
      ⟨203, 219, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_68 :
    pcp131_odBoxOk 1
      ⟨219, 235, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_69 :
    pcp131_odBoxOk 1
      ⟨235, 251, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_70 :
    pcp131_odBoxOk 1
      ⟨251, 267, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_71 :
    pcp131_odBoxOk 1
      ⟨267, 283, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_72 :
    pcp131_odBoxOk 1
      ⟨283, 299, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_73 :
    pcp131_odBoxOk 1
      ⟨299, 315, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_74 :
    pcp131_odBoxOk 1
      ⟨315, 331, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_75 :
    pcp131_odBoxOk 1
      ⟨331, 347, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_76 :
    pcp131_odBoxOk 1
      ⟨347, 363, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od1_s0_77 :
    pcp131_odBoxOk 1
      ⟨363, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp131_od1_s0_boxes : List OddFastBox :=
  [⟨32, 33, 16, 46, 11, 1, true⟩, ⟨33, 35, 16, 46, 13, 4, true⟩, ⟨35, 37, 16, 46, 12, 1, true⟩,
   ⟨37, 39, 16, 46, 10, 1, true⟩, ⟨39, 41, 16, 46, 10, 1, true⟩, ⟨41, 42, 16, 46, 8, 1, false⟩,
   ⟨42, 43, 16, 46, 8, 1, false⟩, ⟨43, 44, 16, 46, 8, 1, false⟩, ⟨22, 23, 8, 46, 10, 1, false⟩,
   ⟨23, 24, 8, 46, 9, 1, false⟩, ⟨24, 25, 8, 45, 9, 1, false⟩, ⟨25, 26, 8, 45, 9, 1, false⟩,
   ⟨26, 27, 8, 45, 9, 1, false⟩, ⟨27, 28, 8, 45, 9, 1, false⟩, ⟨28, 29, 8, 45, 9, 1, false⟩,
   ⟨29, 30, 8, 45, 9, 1, false⟩, ⟨30, 31, 8, 45, 9, 1, false⟩, ⟨31, 32, 8, 45, 9, 1, false⟩,
   ⟨32, 33, 8, 44, 9, 1, false⟩, ⟨33, 34, 8, 44, 9, 1, false⟩, ⟨34, 35, 8, 44, 9, 1, false⟩,
   ⟨35, 36, 8, 44, 9, 1, false⟩, ⟨36, 37, 8, 44, 9, 1, false⟩, ⟨37, 38, 8, 44, 9, 1, false⟩,
   ⟨38, 39, 8, 44, 9, 1, false⟩, ⟨39, 40, 8, 44, 9, 1, false⟩, ⟨40, 41, 8, 43, 8, 1, false⟩,
   ⟨41, 42, 8, 43, 8, 1, false⟩, ⟨42, 43, 8, 43, 8, 1, false⟩, ⟨43, 44, 8, 43, 8, 1, false⟩,
   ⟨44, 45, 8, 43, 7, 1, false⟩, ⟨45, 46, 8, 43, 7, 1, false⟩, ⟨46, 47, 8, 43, 7, 1, false⟩,
   ⟨47, 49, 8, 43, 10, 1, false⟩, ⟨49, 51, 8, 42, 8, 1, false⟩, ⟨51, 53, 8, 42, 8, 1, false⟩,
   ⟨53, 55, 8, 42, 7, 1, false⟩, ⟨55, 57, 8, 42, 7, 1, false⟩, ⟨57, 59, 8, 41, 7, 1, false⟩,
   ⟨59, 61, 8, 41, 6, 1, false⟩, ⟨61, 63, 8, 41, 6, 1, false⟩, ⟨63, 65, 8, 41, 8, 0, false⟩,
   ⟨65, 67, 8, 40, 7, 0, false⟩, ⟨67, 69, 8, 40, 6, 0, false⟩, ⟨69, 71, 8, 40, 6, 0, false⟩,
   ⟨71, 75, 8, 40, 8, 1, false⟩, ⟨75, 79, 8, 39, 7, 1, false⟩, ⟨79, 83, 8, 39, 7, 0, false⟩,
   ⟨83, 87, 8, 38, 6, 0, false⟩, ⟨87, 91, 8, 38, 5, 0, false⟩, ⟨91, 95, 8, 37, 5, 0, false⟩,
   ⟨95, 99, 8, 37, 5, 0, false⟩, ⟨99, 103, 8, 36, 4, 0, false⟩, ⟨103, 107, 8, 36, 4, 0, false⟩,
   ⟨107, 111, 8, 35, 4, 0, false⟩, ⟨111, 115, 8, 35, 4, 0, false⟩, ⟨115, 123, 8, 34, 7, 1, false⟩,
   ⟨123, 131, 8, 33, 6, 0, false⟩, ⟨131, 139, 8, 32, 5, 0, false⟩, ⟨139, 147, 8, 31, 5, 0, false⟩,
   ⟨147, 155, 8, 30, 4, 0, false⟩, ⟨155, 163, 8, 29, 4, 0, false⟩, ⟨163, 171, 8, 28, 4, 0, false⟩,
   ⟨171, 179, 8, 27, 4, 0, false⟩, ⟨179, 187, 8, 26, 4, 0, false⟩, ⟨187, 195, 8, 25, 4, 0, false⟩,
   ⟨195, 203, 8, 24, 4, 0, false⟩, ⟨203, 219, 8, 23, 6, 0, false⟩, ⟨219, 235, 8, 21, 5, 0, false⟩,
   ⟨235, 251, 8, 19, 5, 0, false⟩, ⟨251, 267, 8, 17, 5, 0, false⟩, ⟨267, 283, 8, 15, 4, 0, false⟩,
   ⟨283, 299, 8, 13, 4, 0, false⟩, ⟨299, 315, 8, 11, 4, 0, false⟩, ⟨315, 331, 8, 9, 4, 0, false⟩,
   ⟨331, 347, 8, 7, 4, 0, false⟩, ⟨347, 363, 8, 5, 4, 0, false⟩, ⟨363, 384, 8, 3, 3, 0, false⟩]
theorem pcp131_od1_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 1 48 1 384 8 32 16 pcp131_od1_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od1_s0_77 <|
  checkOddSegFast_nil (by decide)

theorem pcp131_od1_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 1
        32 16 384 8) :=
  pcp131_oddSeg 1 32 16 (by decide) 384 8 (by decide)
    pcp131_od1_s0_boxes rfl pcp131_od1_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
