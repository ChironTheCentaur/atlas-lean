/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP102Core

/-!
# Parent Odd Continuum Chunk 1 for `[1027/2000,103/200]x[2169/1600,1089/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp102_od1_s0_0 :
    pcp102_odBoxOk 1
      ⟨16, 17, 8, 46, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_1 :
    pcp102_odBoxOk 1
      ⟨17, 18, 8, 46, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_2 :
    pcp102_odBoxOk 1
      ⟨18, 19, 8, 46, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_3 :
    pcp102_odBoxOk 1
      ⟨19, 20, 8, 46, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_4 :
    pcp102_odBoxOk 1
      ⟨40, 41, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_5 :
    pcp102_odBoxOk 1
      ⟨41, 42, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_6 :
    pcp102_odBoxOk 1
      ⟨21, 22, 8, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_7 :
    pcp102_odBoxOk 1
      ⟨22, 23, 8, 46, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_8 :
    pcp102_odBoxOk 1
      ⟨23, 24, 8, 46, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_9 :
    pcp102_odBoxOk 1
      ⟨24, 25, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_10 :
    pcp102_odBoxOk 1
      ⟨25, 26, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_11 :
    pcp102_odBoxOk 1
      ⟨26, 27, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_12 :
    pcp102_odBoxOk 1
      ⟨27, 28, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_13 :
    pcp102_odBoxOk 1
      ⟨28, 29, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_14 :
    pcp102_odBoxOk 1
      ⟨29, 30, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_15 :
    pcp102_odBoxOk 1
      ⟨30, 31, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_16 :
    pcp102_odBoxOk 1
      ⟨31, 32, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_17 :
    pcp102_odBoxOk 1
      ⟨32, 33, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_18 :
    pcp102_odBoxOk 1
      ⟨33, 34, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_19 :
    pcp102_odBoxOk 1
      ⟨34, 35, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_20 :
    pcp102_odBoxOk 1
      ⟨35, 36, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_21 :
    pcp102_odBoxOk 1
      ⟨36, 37, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_22 :
    pcp102_odBoxOk 1
      ⟨37, 38, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_23 :
    pcp102_odBoxOk 1
      ⟨38, 39, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_24 :
    pcp102_odBoxOk 1
      ⟨39, 40, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_25 :
    pcp102_odBoxOk 1
      ⟨40, 41, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_26 :
    pcp102_odBoxOk 1
      ⟨41, 42, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_27 :
    pcp102_odBoxOk 1
      ⟨42, 43, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_28 :
    pcp102_odBoxOk 1
      ⟨43, 44, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_29 :
    pcp102_odBoxOk 1
      ⟨44, 45, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_30 :
    pcp102_odBoxOk 1
      ⟨45, 46, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_31 :
    pcp102_odBoxOk 1
      ⟨23, 24, 4, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_32 :
    pcp102_odBoxOk 1
      ⟨24, 25, 4, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_33 :
    pcp102_odBoxOk 1
      ⟨25, 26, 4, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_34 :
    pcp102_odBoxOk 1
      ⟨26, 27, 4, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_35 :
    pcp102_odBoxOk 1
      ⟨27, 28, 4, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_36 :
    pcp102_odBoxOk 1
      ⟨28, 29, 4, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_37 :
    pcp102_odBoxOk 1
      ⟨29, 30, 4, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_38 :
    pcp102_odBoxOk 1
      ⟨30, 31, 4, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_39 :
    pcp102_odBoxOk 1
      ⟨31, 32, 4, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_40 :
    pcp102_odBoxOk 1
      ⟨32, 33, 4, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_41 :
    pcp102_odBoxOk 1
      ⟨33, 34, 4, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_42 :
    pcp102_odBoxOk 1
      ⟨17, 18, 2, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_43 :
    pcp102_odBoxOk 1
      ⟨18, 19, 2, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_44 :
    pcp102_odBoxOk 1
      ⟨19, 20, 2, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_45 :
    pcp102_odBoxOk 1
      ⟨20, 21, 2, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_46 :
    pcp102_odBoxOk 1
      ⟨21, 22, 2, 38, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_47 :
    pcp102_odBoxOk 1
      ⟨22, 23, 2, 37, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_48 :
    pcp102_odBoxOk 1
      ⟨23, 24, 2, 37, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_49 :
    pcp102_odBoxOk 1
      ⟨24, 25, 2, 36, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_50 :
    pcp102_odBoxOk 1
      ⟨25, 26, 2, 36, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_51 :
    pcp102_odBoxOk 1
      ⟨26, 27, 2, 35, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_52 :
    pcp102_odBoxOk 1
      ⟨27, 29, 2, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_53 :
    pcp102_odBoxOk 1
      ⟨29, 31, 2, 34, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_54 :
    pcp102_odBoxOk 1
      ⟨31, 33, 2, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_55 :
    pcp102_odBoxOk 1
      ⟨33, 35, 2, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_56 :
    pcp102_odBoxOk 1
      ⟨35, 37, 2, 31, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_57 :
    pcp102_odBoxOk 1
      ⟨37, 39, 2, 30, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_58 :
    pcp102_odBoxOk 1
      ⟨39, 41, 2, 29, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_59 :
    pcp102_odBoxOk 1
      ⟨41, 43, 2, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_60 :
    pcp102_odBoxOk 1
      ⟨43, 45, 2, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_61 :
    pcp102_odBoxOk 1
      ⟨45, 49, 2, 26, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_62 :
    pcp102_odBoxOk 1
      ⟨49, 53, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_63 :
    pcp102_odBoxOk 1
      ⟨53, 57, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_64 :
    pcp102_odBoxOk 1
      ⟨57, 61, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_65 :
    pcp102_odBoxOk 1
      ⟨61, 65, 2, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_66 :
    pcp102_odBoxOk 1
      ⟨65, 69, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_67 :
    pcp102_odBoxOk 1
      ⟨69, 73, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_68 :
    pcp102_odBoxOk 1
      ⟨73, 77, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_69 :
    pcp102_odBoxOk 1
      ⟨77, 81, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_70 :
    pcp102_odBoxOk 1
      ⟨81, 89, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od1_s0_71 :
    pcp102_odBoxOk 1
      ⟨89, 96, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp102_od1_s0_boxes : List OddFastBox :=
  [⟨16, 17, 8, 46, 13, 4, true⟩, ⟨17, 18, 8, 46, 12, 1, true⟩, ⟨18, 19, 8, 46, 10, 1, true⟩,
   ⟨19, 20, 8, 46, 9, 1, true⟩, ⟨40, 41, 16, 46, 8, 1, false⟩, ⟨41, 42, 16, 46, 8, 1, false⟩,
   ⟨21, 22, 8, 46, 11, 1, false⟩, ⟨22, 23, 8, 46, 9, 1, false⟩, ⟨23, 24, 8, 46, 9, 1, false⟩,
   ⟨24, 25, 8, 45, 8, 1, false⟩, ⟨25, 26, 8, 45, 8, 1, false⟩, ⟨26, 27, 8, 45, 8, 1, false⟩,
   ⟨27, 28, 8, 45, 8, 1, false⟩, ⟨28, 29, 8, 45, 8, 1, false⟩, ⟨29, 30, 8, 45, 8, 1, false⟩,
   ⟨30, 31, 8, 45, 9, 1, false⟩, ⟨31, 32, 8, 45, 9, 1, false⟩, ⟨32, 33, 8, 44, 9, 1, false⟩,
   ⟨33, 34, 8, 44, 9, 1, false⟩, ⟨34, 35, 8, 44, 9, 1, false⟩, ⟨35, 36, 8, 44, 9, 1, false⟩,
   ⟨36, 37, 8, 44, 9, 1, false⟩, ⟨37, 38, 8, 44, 9, 1, false⟩, ⟨38, 39, 8, 44, 8, 1, false⟩,
   ⟨39, 40, 8, 44, 8, 1, false⟩, ⟨40, 41, 8, 43, 8, 1, false⟩, ⟨41, 42, 8, 43, 8, 1, false⟩,
   ⟨42, 43, 8, 43, 8, 1, false⟩, ⟨43, 44, 8, 43, 7, 1, false⟩, ⟨44, 45, 8, 43, 7, 1, false⟩,
   ⟨45, 46, 8, 43, 7, 1, false⟩, ⟨23, 24, 4, 43, 9, 1, false⟩, ⟨24, 25, 4, 42, 8, 1, false⟩,
   ⟨25, 26, 4, 42, 7, 1, false⟩, ⟨26, 27, 4, 42, 7, 1, false⟩, ⟨27, 28, 4, 42, 7, 1, false⟩,
   ⟨28, 29, 4, 41, 6, 1, false⟩, ⟨29, 30, 4, 41, 6, 1, false⟩, ⟨30, 31, 4, 41, 6, 1, false⟩,
   ⟨31, 32, 4, 41, 6, 1, false⟩, ⟨32, 33, 4, 40, 5, 1, false⟩, ⟨33, 34, 4, 40, 5, 1, false⟩,
   ⟨17, 18, 2, 40, 8, 1, false⟩, ⟨18, 19, 2, 39, 7, 1, false⟩, ⟨19, 20, 2, 39, 6, 1, false⟩,
   ⟨20, 21, 2, 38, 6, 1, false⟩, ⟨21, 22, 2, 38, 7, 0, false⟩, ⟨22, 23, 2, 37, 6, 0, false⟩,
   ⟨23, 24, 2, 37, 5, 0, false⟩, ⟨24, 25, 2, 36, 5, 0, false⟩, ⟨25, 26, 2, 36, 5, 0, false⟩,
   ⟨26, 27, 2, 35, 4, 0, false⟩, ⟨27, 29, 2, 35, 7, 1, false⟩, ⟨29, 31, 2, 34, 6, 0, false⟩,
   ⟨31, 33, 2, 33, 6, 0, false⟩, ⟨33, 35, 2, 32, 5, 0, false⟩, ⟨35, 37, 2, 31, 4, 0, false⟩,
   ⟨37, 39, 2, 30, 4, 0, false⟩, ⟨39, 41, 2, 29, 4, 0, false⟩, ⟨41, 43, 2, 28, 4, 0, false⟩,
   ⟨43, 45, 2, 27, 4, 0, false⟩, ⟨45, 49, 2, 26, 8, 0, false⟩, ⟨49, 53, 2, 24, 6, 0, false⟩,
   ⟨53, 57, 2, 22, 5, 0, false⟩, ⟨57, 61, 2, 20, 5, 0, false⟩, ⟨61, 65, 2, 18, 4, 0, false⟩,
   ⟨65, 69, 2, 16, 4, 0, false⟩, ⟨69, 73, 2, 14, 4, 0, false⟩, ⟨73, 77, 2, 12, 4, 0, false⟩,
   ⟨77, 81, 2, 10, 4, 0, false⟩, ⟨81, 89, 2, 8, 6, 0, false⟩, ⟨89, 96, 2, 4, 4, 0, false⟩]
theorem pcp102_od1_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 1 48 1 96 2 16 8 pcp102_od1_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od1_s0_71 <|
  checkOddSegFast_nil (by decide)

theorem pcp102_od1_s0 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 1
        16 8 96 2) :=
  pcp102_oddSeg 1 16 8 (by decide) 96 2 (by decide)
    pcp102_od1_s0_boxes rfl pcp102_od1_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
