/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP085Core

/-!
# Parent Odd Continuum Chunk 2 for `[64/125,1027/2000]x[253/200,51/40]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp085_od2_s0_0 :
    pcp085_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp085_od2_s0_1 :
    pcp085_odBoxOk 2
      ⟨49, 50, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp085_od2_s0_2 :
    pcp085_odBoxOk 2
      ⟨50, 51, 16, 45, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp085_od2_s0_3 :
    pcp085_odBoxOk 2
      ⟨102, 103, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp085_od2_s0_4 :
    pcp085_odBoxOk 2
      ⟨103, 104, 32, 45, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp085_od2_s0_5 :
    pcp085_odBoxOk 2
      ⟨832, 833, 256, 51, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp085_od2_s0_6 :
    pcp085_odBoxOk 2
      ⟨1666, 1667, 512, 51, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp085_od2_s0_7 :
    pcp085_odBoxOk 2
      ⟨3334, 3335, 1024, 51, 15, 4, true⟩ = true := by
  decide +kernel
def pcp085_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 11, 1, true⟩, ⟨49, 50, 16, 45, 12, 1, true⟩, ⟨50, 51, 16, 45, 12, 4, true⟩,
   ⟨102, 103, 32, 45, 13, 1, true⟩, ⟨103, 104, 32, 45, 15, 4, true⟩,
   ⟨832, 833, 256, 51, 14, 4, true⟩, ⟨1666, 1667, 512, 51, 14, 4, true⟩,
   ⟨3334, 3335, 1024, 51, 15, 4, true⟩]
theorem pcp085_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp085_pPos pcp085_pNeg pcp085_pPosCol pcp085_pNegCol
      1024 1027 2530 2550 2000 2 48 1 3335 1024 48 16 pcp085_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp085_od2_s0 :
    OnRect 1024 1027 2530 2550 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp085_alpha 48 1 2
        48 16 3335 1024) :=
  pcp085_oddSeg 2 48 16 (by decide) 3335 1024 (by decide)
    pcp085_od2_s0_boxes rfl pcp085_od2_s0_ok

theorem pcp085_od2_s1_0 :
    pcp085_odBoxOk 2
      ⟨4967, 4969, 1024, 50, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_1 :
    pcp085_odBoxOk 2
      ⟨4969, 4973, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_2 :
    pcp085_odBoxOk 2
      ⟨4973, 4981, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_3 :
    pcp085_odBoxOk 2
      ⟨4981, 4997, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_4 :
    pcp085_odBoxOk 2
      ⟨4997, 5029, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_5 :
    pcp085_odBoxOk 2
      ⟨5029, 5061, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_6 :
    pcp085_odBoxOk 2
      ⟨5061, 5093, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_7 :
    pcp085_odBoxOk 2
      ⟨5093, 5157, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_8 :
    pcp085_odBoxOk 2
      ⟨5157, 5221, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_9 :
    pcp085_odBoxOk 2
      ⟨5221, 5285, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_10 :
    pcp085_odBoxOk 2
      ⟨5285, 5349, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_11 :
    pcp085_odBoxOk 2
      ⟨5349, 5413, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_12 :
    pcp085_odBoxOk 2
      ⟨5413, 5477, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_13 :
    pcp085_odBoxOk 2
      ⟨5477, 5541, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_14 :
    pcp085_odBoxOk 2
      ⟨5541, 5669, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_15 :
    pcp085_odBoxOk 2
      ⟨5669, 5797, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_16 :
    pcp085_odBoxOk 2
      ⟨5797, 5925, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_17 :
    pcp085_odBoxOk 2
      ⟨5925, 6053, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_18 :
    pcp085_odBoxOk 2
      ⟨6053, 6181, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_19 :
    pcp085_odBoxOk 2
      ⟨6181, 6309, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_20 :
    pcp085_odBoxOk 2
      ⟨6309, 6437, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_21 :
    pcp085_odBoxOk 2
      ⟨6437, 6565, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_22 :
    pcp085_odBoxOk 2
      ⟨6565, 6693, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_23 :
    pcp085_odBoxOk 2
      ⟨6693, 6949, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_24 :
    pcp085_odBoxOk 2
      ⟨6949, 7205, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_25 :
    pcp085_odBoxOk 2
      ⟨7205, 7461, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_26 :
    pcp085_odBoxOk 2
      ⟨7461, 7717, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_27 :
    pcp085_odBoxOk 2
      ⟨7717, 7973, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_28 :
    pcp085_odBoxOk 2
      ⟨7973, 8229, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_29 :
    pcp085_odBoxOk 2
      ⟨8229, 8485, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_30 :
    pcp085_odBoxOk 2
      ⟨8485, 8741, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_31 :
    pcp085_odBoxOk 2
      ⟨8741, 8997, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_32 :
    pcp085_odBoxOk 2
      ⟨8997, 9253, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_33 :
    pcp085_odBoxOk 2
      ⟨9253, 9509, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_34 :
    pcp085_odBoxOk 2
      ⟨9509, 9765, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_35 :
    pcp085_odBoxOk 2
      ⟨9765, 10021, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_36 :
    pcp085_odBoxOk 2
      ⟨10021, 10533, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_37 :
    pcp085_odBoxOk 2
      ⟨10533, 11045, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_38 :
    pcp085_odBoxOk 2
      ⟨11045, 11557, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_39 :
    pcp085_odBoxOk 2
      ⟨11557, 12069, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_40 :
    pcp085_odBoxOk 2
      ⟨12069, 12581, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_41 :
    pcp085_odBoxOk 2
      ⟨12581, 13093, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_42 :
    pcp085_odBoxOk 2
      ⟨13093, 13605, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_43 :
    pcp085_odBoxOk 2
      ⟨13605, 14117, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_44 :
    pcp085_odBoxOk 2
      ⟨14117, 14629, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_45 :
    pcp085_odBoxOk 2
      ⟨14629, 15141, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_46 :
    pcp085_odBoxOk 2
      ⟨15141, 15653, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_47 :
    pcp085_odBoxOk 2
      ⟨15653, 16165, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_48 :
    pcp085_odBoxOk 2
      ⟨16165, 16677, 1024, 33, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_49 :
    pcp085_odBoxOk 2
      ⟨16677, 17701, 1024, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_50 :
    pcp085_odBoxOk 2
      ⟨17701, 18725, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_51 :
    pcp085_odBoxOk 2
      ⟨18725, 19749, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_52 :
    pcp085_odBoxOk 2
      ⟨19749, 20773, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_53 :
    pcp085_odBoxOk 2
      ⟨20773, 21797, 1024, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_54 :
    pcp085_odBoxOk 2
      ⟨21797, 22821, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_55 :
    pcp085_odBoxOk 2
      ⟨22821, 23845, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_56 :
    pcp085_odBoxOk 2
      ⟨23845, 24869, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_57 :
    pcp085_odBoxOk 2
      ⟨24869, 25893, 1024, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_58 :
    pcp085_odBoxOk 2
      ⟨25893, 26917, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_59 :
    pcp085_odBoxOk 2
      ⟨26917, 27941, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_60 :
    pcp085_odBoxOk 2
      ⟨27941, 29989, 1024, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_61 :
    pcp085_odBoxOk 2
      ⟨29989, 32037, 1024, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_62 :
    pcp085_odBoxOk 2
      ⟨32037, 34085, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_63 :
    pcp085_odBoxOk 2
      ⟨34085, 36133, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_64 :
    pcp085_odBoxOk 2
      ⟨36133, 38181, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_65 :
    pcp085_odBoxOk 2
      ⟨38181, 40229, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_66 :
    pcp085_odBoxOk 2
      ⟨40229, 42277, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_67 :
    pcp085_odBoxOk 2
      ⟨42277, 44325, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_68 :
    pcp085_odBoxOk 2
      ⟨44325, 46373, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od2_s1_69 :
    pcp085_odBoxOk 2
      ⟨46373, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp085_od2_s1_boxes : List OddFastBox :=
  [⟨4967, 4969, 1024, 50, 16, 2, false⟩, ⟨4969, 4973, 1024, 50, 15, 1, false⟩,
   ⟨4973, 4981, 1024, 44, 14, 1, false⟩, ⟨4981, 4997, 1024, 44, 13, 1, false⟩,
   ⟨4997, 5029, 1024, 44, 13, 1, false⟩, ⟨5029, 5061, 1024, 44, 12, 1, false⟩,
   ⟨5061, 5093, 1024, 44, 11, 1, false⟩, ⟨5093, 5157, 1024, 44, 13, 1, false⟩,
   ⟨5157, 5221, 1024, 43, 11, 1, false⟩, ⟨5221, 5285, 1024, 43, 11, 1, false⟩,
   ⟨5285, 5349, 1024, 43, 10, 1, false⟩, ⟨5349, 5413, 1024, 43, 9, 1, false⟩,
   ⟨5413, 5477, 1024, 43, 9, 1, false⟩, ⟨5477, 5541, 1024, 43, 9, 1, false⟩,
   ⟨5541, 5669, 1024, 43, 11, 1, false⟩, ⟨5669, 5797, 1024, 43, 9, 1, false⟩,
   ⟨5797, 5925, 1024, 43, 9, 1, false⟩, ⟨5925, 6053, 1024, 43, 9, 1, false⟩,
   ⟨6053, 6181, 1024, 43, 8, 1, false⟩, ⟨6181, 6309, 1024, 42, 8, 1, false⟩,
   ⟨6309, 6437, 1024, 42, 7, 1, false⟩, ⟨6437, 6565, 1024, 42, 7, 1, false⟩,
   ⟨6565, 6693, 1024, 42, 7, 1, false⟩, ⟨6693, 6949, 1024, 42, 9, 1, false⟩,
   ⟨6949, 7205, 1024, 42, 8, 1, false⟩, ⟨7205, 7461, 1024, 41, 8, 1, false⟩,
   ⟨7461, 7717, 1024, 41, 7, 1, false⟩, ⟨7717, 7973, 1024, 41, 7, 1, false⟩,
   ⟨7973, 8229, 1024, 41, 7, 1, false⟩, ⟨8229, 8485, 1024, 40, 7, 1, false⟩,
   ⟨8485, 8741, 1024, 40, 6, 1, false⟩, ⟨8741, 8997, 1024, 40, 6, 1, false⟩,
   ⟨8997, 9253, 1024, 40, 6, 1, false⟩, ⟨9253, 9509, 1024, 39, 5, 1, false⟩,
   ⟨9509, 9765, 1024, 39, 5, 1, false⟩, ⟨9765, 10021, 1024, 39, 5, 1, false⟩,
   ⟨10021, 10533, 1024, 39, 9, 1, false⟩, ⟨10533, 11045, 1024, 38, 7, 1, false⟩,
   ⟨11045, 11557, 1024, 38, 7, 1, false⟩, ⟨11557, 12069, 1024, 37, 6, 1, false⟩,
   ⟨12069, 12581, 1024, 37, 6, 1, false⟩, ⟨12581, 13093, 1024, 36, 5, 1, false⟩,
   ⟨13093, 13605, 1024, 36, 5, 1, false⟩, ⟨13605, 14117, 1024, 35, 5, 1, false⟩,
   ⟨14117, 14629, 1024, 35, 5, 1, false⟩, ⟨14629, 15141, 1024, 34, 5, 1, false⟩,
   ⟨15141, 15653, 1024, 34, 5, 1, false⟩, ⟨15653, 16165, 1024, 33, 5, 1, false⟩,
   ⟨16165, 16677, 1024, 33, 4, 1, false⟩, ⟨16677, 17701, 1024, 32, 7, 1, false⟩,
   ⟨17701, 18725, 1024, 31, 6, 1, false⟩, ⟨18725, 19749, 1024, 30, 5, 1, false⟩,
   ⟨19749, 20773, 1024, 29, 5, 1, false⟩, ⟨20773, 21797, 1024, 28, 6, 0, false⟩,
   ⟨21797, 22821, 1024, 27, 5, 0, false⟩, ⟨22821, 23845, 1024, 26, 5, 0, false⟩,
   ⟨23845, 24869, 1024, 25, 5, 0, false⟩, ⟨24869, 25893, 1024, 24, 4, 0, false⟩,
   ⟨25893, 26917, 1024, 23, 4, 0, false⟩, ⟨26917, 27941, 1024, 22, 4, 0, false⟩,
   ⟨27941, 29989, 1024, 21, 7, 1, false⟩, ⟨29989, 32037, 1024, 19, 6, 0, false⟩,
   ⟨32037, 34085, 1024, 17, 5, 0, false⟩, ⟨34085, 36133, 1024, 15, 5, 0, false⟩,
   ⟨36133, 38181, 1024, 13, 5, 0, false⟩, ⟨38181, 40229, 1024, 11, 5, 0, false⟩,
   ⟨40229, 42277, 1024, 9, 4, 0, false⟩, ⟨42277, 44325, 1024, 7, 4, 0, false⟩,
   ⟨44325, 46373, 1024, 5, 4, 0, false⟩, ⟨46373, 49152, 1024, 3, 3, 0, false⟩]
theorem pcp085_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp085_pPos pcp085_pNeg pcp085_pPosCol pcp085_pNegCol
      1024 1027 2530 2550 2000 2 48 1 49152 1024 4967 1024 pcp085_od2_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od2_s1_69 <|
  checkOddSegFast_nil (by decide)

theorem pcp085_od2_s1 :
    OnRect 1024 1027 2530 2550 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp085_alpha 48 1 2
        4967 1024 49152 1024) :=
  pcp085_oddSeg 2 4967 1024 (by decide) 49152 1024 (by decide)
    pcp085_od2_s1_boxes rfl pcp085_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
