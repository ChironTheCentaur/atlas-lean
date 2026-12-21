/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP084Core

/-!
# Parent Odd Continuum Chunk 2 for `[64/125,1027/2000]x[251/200,253/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp084_od2_s0_0 :
    pcp084_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp084_od2_s0_1 :
    pcp084_odBoxOk 2
      ⟨49, 50, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp084_od2_s0_2 :
    pcp084_odBoxOk 2
      ⟨50, 51, 16, 45, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp084_od2_s0_3 :
    pcp084_odBoxOk 2
      ⟨102, 103, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp084_od2_s0_4 :
    pcp084_odBoxOk 2
      ⟨103, 104, 32, 45, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp084_od2_s0_5 :
    pcp084_odBoxOk 2
      ⟨832, 833, 256, 51, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp084_od2_s0_6 :
    pcp084_odBoxOk 2
      ⟨1666, 1667, 512, 51, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp084_od2_s0_7 :
    pcp084_odBoxOk 2
      ⟨3334, 3335, 1024, 51, 16, 4, true⟩ = true := by
  decide +kernel
def pcp084_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 11, 1, true⟩, ⟨49, 50, 16, 45, 12, 1, true⟩, ⟨50, 51, 16, 45, 12, 4, true⟩,
   ⟨102, 103, 32, 45, 13, 1, true⟩, ⟨103, 104, 32, 45, 15, 4, true⟩,
   ⟨832, 833, 256, 51, 14, 4, true⟩, ⟨1666, 1667, 512, 51, 15, 4, true⟩,
   ⟨3334, 3335, 1024, 51, 16, 4, true⟩]
theorem pcp084_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp084_pPos pcp084_pNeg pcp084_pPosCol pcp084_pNegCol
      1024 1027 2510 2530 2000 2 48 1 3335 1024 48 16 pcp084_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp084_od2_s0 :
    OnRect 1024 1027 2510 2530 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp084_alpha 48 1 2
        48 16 3335 1024) :=
  pcp084_oddSeg 2 48 16 (by decide) 3335 1024 (by decide)
    pcp084_od2_s0_boxes rfl pcp084_od2_s0_ok

theorem pcp084_od2_s1_0 :
    pcp084_odBoxOk 2
      ⟨4935, 4937, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_1 :
    pcp084_odBoxOk 2
      ⟨4937, 4941, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_2 :
    pcp084_odBoxOk 2
      ⟨4941, 4949, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_3 :
    pcp084_odBoxOk 2
      ⟨4949, 4965, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_4 :
    pcp084_odBoxOk 2
      ⟨4965, 4997, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_5 :
    pcp084_odBoxOk 2
      ⟨4997, 5029, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_6 :
    pcp084_odBoxOk 2
      ⟨5029, 5061, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_7 :
    pcp084_odBoxOk 2
      ⟨5061, 5125, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_8 :
    pcp084_odBoxOk 2
      ⟨5125, 5189, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_9 :
    pcp084_odBoxOk 2
      ⟨5189, 5253, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_10 :
    pcp084_odBoxOk 2
      ⟨5253, 5317, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_11 :
    pcp084_odBoxOk 2
      ⟨5317, 5381, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_12 :
    pcp084_odBoxOk 2
      ⟨5381, 5445, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_13 :
    pcp084_odBoxOk 2
      ⟨5445, 5509, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_14 :
    pcp084_odBoxOk 2
      ⟨5509, 5637, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_15 :
    pcp084_odBoxOk 2
      ⟨5637, 5765, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_16 :
    pcp084_odBoxOk 2
      ⟨5765, 5893, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_17 :
    pcp084_odBoxOk 2
      ⟨5893, 6021, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_18 :
    pcp084_odBoxOk 2
      ⟨6021, 6149, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_19 :
    pcp084_odBoxOk 2
      ⟨6149, 6277, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_20 :
    pcp084_odBoxOk 2
      ⟨6277, 6405, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_21 :
    pcp084_odBoxOk 2
      ⟨6405, 6533, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_22 :
    pcp084_odBoxOk 2
      ⟨6533, 6661, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_23 :
    pcp084_odBoxOk 2
      ⟨6661, 6917, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_24 :
    pcp084_odBoxOk 2
      ⟨6917, 7173, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_25 :
    pcp084_odBoxOk 2
      ⟨7173, 7429, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_26 :
    pcp084_odBoxOk 2
      ⟨7429, 7685, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_27 :
    pcp084_odBoxOk 2
      ⟨7685, 7941, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_28 :
    pcp084_odBoxOk 2
      ⟨7941, 8197, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_29 :
    pcp084_odBoxOk 2
      ⟨8197, 8453, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_30 :
    pcp084_odBoxOk 2
      ⟨8453, 8709, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_31 :
    pcp084_odBoxOk 2
      ⟨8709, 8965, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_32 :
    pcp084_odBoxOk 2
      ⟨8965, 9221, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_33 :
    pcp084_odBoxOk 2
      ⟨9221, 9477, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_34 :
    pcp084_odBoxOk 2
      ⟨9477, 9733, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_35 :
    pcp084_odBoxOk 2
      ⟨9733, 9989, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_36 :
    pcp084_odBoxOk 2
      ⟨9989, 10501, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_37 :
    pcp084_odBoxOk 2
      ⟨10501, 11013, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_38 :
    pcp084_odBoxOk 2
      ⟨11013, 11525, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_39 :
    pcp084_odBoxOk 2
      ⟨11525, 12037, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_40 :
    pcp084_odBoxOk 2
      ⟨12037, 12549, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_41 :
    pcp084_odBoxOk 2
      ⟨12549, 13061, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_42 :
    pcp084_odBoxOk 2
      ⟨13061, 13573, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_43 :
    pcp084_odBoxOk 2
      ⟨13573, 14085, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_44 :
    pcp084_odBoxOk 2
      ⟨14085, 14597, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_45 :
    pcp084_odBoxOk 2
      ⟨14597, 15109, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_46 :
    pcp084_odBoxOk 2
      ⟨15109, 15621, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_47 :
    pcp084_odBoxOk 2
      ⟨15621, 16133, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_48 :
    pcp084_odBoxOk 2
      ⟨16133, 16645, 1024, 33, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_49 :
    pcp084_odBoxOk 2
      ⟨16645, 17669, 1024, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_50 :
    pcp084_odBoxOk 2
      ⟨17669, 18693, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_51 :
    pcp084_odBoxOk 2
      ⟨18693, 19717, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_52 :
    pcp084_odBoxOk 2
      ⟨19717, 20741, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_53 :
    pcp084_odBoxOk 2
      ⟨20741, 21765, 1024, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_54 :
    pcp084_odBoxOk 2
      ⟨21765, 22789, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_55 :
    pcp084_odBoxOk 2
      ⟨22789, 23813, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_56 :
    pcp084_odBoxOk 2
      ⟨23813, 24837, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_57 :
    pcp084_odBoxOk 2
      ⟨24837, 25861, 1024, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_58 :
    pcp084_odBoxOk 2
      ⟨25861, 26885, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_59 :
    pcp084_odBoxOk 2
      ⟨26885, 27909, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_60 :
    pcp084_odBoxOk 2
      ⟨27909, 29957, 1024, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_61 :
    pcp084_odBoxOk 2
      ⟨29957, 32005, 1024, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_62 :
    pcp084_odBoxOk 2
      ⟨32005, 34053, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_63 :
    pcp084_odBoxOk 2
      ⟨34053, 36101, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_64 :
    pcp084_odBoxOk 2
      ⟨36101, 38149, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_65 :
    pcp084_odBoxOk 2
      ⟨38149, 40197, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_66 :
    pcp084_odBoxOk 2
      ⟨40197, 42245, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_67 :
    pcp084_odBoxOk 2
      ⟨42245, 44293, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_68 :
    pcp084_odBoxOk 2
      ⟨44293, 46341, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp084_od2_s1_69 :
    pcp084_odBoxOk 2
      ⟨46341, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp084_od2_s1_boxes : List OddFastBox :=
  [⟨4935, 4937, 1024, 50, 13, 1, false⟩, ⟨4937, 4941, 1024, 50, 13, 1, false⟩,
   ⟨4941, 4949, 1024, 44, 13, 1, false⟩, ⟨4949, 4965, 1024, 44, 13, 1, false⟩,
   ⟨4965, 4997, 1024, 44, 13, 1, false⟩, ⟨4997, 5029, 1024, 44, 11, 1, false⟩,
   ⟨5029, 5061, 1024, 44, 11, 1, false⟩, ⟨5061, 5125, 1024, 44, 13, 1, false⟩,
   ⟨5125, 5189, 1024, 43, 11, 1, false⟩, ⟨5189, 5253, 1024, 43, 11, 1, false⟩,
   ⟨5253, 5317, 1024, 43, 10, 1, false⟩, ⟨5317, 5381, 1024, 43, 9, 1, false⟩,
   ⟨5381, 5445, 1024, 43, 9, 1, false⟩, ⟨5445, 5509, 1024, 43, 9, 1, false⟩,
   ⟨5509, 5637, 1024, 43, 11, 1, false⟩, ⟨5637, 5765, 1024, 43, 9, 1, false⟩,
   ⟨5765, 5893, 1024, 43, 9, 1, false⟩, ⟨5893, 6021, 1024, 43, 9, 1, false⟩,
   ⟨6021, 6149, 1024, 43, 8, 1, false⟩, ⟨6149, 6277, 1024, 42, 8, 1, false⟩,
   ⟨6277, 6405, 1024, 42, 7, 1, false⟩, ⟨6405, 6533, 1024, 42, 7, 1, false⟩,
   ⟨6533, 6661, 1024, 42, 7, 1, false⟩, ⟨6661, 6917, 1024, 42, 9, 1, false⟩,
   ⟨6917, 7173, 1024, 42, 8, 1, false⟩, ⟨7173, 7429, 1024, 41, 8, 1, false⟩,
   ⟨7429, 7685, 1024, 41, 7, 1, false⟩, ⟨7685, 7941, 1024, 41, 7, 1, false⟩,
   ⟨7941, 8197, 1024, 41, 7, 1, false⟩, ⟨8197, 8453, 1024, 40, 7, 1, false⟩,
   ⟨8453, 8709, 1024, 40, 6, 1, false⟩, ⟨8709, 8965, 1024, 40, 6, 1, false⟩,
   ⟨8965, 9221, 1024, 40, 6, 1, false⟩, ⟨9221, 9477, 1024, 39, 5, 1, false⟩,
   ⟨9477, 9733, 1024, 39, 5, 1, false⟩, ⟨9733, 9989, 1024, 39, 5, 1, false⟩,
   ⟨9989, 10501, 1024, 39, 9, 1, false⟩, ⟨10501, 11013, 1024, 38, 7, 1, false⟩,
   ⟨11013, 11525, 1024, 38, 7, 1, false⟩, ⟨11525, 12037, 1024, 37, 6, 1, false⟩,
   ⟨12037, 12549, 1024, 37, 6, 1, false⟩, ⟨12549, 13061, 1024, 36, 5, 1, false⟩,
   ⟨13061, 13573, 1024, 36, 5, 1, false⟩, ⟨13573, 14085, 1024, 35, 5, 1, false⟩,
   ⟨14085, 14597, 1024, 35, 5, 1, false⟩, ⟨14597, 15109, 1024, 34, 5, 1, false⟩,
   ⟨15109, 15621, 1024, 34, 5, 1, false⟩, ⟨15621, 16133, 1024, 33, 5, 1, false⟩,
   ⟨16133, 16645, 1024, 33, 4, 1, false⟩, ⟨16645, 17669, 1024, 32, 7, 1, false⟩,
   ⟨17669, 18693, 1024, 31, 6, 1, false⟩, ⟨18693, 19717, 1024, 30, 5, 1, false⟩,
   ⟨19717, 20741, 1024, 29, 5, 1, false⟩, ⟨20741, 21765, 1024, 28, 6, 0, false⟩,
   ⟨21765, 22789, 1024, 27, 5, 0, false⟩, ⟨22789, 23813, 1024, 26, 5, 0, false⟩,
   ⟨23813, 24837, 1024, 25, 5, 0, false⟩, ⟨24837, 25861, 1024, 24, 4, 0, false⟩,
   ⟨25861, 26885, 1024, 23, 4, 0, false⟩, ⟨26885, 27909, 1024, 22, 4, 0, false⟩,
   ⟨27909, 29957, 1024, 21, 7, 1, false⟩, ⟨29957, 32005, 1024, 19, 6, 0, false⟩,
   ⟨32005, 34053, 1024, 17, 5, 0, false⟩, ⟨34053, 36101, 1024, 15, 5, 0, false⟩,
   ⟨36101, 38149, 1024, 13, 5, 0, false⟩, ⟨38149, 40197, 1024, 11, 5, 0, false⟩,
   ⟨40197, 42245, 1024, 9, 4, 0, false⟩, ⟨42245, 44293, 1024, 7, 4, 0, false⟩,
   ⟨44293, 46341, 1024, 5, 4, 0, false⟩, ⟨46341, 49152, 1024, 3, 3, 0, false⟩]
theorem pcp084_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp084_pPos pcp084_pNeg pcp084_pPosCol pcp084_pNegCol
      1024 1027 2510 2530 2000 2 48 1 49152 1024 4935 1024 pcp084_od2_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od2_s1_69 <|
  checkOddSegFast_nil (by decide)

theorem pcp084_od2_s1 :
    OnRect 1024 1027 2510 2530 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp084_alpha 48 1 2
        4935 1024 49152 1024) :=
  pcp084_oddSeg 2 4935 1024 (by decide) 49152 1024 (by decide)
    pcp084_od2_s1_boxes rfl pcp084_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
