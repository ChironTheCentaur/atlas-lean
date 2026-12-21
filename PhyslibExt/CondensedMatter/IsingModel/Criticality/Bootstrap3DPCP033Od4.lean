/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP033Core

/-!
# Parent Odd Continuum Chunk 4 for `[103/200,517/1000]x[121/100,61/50]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp033_od4_s0_0 :
    pcp033_odBoxOk 4
      ⟨80, 81, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp033_od4_s0_1 :
    pcp033_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp033_od4_s0_2 :
    pcp033_odBoxOk 4
      ⟨82, 83, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp033_od4_s0_3 :
    pcp033_odBoxOk 4
      ⟨83, 84, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp033_od4_s0_4 :
    pcp033_odBoxOk 4
      ⟨84, 85, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp033_od4_s0_5 :
    pcp033_odBoxOk 4
      ⟨85, 86, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp033_od4_s0_6 :
    pcp033_odBoxOk 4
      ⟨86, 87, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp033_od4_s0_7 :
    pcp033_odBoxOk 4
      ⟨87, 88, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp033_od4_s0_8 :
    pcp033_odBoxOk 4
      ⟨176, 177, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s0_9 :
    pcp033_odBoxOk 4
      ⟨177, 178, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s0_10 :
    pcp033_odBoxOk 4
      ⟨178, 179, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s0_11 :
    pcp033_odBoxOk 4
      ⟨179, 180, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s0_12 :
    pcp033_odBoxOk 4
      ⟨180, 181, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s0_13 :
    pcp033_odBoxOk 4
      ⟨181, 182, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s0_14 :
    pcp033_odBoxOk 4
      ⟨364, 365, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s0_15 :
    pcp033_odBoxOk 4
      ⟨365, 366, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s0_16 :
    pcp033_odBoxOk 4
      ⟨366, 367, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s0_17 :
    pcp033_odBoxOk 4
      ⟨734, 735, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s0_18 :
    pcp033_odBoxOk 4
      ⟨735, 736, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s0_19 :
    pcp033_odBoxOk 4
      ⟨736, 737, 128, 43, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s0_20 :
    pcp033_odBoxOk 4
      ⟨1474, 1475, 256, 49, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s0_21 :
    pcp033_odBoxOk 4
      ⟨2950, 2951, 512, 49, 18, 2, false⟩ = true := by
  decide +kernel
def pcp033_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 10, 1, true⟩, ⟨81, 82, 16, 43, 10, 1, true⟩, ⟨82, 83, 16, 43, 10, 1, true⟩,
   ⟨83, 84, 16, 43, 10, 1, true⟩, ⟨84, 85, 16, 43, 10, 1, true⟩, ⟨85, 86, 16, 43, 11, 1, true⟩,
   ⟨86, 87, 16, 43, 11, 1, true⟩, ⟨87, 88, 16, 43, 11, 1, true⟩, ⟨176, 177, 32, 43, 11, 1, false⟩,
   ⟨177, 178, 32, 43, 11, 1, false⟩, ⟨178, 179, 32, 43, 11, 1, false⟩,
   ⟨179, 180, 32, 43, 11, 1, false⟩, ⟨180, 181, 32, 43, 12, 1, false⟩,
   ⟨181, 182, 32, 43, 13, 1, false⟩, ⟨364, 365, 64, 43, 12, 1, false⟩,
   ⟨365, 366, 64, 43, 13, 1, false⟩, ⟨366, 367, 64, 43, 13, 1, false⟩,
   ⟨734, 735, 128, 43, 13, 1, false⟩, ⟨735, 736, 128, 43, 14, 1, false⟩,
   ⟨736, 737, 128, 43, 15, 2, false⟩, ⟨1474, 1475, 256, 49, 16, 2, false⟩,
   ⟨2950, 2951, 512, 49, 18, 2, false⟩]
theorem pcp033_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp033_pPos pcp033_pNeg pcp033_pPosCol pcp033_pNegCol
      515 517 1210 1220 1000 4 48 1 2951 512 80 16 pcp033_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp033_od4_s0 :
    OnRect 515 517 1210 1220 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp033_alpha 48 1 4
        80 16 2951 512) :=
  pcp033_oddSeg 4 80 16 (by decide) 2951 512 (by decide)
    pcp033_od4_s0_boxes rfl pcp033_od4_s0_ok

theorem pcp033_od4_s1_0 :
    pcp033_odBoxOk 4
      ⟨2991, 2993, 512, 49, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_1 :
    pcp033_odBoxOk 4
      ⟨2993, 2997, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_2 :
    pcp033_odBoxOk 4
      ⟨2997, 3005, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_3 :
    pcp033_odBoxOk 4
      ⟨3005, 3013, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_4 :
    pcp033_odBoxOk 4
      ⟨3013, 3029, 512, 43, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_5 :
    pcp033_odBoxOk 4
      ⟨3029, 3045, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_6 :
    pcp033_odBoxOk 4
      ⟨3045, 3061, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_7 :
    pcp033_odBoxOk 4
      ⟨3061, 3077, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_8 :
    pcp033_odBoxOk 4
      ⟨3077, 3109, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_9 :
    pcp033_odBoxOk 4
      ⟨3109, 3141, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_10 :
    pcp033_odBoxOk 4
      ⟨3141, 3173, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_11 :
    pcp033_odBoxOk 4
      ⟨3173, 3205, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_12 :
    pcp033_odBoxOk 4
      ⟨3205, 3237, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_13 :
    pcp033_odBoxOk 4
      ⟨3237, 3269, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_14 :
    pcp033_odBoxOk 4
      ⟨3269, 3333, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_15 :
    pcp033_odBoxOk 4
      ⟨3333, 3397, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_16 :
    pcp033_odBoxOk 4
      ⟨3397, 3461, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_17 :
    pcp033_odBoxOk 4
      ⟨3461, 3525, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_18 :
    pcp033_odBoxOk 4
      ⟨3525, 3589, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_19 :
    pcp033_odBoxOk 4
      ⟨3589, 3653, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_20 :
    pcp033_odBoxOk 4
      ⟨3653, 3717, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_21 :
    pcp033_odBoxOk 4
      ⟨3717, 3845, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_22 :
    pcp033_odBoxOk 4
      ⟨3845, 3973, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_23 :
    pcp033_odBoxOk 4
      ⟨3973, 4101, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_24 :
    pcp033_odBoxOk 4
      ⟨4101, 4229, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_25 :
    pcp033_odBoxOk 4
      ⟨4229, 4357, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_26 :
    pcp033_odBoxOk 4
      ⟨4357, 4485, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_27 :
    pcp033_odBoxOk 4
      ⟨4485, 4613, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_28 :
    pcp033_odBoxOk 4
      ⟨4613, 4741, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_29 :
    pcp033_odBoxOk 4
      ⟨4741, 4869, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_30 :
    pcp033_odBoxOk 4
      ⟨4869, 5125, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_31 :
    pcp033_odBoxOk 4
      ⟨5125, 5381, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_32 :
    pcp033_odBoxOk 4
      ⟨5381, 5637, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_33 :
    pcp033_odBoxOk 4
      ⟨5637, 5893, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_34 :
    pcp033_odBoxOk 4
      ⟨5893, 6149, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_35 :
    pcp033_odBoxOk 4
      ⟨6149, 6405, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_36 :
    pcp033_odBoxOk 4
      ⟨6405, 6661, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_37 :
    pcp033_odBoxOk 4
      ⟨6661, 6917, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_38 :
    pcp033_odBoxOk 4
      ⟨6917, 7429, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_39 :
    pcp033_odBoxOk 4
      ⟨7429, 7941, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_40 :
    pcp033_odBoxOk 4
      ⟨7941, 8453, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_41 :
    pcp033_odBoxOk 4
      ⟨8453, 8965, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_42 :
    pcp033_odBoxOk 4
      ⟨8965, 9477, 512, 31, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_43 :
    pcp033_odBoxOk 4
      ⟨9477, 9989, 512, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_44 :
    pcp033_odBoxOk 4
      ⟨9989, 10501, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_45 :
    pcp033_odBoxOk 4
      ⟨10501, 11525, 512, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_46 :
    pcp033_odBoxOk 4
      ⟨11525, 12549, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_47 :
    pcp033_odBoxOk 4
      ⟨12549, 13573, 512, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_48 :
    pcp033_odBoxOk 4
      ⟨13573, 14597, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_49 :
    pcp033_odBoxOk 4
      ⟨14597, 15621, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_50 :
    pcp033_odBoxOk 4
      ⟨15621, 16645, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_51 :
    pcp033_odBoxOk 4
      ⟨16645, 17669, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_52 :
    pcp033_odBoxOk 4
      ⟨17669, 19717, 512, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_53 :
    pcp033_odBoxOk 4
      ⟨19717, 21765, 512, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_54 :
    pcp033_odBoxOk 4
      ⟨21765, 23813, 512, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od4_s1_55 :
    pcp033_odBoxOk 4
      ⟨23813, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp033_od4_s1_boxes : List OddFastBox :=
  [⟨2991, 2993, 512, 49, 15, 1, false⟩, ⟨2993, 2997, 512, 43, 15, 1, false⟩,
   ⟨2997, 3005, 512, 43, 15, 1, false⟩, ⟨3005, 3013, 512, 43, 13, 1, false⟩,
   ⟨3013, 3029, 512, 43, 14, 2, false⟩, ⟨3029, 3045, 512, 43, 12, 1, false⟩,
   ⟨3045, 3061, 512, 43, 11, 1, false⟩, ⟨3061, 3077, 512, 43, 11, 1, false⟩,
   ⟨3077, 3109, 512, 42, 13, 1, false⟩, ⟨3109, 3141, 512, 42, 11, 1, false⟩,
   ⟨3141, 3173, 512, 42, 10, 1, false⟩, ⟨3173, 3205, 512, 42, 9, 1, false⟩,
   ⟨3205, 3237, 512, 42, 9, 1, false⟩, ⟨3237, 3269, 512, 42, 9, 1, false⟩,
   ⟨3269, 3333, 512, 42, 10, 1, false⟩, ⟨3333, 3397, 512, 42, 9, 1, false⟩,
   ⟨3397, 3461, 512, 42, 9, 1, false⟩, ⟨3461, 3525, 512, 42, 8, 1, false⟩,
   ⟨3525, 3589, 512, 42, 8, 1, false⟩, ⟨3589, 3653, 512, 41, 7, 1, false⟩,
   ⟨3653, 3717, 512, 41, 7, 1, false⟩, ⟨3717, 3845, 512, 41, 10, 1, false⟩,
   ⟨3845, 3973, 512, 41, 8, 1, false⟩, ⟨3973, 4101, 512, 41, 7, 1, false⟩,
   ⟨4101, 4229, 512, 40, 7, 1, false⟩, ⟨4229, 4357, 512, 40, 7, 1, false⟩,
   ⟨4357, 4485, 512, 40, 7, 1, false⟩, ⟨4485, 4613, 512, 40, 6, 1, false⟩,
   ⟨4613, 4741, 512, 39, 6, 1, false⟩, ⟨4741, 4869, 512, 39, 6, 1, false⟩,
   ⟨4869, 5125, 512, 39, 8, 1, false⟩, ⟨5125, 5381, 512, 38, 7, 1, false⟩,
   ⟨5381, 5637, 512, 38, 7, 1, false⟩, ⟨5637, 5893, 512, 37, 6, 1, false⟩,
   ⟨5893, 6149, 512, 37, 6, 1, false⟩, ⟨6149, 6405, 512, 36, 5, 1, false⟩,
   ⟨6405, 6661, 512, 36, 5, 1, false⟩, ⟨6661, 6917, 512, 35, 5, 1, false⟩,
   ⟨6917, 7429, 512, 35, 7, 1, false⟩, ⟨7429, 7941, 512, 34, 6, 1, false⟩,
   ⟨7941, 8453, 512, 33, 6, 1, false⟩, ⟨8453, 8965, 512, 32, 5, 1, false⟩,
   ⟨8965, 9477, 512, 31, 7, 0, false⟩, ⟨9477, 9989, 512, 30, 6, 0, false⟩,
   ⟨9989, 10501, 512, 29, 5, 0, false⟩, ⟨10501, 11525, 512, 28, 7, 1, false⟩,
   ⟨11525, 12549, 512, 26, 6, 0, false⟩, ⟨12549, 13573, 512, 24, 6, 0, false⟩,
   ⟨13573, 14597, 512, 22, 5, 0, false⟩, ⟨14597, 15621, 512, 20, 5, 0, false⟩,
   ⟨15621, 16645, 512, 18, 5, 0, false⟩, ⟨16645, 17669, 512, 16, 4, 0, false⟩,
   ⟨17669, 19717, 512, 14, 7, 0, false⟩, ⟨19717, 21765, 512, 10, 6, 0, false⟩,
   ⟨21765, 23813, 512, 6, 5, 0, false⟩, ⟨23813, 24576, 512, 2, 2, 0, false⟩]
theorem pcp033_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp033_pPos pcp033_pNeg pcp033_pPosCol pcp033_pNegCol
      515 517 1210 1220 1000 4 48 1 24576 512 2991 512 pcp033_od4_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od4_s1_55 <|
  checkOddSegFast_nil (by decide)

theorem pcp033_od4_s1 :
    OnRect 515 517 1210 1220 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp033_alpha 48 1 4
        2991 512 24576 512) :=
  pcp033_oddSeg 4 2991 512 (by decide) 24576 512 (by decide)
    pcp033_od4_s1_boxes rfl pcp033_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
