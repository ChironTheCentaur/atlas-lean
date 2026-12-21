/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP066Core

/-!
# Parent Odd Continuum Chunk 3 for `[517/1000,324/625]x[123/100,1239/1000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp066_od3_s0_0 :
    pcp066_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp066_od3_s0_1 :
    pcp066_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp066_od3_s0_2 :
    pcp066_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp066_od3_s0_3 :
    pcp066_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp066_od3_s0_4 :
    pcp066_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp066_od3_s0_5 :
    pcp066_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp066_od3_s0_6 :
    pcp066_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp066_od3_s0_7 :
    pcp066_odBoxOk 3
      ⟨135, 136, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp066_od3_s0_8 :
    pcp066_odBoxOk 3
      ⟨136, 137, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp066_od3_s0_9 :
    pcp066_odBoxOk 3
      ⟨137, 138, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp066_od3_s0_10 :
    pcp066_odBoxOk 3
      ⟨138, 139, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp066_od3_s0_11 :
    pcp066_odBoxOk 3
      ⟨278, 279, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp066_od3_s0_12 :
    pcp066_odBoxOk 3
      ⟨279, 280, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp066_od3_s0_13 :
    pcp066_odBoxOk 3
      ⟨560, 561, 128, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp066_od3_s0_14 :
    pcp066_odBoxOk 3
      ⟨1122, 1123, 256, 50, 17, 4, true⟩ = true := by
  decide +kernel
theorem pcp066_od3_s0_15 :
    pcp066_odBoxOk 3
      ⟨4492, 4493, 1024, 50, 16, 5, true⟩ = true := by
  decide +kernel
def pcp066_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 12, 4, true⟩, ⟨129, 130, 32, 44, 13, 1, true⟩,
   ⟨130, 131, 32, 44, 13, 1, true⟩, ⟨131, 132, 32, 44, 12, 1, true⟩,
   ⟨132, 133, 32, 44, 12, 1, true⟩, ⟨133, 134, 32, 44, 12, 1, true⟩,
   ⟨134, 135, 32, 44, 12, 1, true⟩, ⟨135, 136, 32, 44, 13, 1, true⟩,
   ⟨136, 137, 32, 44, 13, 1, true⟩, ⟨137, 138, 32, 44, 14, 1, true⟩,
   ⟨138, 139, 32, 44, 14, 4, true⟩, ⟨278, 279, 64, 44, 15, 1, true⟩,
   ⟨279, 280, 64, 44, 14, 4, true⟩, ⟨560, 561, 128, 44, 14, 4, true⟩,
   ⟨1122, 1123, 256, 50, 17, 4, true⟩, ⟨4492, 4493, 1024, 50, 16, 5, true⟩]
theorem pcp066_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp066_pPos pcp066_pNeg pcp066_pPosCol pcp066_pNegCol
      2585 2592 6150 6195 5000 3 48 1 4493 1024 128 32 pcp066_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp066_od3_s0 :
    OnRect 2585 2592 6150 6195 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp066_alpha 48 1 3
        128 32 4493 1024) :=
  pcp066_oddSeg 3 128 32 (by decide) 4493 1024 (by decide)
    pcp066_od3_s0_boxes rfl pcp066_od3_s0_ok

theorem pcp066_od3_s1_0 :
    pcp066_odBoxOk 3
      ⟨4829, 4831, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_1 :
    pcp066_odBoxOk 3
      ⟨4831, 4835, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_2 :
    pcp066_odBoxOk 3
      ⟨4835, 4843, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_3 :
    pcp066_odBoxOk 3
      ⟨4843, 4859, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_4 :
    pcp066_odBoxOk 3
      ⟨4859, 4891, 1024, 44, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_5 :
    pcp066_odBoxOk 3
      ⟨4891, 4923, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_6 :
    pcp066_odBoxOk 3
      ⟨4923, 4955, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_7 :
    pcp066_odBoxOk 3
      ⟨4955, 4987, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_8 :
    pcp066_odBoxOk 3
      ⟨4987, 5019, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_9 :
    pcp066_odBoxOk 3
      ⟨5019, 5083, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_10 :
    pcp066_odBoxOk 3
      ⟨5083, 5147, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_11 :
    pcp066_odBoxOk 3
      ⟨5147, 5211, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_12 :
    pcp066_odBoxOk 3
      ⟨5211, 5275, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_13 :
    pcp066_odBoxOk 3
      ⟨5275, 5339, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_14 :
    pcp066_odBoxOk 3
      ⟨5339, 5403, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_15 :
    pcp066_odBoxOk 3
      ⟨5403, 5467, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_16 :
    pcp066_odBoxOk 3
      ⟨5467, 5531, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_17 :
    pcp066_odBoxOk 3
      ⟨5531, 5595, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_18 :
    pcp066_odBoxOk 3
      ⟨5595, 5723, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_19 :
    pcp066_odBoxOk 3
      ⟨5723, 5851, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_20 :
    pcp066_odBoxOk 3
      ⟨5851, 5979, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_21 :
    pcp066_odBoxOk 3
      ⟨5979, 6107, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_22 :
    pcp066_odBoxOk 3
      ⟨6107, 6235, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_23 :
    pcp066_odBoxOk 3
      ⟨6235, 6363, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_24 :
    pcp066_odBoxOk 3
      ⟨6363, 6491, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_25 :
    pcp066_odBoxOk 3
      ⟨6491, 6619, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_26 :
    pcp066_odBoxOk 3
      ⟨6619, 6747, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_27 :
    pcp066_odBoxOk 3
      ⟨6747, 6875, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_28 :
    pcp066_odBoxOk 3
      ⟨6875, 7003, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_29 :
    pcp066_odBoxOk 3
      ⟨7003, 7131, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_30 :
    pcp066_odBoxOk 3
      ⟨7131, 7259, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_31 :
    pcp066_odBoxOk 3
      ⟨7259, 7387, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_32 :
    pcp066_odBoxOk 3
      ⟨7387, 7515, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_33 :
    pcp066_odBoxOk 3
      ⟨7515, 7643, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_34 :
    pcp066_odBoxOk 3
      ⟨7643, 7771, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_35 :
    pcp066_odBoxOk 3
      ⟨7771, 7899, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_36 :
    pcp066_odBoxOk 3
      ⟨7899, 8027, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_37 :
    pcp066_odBoxOk 3
      ⟨8027, 8155, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_38 :
    pcp066_odBoxOk 3
      ⟨8155, 8283, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_39 :
    pcp066_odBoxOk 3
      ⟨8283, 8411, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_40 :
    pcp066_odBoxOk 3
      ⟨8411, 8539, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_41 :
    pcp066_odBoxOk 3
      ⟨8539, 8667, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_42 :
    pcp066_odBoxOk 3
      ⟨8667, 8795, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_43 :
    pcp066_odBoxOk 3
      ⟨8795, 8923, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_44 :
    pcp066_odBoxOk 3
      ⟨8923, 9051, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_45 :
    pcp066_odBoxOk 3
      ⟨9051, 9179, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_46 :
    pcp066_odBoxOk 3
      ⟨9179, 9307, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_47 :
    pcp066_odBoxOk 3
      ⟨9307, 9435, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_48 :
    pcp066_odBoxOk 3
      ⟨9435, 9563, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_49 :
    pcp066_odBoxOk 3
      ⟨9563, 9691, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_50 :
    pcp066_odBoxOk 3
      ⟨9691, 9819, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_51 :
    pcp066_odBoxOk 3
      ⟨9819, 9947, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_52 :
    pcp066_odBoxOk 3
      ⟨9947, 10075, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_53 :
    pcp066_odBoxOk 3
      ⟨10075, 10203, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_54 :
    pcp066_odBoxOk 3
      ⟨10203, 10331, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_55 :
    pcp066_odBoxOk 3
      ⟨10331, 10587, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_56 :
    pcp066_odBoxOk 3
      ⟨10587, 10843, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_57 :
    pcp066_odBoxOk 3
      ⟨10843, 11099, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_58 :
    pcp066_odBoxOk 3
      ⟨11099, 11355, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_59 :
    pcp066_odBoxOk 3
      ⟨11355, 11611, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_60 :
    pcp066_odBoxOk 3
      ⟨11611, 11867, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_61 :
    pcp066_odBoxOk 3
      ⟨11867, 12123, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_62 :
    pcp066_odBoxOk 3
      ⟨12123, 12379, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_63 :
    pcp066_odBoxOk 3
      ⟨12379, 12635, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_64 :
    pcp066_odBoxOk 3
      ⟨12635, 12891, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_65 :
    pcp066_odBoxOk 3
      ⟨12891, 13147, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_66 :
    pcp066_odBoxOk 3
      ⟨13147, 13659, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_67 :
    pcp066_odBoxOk 3
      ⟨13659, 14171, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_68 :
    pcp066_odBoxOk 3
      ⟨14171, 14683, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_69 :
    pcp066_odBoxOk 3
      ⟨14683, 15195, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_70 :
    pcp066_odBoxOk 3
      ⟨15195, 15707, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_71 :
    pcp066_odBoxOk 3
      ⟨15707, 16219, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_72 :
    pcp066_odBoxOk 3
      ⟨16219, 16731, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_73 :
    pcp066_odBoxOk 3
      ⟨16731, 17243, 1024, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_74 :
    pcp066_odBoxOk 3
      ⟨17243, 17755, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_75 :
    pcp066_odBoxOk 3
      ⟨17755, 18267, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_76 :
    pcp066_odBoxOk 3
      ⟨18267, 18779, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_77 :
    pcp066_odBoxOk 3
      ⟨18779, 19803, 1024, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_78 :
    pcp066_odBoxOk 3
      ⟨19803, 20827, 1024, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_79 :
    pcp066_odBoxOk 3
      ⟨20827, 21851, 1024, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_80 :
    pcp066_odBoxOk 3
      ⟨21851, 22875, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_81 :
    pcp066_odBoxOk 3
      ⟨22875, 23899, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_82 :
    pcp066_odBoxOk 3
      ⟨23899, 24923, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_83 :
    pcp066_odBoxOk 3
      ⟨24923, 25947, 1024, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_84 :
    pcp066_odBoxOk 3
      ⟨25947, 26971, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_85 :
    pcp066_odBoxOk 3
      ⟨26971, 27995, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_86 :
    pcp066_odBoxOk 3
      ⟨27995, 29019, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_87 :
    pcp066_odBoxOk 3
      ⟨29019, 30043, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_88 :
    pcp066_odBoxOk 3
      ⟨30043, 32091, 1024, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_89 :
    pcp066_odBoxOk 3
      ⟨32091, 34139, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_90 :
    pcp066_odBoxOk 3
      ⟨34139, 36187, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_91 :
    pcp066_odBoxOk 3
      ⟨36187, 38235, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_92 :
    pcp066_odBoxOk 3
      ⟨38235, 40283, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_93 :
    pcp066_odBoxOk 3
      ⟨40283, 42331, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_94 :
    pcp066_odBoxOk 3
      ⟨42331, 44379, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_95 :
    pcp066_odBoxOk 3
      ⟨44379, 46427, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od3_s1_96 :
    pcp066_odBoxOk 3
      ⟨46427, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp066_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨4829, 4831, 1024, 50, 13, 1, false⟩, ⟨4831, 4835, 1024, 50, 13, 1, false⟩,
   ⟨4835, 4843, 1024, 44, 13, 1, false⟩, ⟨4843, 4859, 1024, 44, 13, 1, false⟩,
   ⟨4859, 4891, 1024, 44, 14, 2, false⟩, ⟨4891, 4923, 1024, 44, 12, 1, false⟩,
   ⟨4923, 4955, 1024, 44, 12, 1, false⟩, ⟨4955, 4987, 1024, 44, 11, 1, false⟩,
   ⟨4987, 5019, 1024, 44, 11, 1, false⟩, ⟨5019, 5083, 1024, 44, 14, 1, false⟩,
   ⟨5083, 5147, 1024, 44, 11, 1, false⟩, ⟨5147, 5211, 1024, 43, 11, 1, false⟩,
   ⟨5211, 5275, 1024, 43, 10, 1, false⟩, ⟨5275, 5339, 1024, 43, 10, 1, false⟩,
   ⟨5339, 5403, 1024, 43, 9, 1, false⟩, ⟨5403, 5467, 1024, 43, 9, 1, false⟩,
   ⟨5467, 5531, 1024, 43, 9, 1, false⟩, ⟨5531, 5595, 1024, 43, 9, 1, false⟩,
   ⟨5595, 5723, 1024, 43, 11, 1, false⟩, ⟨5723, 5851, 1024, 43, 10, 1, false⟩,
   ⟨5851, 5979, 1024, 43, 9, 1, false⟩, ⟨5979, 6107, 1024, 43, 9, 1, false⟩,
   ⟨6107, 6235, 1024, 43, 9, 1, false⟩, ⟨6235, 6363, 1024, 42, 9, 1, false⟩,
   ⟨6363, 6491, 1024, 42, 8, 1, false⟩, ⟨6491, 6619, 1024, 42, 8, 1, false⟩,
   ⟨6619, 6747, 1024, 42, 8, 1, false⟩, ⟨6747, 6875, 1024, 42, 8, 1, false⟩,
   ⟨6875, 7003, 1024, 42, 8, 1, false⟩, ⟨7003, 7131, 1024, 42, 8, 1, false⟩,
   ⟨7131, 7259, 1024, 42, 8, 1, false⟩, ⟨7259, 7387, 1024, 41, 8, 1, false⟩,
   ⟨7387, 7515, 1024, 41, 7, 1, false⟩, ⟨7515, 7643, 1024, 41, 7, 1, false⟩,
   ⟨7643, 7771, 1024, 41, 7, 1, false⟩, ⟨7771, 7899, 1024, 41, 7, 1, false⟩,
   ⟨7899, 8027, 1024, 41, 7, 1, false⟩, ⟨8027, 8155, 1024, 41, 7, 1, false⟩,
   ⟨8155, 8283, 1024, 41, 7, 1, false⟩, ⟨8283, 8411, 1024, 40, 7, 1, false⟩,
   ⟨8411, 8539, 1024, 40, 7, 1, false⟩, ⟨8539, 8667, 1024, 40, 7, 1, false⟩,
   ⟨8667, 8795, 1024, 40, 7, 1, false⟩, ⟨8795, 8923, 1024, 40, 7, 1, false⟩,
   ⟨8923, 9051, 1024, 40, 7, 1, false⟩, ⟨9051, 9179, 1024, 40, 7, 1, false⟩,
   ⟨9179, 9307, 1024, 40, 7, 1, false⟩, ⟨9307, 9435, 1024, 39, 7, 1, false⟩,
   ⟨9435, 9563, 1024, 39, 7, 1, false⟩, ⟨9563, 9691, 1024, 39, 7, 1, false⟩,
   ⟨9691, 9819, 1024, 39, 7, 1, false⟩, ⟨9819, 9947, 1024, 39, 7, 1, false⟩,
   ⟨9947, 10075, 1024, 39, 7, 1, false⟩, ⟨10075, 10203, 1024, 39, 6, 1, false⟩,
   ⟨10203, 10331, 1024, 39, 6, 1, false⟩, ⟨10331, 10587, 1024, 38, 10, 1, false⟩,
   ⟨10587, 10843, 1024, 38, 7, 1, false⟩, ⟨10843, 11099, 1024, 38, 7, 1, false⟩,
   ⟨11099, 11355, 1024, 38, 7, 1, false⟩, ⟨11355, 11611, 1024, 37, 6, 1, false⟩]
def pcp066_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨11611, 11867, 1024, 37, 6, 1, false⟩, ⟨11867, 12123, 1024, 37, 6, 1, false⟩,
   ⟨12123, 12379, 1024, 37, 5, 1, false⟩, ⟨12379, 12635, 1024, 36, 5, 1, false⟩,
   ⟨12635, 12891, 1024, 36, 5, 1, false⟩, ⟨12891, 13147, 1024, 36, 5, 1, false⟩,
   ⟨13147, 13659, 1024, 36, 8, 1, false⟩, ⟨13659, 14171, 1024, 35, 6, 1, false⟩,
   ⟨14171, 14683, 1024, 35, 6, 1, false⟩, ⟨14683, 15195, 1024, 34, 5, 1, false⟩,
   ⟨15195, 15707, 1024, 34, 5, 1, false⟩, ⟨15707, 16219, 1024, 33, 5, 1, false⟩,
   ⟨16219, 16731, 1024, 33, 5, 1, false⟩, ⟨16731, 17243, 1024, 32, 6, 0, false⟩,
   ⟨17243, 17755, 1024, 32, 5, 0, false⟩, ⟨17755, 18267, 1024, 31, 5, 0, false⟩,
   ⟨18267, 18779, 1024, 31, 5, 0, false⟩, ⟨18779, 19803, 1024, 30, 6, 1, false⟩,
   ⟨19803, 20827, 1024, 29, 6, 1, false⟩, ⟨20827, 21851, 1024, 28, 6, 0, false⟩,
   ⟨21851, 22875, 1024, 27, 5, 0, false⟩, ⟨22875, 23899, 1024, 26, 5, 0, false⟩,
   ⟨23899, 24923, 1024, 25, 5, 0, false⟩, ⟨24923, 25947, 1024, 24, 4, 0, false⟩,
   ⟨25947, 26971, 1024, 23, 4, 0, false⟩, ⟨26971, 27995, 1024, 22, 4, 0, false⟩,
   ⟨27995, 29019, 1024, 21, 4, 0, false⟩, ⟨29019, 30043, 1024, 20, 4, 0, false⟩,
   ⟨30043, 32091, 1024, 19, 7, 0, false⟩, ⟨32091, 34139, 1024, 17, 5, 0, false⟩,
   ⟨34139, 36187, 1024, 15, 5, 0, false⟩, ⟨36187, 38235, 1024, 13, 5, 0, false⟩,
   ⟨38235, 40283, 1024, 11, 5, 0, false⟩, ⟨40283, 42331, 1024, 9, 4, 0, false⟩,
   ⟨42331, 44379, 1024, 7, 4, 0, false⟩, ⟨44379, 46427, 1024, 5, 4, 0, false⟩,
   ⟨46427, 49152, 1024, 3, 3, 0, false⟩]
def pcp066_od3_s1_boxes : List OddFastBox :=
  pcp066_od3_s1_boxes_c0 ++ pcp066_od3_s1_boxes_c1
private theorem pcp066_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp066_pPos pcp066_pNeg pcp066_pPosCol pcp066_pNegCol
      2585 2592 6150 6195 5000 3 48 1 49152 1024
      11611 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp066_pPos pcp066_pNeg pcp066_pPosCol pcp066_pNegCol
      2585 2592 6150 6195 5000 3 48 1 49152 1024
      4829 1024 (pcp066_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_59 <|
  hr
private theorem pcp066_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp066_pPos pcp066_pNeg pcp066_pPosCol pcp066_pNegCol
      2585 2592 6150 6195 5000 3 48 1 49152 1024
      11611 1024 pcp066_od3_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od3_s1_96 <|
  checkOddSegFast_nil (by decide)
theorem pcp066_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp066_pPos pcp066_pNeg pcp066_pPosCol pcp066_pNegCol
      2585 2592 6150 6195 5000 3 48 1 49152 1024
      4829 1024 pcp066_od3_s1_boxes = true :=
  pcp066_od3_s1_ok_s0 <|
  pcp066_od3_s1_ok_last

theorem pcp066_od3_s1 :
    OnRect 2585 2592 6150 6195 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp066_alpha 48 1 3
        4829 1024 49152 1024) :=
  pcp066_oddSeg 3 4829 1024 (by decide) 49152 1024 (by decide)
    pcp066_od3_s1_boxes rfl pcp066_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
