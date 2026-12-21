/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP094Core

/-!
# Parent Odd Continuum Chunk 5 for `[1021/2000,64/125]x[501/400,101/80]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp094_od5_s0_0 :
    pcp094_odBoxOk 5
      ⟨96, 97, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp094_od5_s0_1 :
    pcp094_odBoxOk 5
      ⟨97, 98, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp094_od5_s0_2 :
    pcp094_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp094_od5_s0_3 :
    pcp094_odBoxOk 5
      ⟨99, 100, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp094_od5_s0_4 :
    pcp094_odBoxOk 5
      ⟨100, 101, 16, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp094_od5_s0_5 :
    pcp094_odBoxOk 5
      ⟨202, 203, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp094_od5_s0_6 :
    pcp094_odBoxOk 5
      ⟨203, 204, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp094_od5_s0_7 :
    pcp094_odBoxOk 5
      ⟨204, 205, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp094_od5_s0_8 :
    pcp094_odBoxOk 5
      ⟨205, 206, 32, 42, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp094_od5_s0_9 :
    pcp094_odBoxOk 5
      ⟨412, 413, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp094_od5_s0_10 :
    pcp094_odBoxOk 5
      ⟨413, 414, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp094_od5_s0_11 :
    pcp094_odBoxOk 5
      ⟨828, 829, 128, 42, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp094_od5_s0_12 :
    pcp094_odBoxOk 5
      ⟨829, 830, 128, 42, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp094_od5_s0_13 :
    pcp094_odBoxOk 5
      ⟨3320, 3321, 512, 48, 15, 5, true⟩ = true := by
  decide +kernel
def pcp094_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 9, 1, true⟩, ⟨97, 98, 16, 42, 9, 1, true⟩, ⟨98, 99, 16, 42, 10, 1, true⟩,
   ⟨99, 100, 16, 42, 11, 1, true⟩, ⟨100, 101, 16, 42, 13, 1, true⟩,
   ⟨202, 203, 32, 42, 11, 1, true⟩, ⟨203, 204, 32, 42, 11, 1, true⟩,
   ⟨204, 205, 32, 42, 12, 1, true⟩, ⟨205, 206, 32, 42, 15, 1, true⟩,
   ⟨412, 413, 64, 42, 12, 1, true⟩, ⟨413, 414, 64, 42, 14, 1, true⟩,
   ⟨828, 829, 128, 42, 12, 4, true⟩, ⟨829, 830, 128, 42, 15, 4, true⟩,
   ⟨3320, 3321, 512, 48, 15, 5, true⟩]
theorem pcp094_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp094_pPos pcp094_pNeg pcp094_pPosCol pcp094_pNegCol
      1021 1024 2505 2525 2000 5 48 1 3321 512 96 16 pcp094_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp094_od5_s0 :
    OnRect 1021 1024 2505 2525 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp094_alpha 48 1 5
        96 16 3321 512) :=
  pcp094_oddSeg 5 96 16 (by decide) 3321 512 (by decide)
    pcp094_od5_s0_boxes rfl pcp094_od5_s0_ok

theorem pcp094_od5_s1_0 :
    pcp094_odBoxOk 5
      ⟨3537, 3539, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_1 :
    pcp094_odBoxOk 5
      ⟨3539, 3543, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_2 :
    pcp094_odBoxOk 5
      ⟨3543, 3551, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_3 :
    pcp094_odBoxOk 5
      ⟨3551, 3559, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_4 :
    pcp094_odBoxOk 5
      ⟨3559, 3567, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_5 :
    pcp094_odBoxOk 5
      ⟨3567, 3575, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_6 :
    pcp094_odBoxOk 5
      ⟨3575, 3591, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_7 :
    pcp094_odBoxOk 5
      ⟨3591, 3607, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_8 :
    pcp094_odBoxOk 5
      ⟨3607, 3623, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_9 :
    pcp094_odBoxOk 5
      ⟨3623, 3639, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_10 :
    pcp094_odBoxOk 5
      ⟨3639, 3655, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_11 :
    pcp094_odBoxOk 5
      ⟨3655, 3671, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_12 :
    pcp094_odBoxOk 5
      ⟨3671, 3687, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_13 :
    pcp094_odBoxOk 5
      ⟨3687, 3703, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_14 :
    pcp094_odBoxOk 5
      ⟨3703, 3735, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_15 :
    pcp094_odBoxOk 5
      ⟨3735, 3767, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_16 :
    pcp094_odBoxOk 5
      ⟨3767, 3799, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_17 :
    pcp094_odBoxOk 5
      ⟨3799, 3831, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_18 :
    pcp094_odBoxOk 5
      ⟨3831, 3863, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_19 :
    pcp094_odBoxOk 5
      ⟨3863, 3895, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_20 :
    pcp094_odBoxOk 5
      ⟨3895, 3927, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_21 :
    pcp094_odBoxOk 5
      ⟨3927, 3959, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_22 :
    pcp094_odBoxOk 5
      ⟨3959, 3991, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_23 :
    pcp094_odBoxOk 5
      ⟨3991, 4055, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_24 :
    pcp094_odBoxOk 5
      ⟨4055, 4119, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_25 :
    pcp094_odBoxOk 5
      ⟨4119, 4183, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_26 :
    pcp094_odBoxOk 5
      ⟨4183, 4247, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_27 :
    pcp094_odBoxOk 5
      ⟨4247, 4311, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_28 :
    pcp094_odBoxOk 5
      ⟨4311, 4375, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_29 :
    pcp094_odBoxOk 5
      ⟨4375, 4439, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_30 :
    pcp094_odBoxOk 5
      ⟨4439, 4503, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_31 :
    pcp094_odBoxOk 5
      ⟨4503, 4567, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_32 :
    pcp094_odBoxOk 5
      ⟨4567, 4631, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_33 :
    pcp094_odBoxOk 5
      ⟨4631, 4759, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_34 :
    pcp094_odBoxOk 5
      ⟨4759, 4887, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_35 :
    pcp094_odBoxOk 5
      ⟨4887, 5015, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_36 :
    pcp094_odBoxOk 5
      ⟨5015, 5143, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_37 :
    pcp094_odBoxOk 5
      ⟨5143, 5271, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_38 :
    pcp094_odBoxOk 5
      ⟨5271, 5399, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_39 :
    pcp094_odBoxOk 5
      ⟨5399, 5527, 512, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_40 :
    pcp094_odBoxOk 5
      ⟨5527, 5655, 512, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_41 :
    pcp094_odBoxOk 5
      ⟨5655, 5783, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_42 :
    pcp094_odBoxOk 5
      ⟨5783, 5911, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_43 :
    pcp094_odBoxOk 5
      ⟨5911, 6167, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_44 :
    pcp094_odBoxOk 5
      ⟨6167, 6423, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_45 :
    pcp094_odBoxOk 5
      ⟨6423, 6679, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_46 :
    pcp094_odBoxOk 5
      ⟨6679, 6935, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_47 :
    pcp094_odBoxOk 5
      ⟨6935, 7191, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_48 :
    pcp094_odBoxOk 5
      ⟨7191, 7447, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_49 :
    pcp094_odBoxOk 5
      ⟨7447, 7703, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_50 :
    pcp094_odBoxOk 5
      ⟨7703, 7959, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_51 :
    pcp094_odBoxOk 5
      ⟨7959, 8215, 512, 33, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_52 :
    pcp094_odBoxOk 5
      ⟨8215, 8471, 512, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_53 :
    pcp094_odBoxOk 5
      ⟨8471, 8727, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_54 :
    pcp094_odBoxOk 5
      ⟨8727, 9239, 512, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_55 :
    pcp094_odBoxOk 5
      ⟨9239, 9751, 512, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_56 :
    pcp094_odBoxOk 5
      ⟨9751, 10263, 512, 29, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_57 :
    pcp094_odBoxOk 5
      ⟨10263, 10775, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_58 :
    pcp094_odBoxOk 5
      ⟨10775, 11287, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_59 :
    pcp094_odBoxOk 5
      ⟨11287, 11799, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_60 :
    pcp094_odBoxOk 5
      ⟨11799, 12311, 512, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_61 :
    pcp094_odBoxOk 5
      ⟨12311, 12823, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_62 :
    pcp094_odBoxOk 5
      ⟨12823, 13335, 512, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_63 :
    pcp094_odBoxOk 5
      ⟨13335, 13847, 512, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_64 :
    pcp094_odBoxOk 5
      ⟨13847, 14359, 512, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_65 :
    pcp094_odBoxOk 5
      ⟨14359, 15383, 512, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_66 :
    pcp094_odBoxOk 5
      ⟨15383, 16407, 512, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_67 :
    pcp094_odBoxOk 5
      ⟨16407, 17431, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_68 :
    pcp094_odBoxOk 5
      ⟨17431, 18455, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_69 :
    pcp094_odBoxOk 5
      ⟨18455, 19479, 512, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_70 :
    pcp094_odBoxOk 5
      ⟨19479, 20503, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_71 :
    pcp094_odBoxOk 5
      ⟨20503, 21527, 512, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_72 :
    pcp094_odBoxOk 5
      ⟨21527, 22551, 512, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_73 :
    pcp094_odBoxOk 5
      ⟨45102, 47127, 1024, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od5_s1_74 :
    pcp094_odBoxOk 5
      ⟨47127, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp094_od5_s1_boxes : List OddFastBox :=
  [⟨3537, 3539, 512, 48, 14, 1, false⟩, ⟨3539, 3543, 512, 42, 13, 1, false⟩,
   ⟨3543, 3551, 512, 42, 14, 1, false⟩, ⟨3551, 3559, 512, 42, 12, 1, false⟩,
   ⟨3559, 3567, 512, 42, 12, 1, false⟩, ⟨3567, 3575, 512, 42, 11, 1, false⟩,
   ⟨3575, 3591, 512, 42, 13, 1, false⟩, ⟨3591, 3607, 512, 41, 11, 1, false⟩,
   ⟨3607, 3623, 512, 41, 11, 1, false⟩, ⟨3623, 3639, 512, 41, 11, 1, false⟩,
   ⟨3639, 3655, 512, 41, 10, 1, false⟩, ⟨3655, 3671, 512, 41, 10, 1, false⟩,
   ⟨3671, 3687, 512, 41, 9, 1, false⟩, ⟨3687, 3703, 512, 41, 9, 1, false⟩,
   ⟨3703, 3735, 512, 41, 11, 1, false⟩, ⟨3735, 3767, 512, 41, 10, 1, false⟩,
   ⟨3767, 3799, 512, 41, 9, 1, false⟩, ⟨3799, 3831, 512, 41, 9, 1, false⟩,
   ⟨3831, 3863, 512, 41, 9, 1, false⟩, ⟨3863, 3895, 512, 41, 8, 1, false⟩,
   ⟨3895, 3927, 512, 41, 8, 1, false⟩, ⟨3927, 3959, 512, 41, 8, 1, false⟩,
   ⟨3959, 3991, 512, 41, 8, 1, false⟩, ⟨3991, 4055, 512, 41, 10, 1, false⟩,
   ⟨4055, 4119, 512, 41, 9, 1, false⟩, ⟨4119, 4183, 512, 40, 8, 1, false⟩,
   ⟨4183, 4247, 512, 40, 7, 1, false⟩, ⟨4247, 4311, 512, 40, 7, 1, false⟩,
   ⟨4311, 4375, 512, 40, 7, 1, false⟩, ⟨4375, 4439, 512, 40, 7, 1, false⟩,
   ⟨4439, 4503, 512, 40, 7, 1, false⟩, ⟨4503, 4567, 512, 40, 6, 1, false⟩,
   ⟨4567, 4631, 512, 40, 6, 1, false⟩, ⟨4631, 4759, 512, 39, 8, 1, false⟩,
   ⟨4759, 4887, 512, 39, 7, 1, false⟩, ⟨4887, 5015, 512, 39, 7, 1, false⟩,
   ⟨5015, 5143, 512, 39, 6, 1, false⟩, ⟨5143, 5271, 512, 38, 6, 1, false⟩,
   ⟨5271, 5399, 512, 38, 6, 1, false⟩, ⟨5399, 5527, 512, 38, 5, 1, false⟩,
   ⟨5527, 5655, 512, 38, 5, 1, false⟩, ⟨5655, 5783, 512, 37, 5, 1, false⟩,
   ⟨5783, 5911, 512, 37, 5, 1, false⟩, ⟨5911, 6167, 512, 37, 8, 1, false⟩,
   ⟨6167, 6423, 512, 36, 6, 1, false⟩, ⟨6423, 6679, 512, 36, 6, 1, false⟩,
   ⟨6679, 6935, 512, 35, 5, 1, false⟩, ⟨6935, 7191, 512, 35, 5, 1, false⟩,
   ⟨7191, 7447, 512, 34, 5, 1, false⟩, ⟨7447, 7703, 512, 34, 5, 1, false⟩,
   ⟨7703, 7959, 512, 33, 5, 1, false⟩, ⟨7959, 8215, 512, 33, 4, 1, false⟩,
   ⟨8215, 8471, 512, 32, 6, 0, false⟩, ⟨8471, 8727, 512, 32, 5, 0, false⟩,
   ⟨8727, 9239, 512, 31, 7, 1, false⟩, ⟨9239, 9751, 512, 30, 6, 1, false⟩,
   ⟨9751, 10263, 512, 29, 7, 0, false⟩, ⟨10263, 10775, 512, 28, 5, 0, false⟩,
   ⟨10775, 11287, 512, 27, 5, 0, false⟩, ⟨11287, 11799, 512, 26, 5, 0, false⟩,
   ⟨11799, 12311, 512, 25, 4, 0, false⟩, ⟨12311, 12823, 512, 24, 4, 0, false⟩,
   ⟨12823, 13335, 512, 23, 4, 0, false⟩, ⟨13335, 13847, 512, 22, 4, 0, false⟩,
   ⟨13847, 14359, 512, 21, 4, 0, false⟩, ⟨14359, 15383, 512, 20, 6, 1, false⟩,
   ⟨15383, 16407, 512, 18, 6, 0, false⟩, ⟨16407, 17431, 512, 16, 5, 0, false⟩,
   ⟨17431, 18455, 512, 14, 5, 0, false⟩, ⟨18455, 19479, 512, 12, 5, 0, false⟩,
   ⟨19479, 20503, 512, 10, 4, 0, false⟩, ⟨20503, 21527, 512, 8, 4, 0, false⟩,
   ⟨21527, 22551, 512, 6, 4, 0, false⟩, ⟨45102, 47127, 1024, 4, 3, 0, false⟩,
   ⟨47127, 49152, 1024, 2, 2, 0, false⟩]
theorem pcp094_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp094_pPos pcp094_pNeg pcp094_pPosCol pcp094_pNegCol
      1021 1024 2505 2525 2000 5 48 1 49152 1024 3537 512 pcp094_od5_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od5_s1_74 <|
  checkOddSegFast_nil (by decide)

theorem pcp094_od5_s1 :
    OnRect 1021 1024 2505 2525 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp094_alpha 48 1 5
        3537 512 49152 1024) :=
  pcp094_oddSeg 5 3537 512 (by decide) 49152 1024 (by decide)
    pcp094_od5_s1_boxes rfl pcp094_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
