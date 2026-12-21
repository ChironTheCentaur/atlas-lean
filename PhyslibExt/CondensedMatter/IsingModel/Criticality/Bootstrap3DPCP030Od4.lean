/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP030Core

/-!
# Parent Odd Continuum Chunk 4 for `[103/200,517/1000]x[703/500,176/125]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp030_od4_s0_0 :
    pcp030_odBoxOk 4
      ⟨40, 41, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp030_od4_s0_1 :
    pcp030_odBoxOk 4
      ⟨41, 42, 8, 43, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp030_od4_s0_2 :
    pcp030_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp030_od4_s0_3 :
    pcp030_odBoxOk 4
      ⟨85, 86, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp030_od4_s0_4 :
    pcp030_odBoxOk 4
      ⟨86, 87, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp030_od4_s0_5 :
    pcp030_odBoxOk 4
      ⟨87, 88, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp030_od4_s0_6 :
    pcp030_odBoxOk 4
      ⟨176, 177, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s0_7 :
    pcp030_odBoxOk 4
      ⟨177, 178, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s0_8 :
    pcp030_odBoxOk 4
      ⟨178, 179, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s0_9 :
    pcp030_odBoxOk 4
      ⟨179, 180, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s0_10 :
    pcp030_odBoxOk 4
      ⟨180, 181, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s0_11 :
    pcp030_odBoxOk 4
      ⟨181, 182, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s0_12 :
    pcp030_odBoxOk 4
      ⟨182, 183, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s0_13 :
    pcp030_odBoxOk 4
      ⟨183, 184, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s0_14 :
    pcp030_odBoxOk 4
      ⟨368, 369, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s0_15 :
    pcp030_odBoxOk 4
      ⟨369, 370, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s0_16 :
    pcp030_odBoxOk 4
      ⟨370, 371, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s0_17 :
    pcp030_odBoxOk 4
      ⟨371, 372, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s0_18 :
    pcp030_odBoxOk 4
      ⟨372, 373, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s0_19 :
    pcp030_odBoxOk 4
      ⟨373, 374, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s0_20 :
    pcp030_odBoxOk 4
      ⟨374, 375, 64, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s0_21 :
    pcp030_odBoxOk 4
      ⟨750, 751, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s0_22 :
    pcp030_odBoxOk 4
      ⟨751, 752, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s0_23 :
    pcp030_odBoxOk 4
      ⟨752, 753, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s0_24 :
    pcp030_odBoxOk 4
      ⟨1506, 1507, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s0_25 :
    pcp030_odBoxOk 4
      ⟨1507, 1508, 256, 49, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s0_26 :
    pcp030_odBoxOk 4
      ⟨6032, 6033, 1024, 49, 17, 2, false⟩ = true := by
  decide +kernel
def pcp030_od4_s0_boxes : List OddFastBox :=
  [⟨40, 41, 8, 43, 10, 1, true⟩, ⟨41, 42, 8, 43, 12, 1, true⟩, ⟨84, 85, 16, 43, 9, 1, true⟩,
   ⟨85, 86, 16, 43, 10, 1, true⟩, ⟨86, 87, 16, 43, 10, 1, true⟩, ⟨87, 88, 16, 43, 11, 1, true⟩,
   ⟨176, 177, 32, 43, 10, 1, false⟩, ⟨177, 178, 32, 43, 10, 1, false⟩,
   ⟨178, 179, 32, 43, 11, 1, false⟩, ⟨179, 180, 32, 43, 11, 1, false⟩,
   ⟨180, 181, 32, 43, 11, 1, false⟩, ⟨181, 182, 32, 43, 11, 1, false⟩,
   ⟨182, 183, 32, 43, 12, 1, false⟩, ⟨183, 184, 32, 43, 13, 1, false⟩,
   ⟨368, 369, 64, 43, 11, 1, false⟩, ⟨369, 370, 64, 43, 12, 1, false⟩,
   ⟨370, 371, 64, 43, 12, 1, false⟩, ⟨371, 372, 64, 43, 12, 1, false⟩,
   ⟨372, 373, 64, 43, 13, 1, false⟩, ⟨373, 374, 64, 43, 13, 1, false⟩,
   ⟨374, 375, 64, 43, 15, 1, false⟩, ⟨750, 751, 128, 43, 13, 1, false⟩,
   ⟨751, 752, 128, 43, 14, 1, false⟩, ⟨752, 753, 128, 43, 15, 1, false⟩,
   ⟨1506, 1507, 256, 49, 15, 1, false⟩, ⟨1507, 1508, 256, 49, 17, 1, false⟩,
   ⟨6032, 6033, 1024, 49, 17, 2, false⟩]
theorem pcp030_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp030_pPos pcp030_pNeg pcp030_pPosCol pcp030_pNegCol
      515 517 1406 1408 1000 4 48 1 6033 1024 40 8 pcp030_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s0_26 <|
  checkOddSegFast_nil (by decide)

theorem pcp030_od4_s0 :
    OnRect 515 517 1406 1408 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp030_alpha 48 1 4
        40 8 6033 1024) :=
  pcp030_oddSeg 4 40 8 (by decide) 6033 1024 (by decide)
    pcp030_od4_s0_boxes rfl pcp030_od4_s0_ok

theorem pcp030_od4_s1_0 :
    pcp030_odBoxOk 4
      ⟨6401, 6403, 1024, 48, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_1 :
    pcp030_odBoxOk 4
      ⟨6403, 6407, 1024, 48, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_2 :
    pcp030_odBoxOk 4
      ⟨6407, 6411, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_3 :
    pcp030_odBoxOk 4
      ⟨6411, 6415, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_4 :
    pcp030_odBoxOk 4
      ⟨6415, 6423, 1024, 42, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_5 :
    pcp030_odBoxOk 4
      ⟨6423, 6431, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_6 :
    pcp030_odBoxOk 4
      ⟨6431, 6439, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_7 :
    pcp030_odBoxOk 4
      ⟨6439, 6447, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_8 :
    pcp030_odBoxOk 4
      ⟨6447, 6455, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_9 :
    pcp030_odBoxOk 4
      ⟨6455, 6463, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_10 :
    pcp030_odBoxOk 4
      ⟨6463, 6471, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_11 :
    pcp030_odBoxOk 4
      ⟨6471, 6479, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_12 :
    pcp030_odBoxOk 4
      ⟨6479, 6487, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_13 :
    pcp030_odBoxOk 4
      ⟨6487, 6495, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_14 :
    pcp030_odBoxOk 4
      ⟨6495, 6503, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_15 :
    pcp030_odBoxOk 4
      ⟨6503, 6511, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_16 :
    pcp030_odBoxOk 4
      ⟨6511, 6519, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_17 :
    pcp030_odBoxOk 4
      ⟨6519, 6527, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_18 :
    pcp030_odBoxOk 4
      ⟨6527, 6535, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_19 :
    pcp030_odBoxOk 4
      ⟨6535, 6543, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_20 :
    pcp030_odBoxOk 4
      ⟨6543, 6559, 1024, 42, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_21 :
    pcp030_odBoxOk 4
      ⟨6559, 6575, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_22 :
    pcp030_odBoxOk 4
      ⟨6575, 6591, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_23 :
    pcp030_odBoxOk 4
      ⟨6591, 6607, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_24 :
    pcp030_odBoxOk 4
      ⟨6607, 6623, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_25 :
    pcp030_odBoxOk 4
      ⟨6623, 6639, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_26 :
    pcp030_odBoxOk 4
      ⟨6639, 6655, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_27 :
    pcp030_odBoxOk 4
      ⟨6655, 6671, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_28 :
    pcp030_odBoxOk 4
      ⟨6671, 6687, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_29 :
    pcp030_odBoxOk 4
      ⟨6687, 6703, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_30 :
    pcp030_odBoxOk 4
      ⟨6703, 6719, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_31 :
    pcp030_odBoxOk 4
      ⟨6719, 6735, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_32 :
    pcp030_odBoxOk 4
      ⟨6735, 6751, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_33 :
    pcp030_odBoxOk 4
      ⟨6751, 6767, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_34 :
    pcp030_odBoxOk 4
      ⟨6767, 6783, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_35 :
    pcp030_odBoxOk 4
      ⟨6783, 6799, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_36 :
    pcp030_odBoxOk 4
      ⟨6799, 6815, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_37 :
    pcp030_odBoxOk 4
      ⟨6815, 6831, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_38 :
    pcp030_odBoxOk 4
      ⟨6831, 6847, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_39 :
    pcp030_odBoxOk 4
      ⟨6847, 6863, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_40 :
    pcp030_odBoxOk 4
      ⟨6863, 6879, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_41 :
    pcp030_odBoxOk 4
      ⟨6879, 6895, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_42 :
    pcp030_odBoxOk 4
      ⟨6895, 6911, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_43 :
    pcp030_odBoxOk 4
      ⟨6911, 6927, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_44 :
    pcp030_odBoxOk 4
      ⟨6927, 6943, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_45 :
    pcp030_odBoxOk 4
      ⟨6943, 6959, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_46 :
    pcp030_odBoxOk 4
      ⟨6959, 6975, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_47 :
    pcp030_odBoxOk 4
      ⟨6975, 6991, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_48 :
    pcp030_odBoxOk 4
      ⟨6991, 7007, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_49 :
    pcp030_odBoxOk 4
      ⟨7007, 7039, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_50 :
    pcp030_odBoxOk 4
      ⟨7039, 7071, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_51 :
    pcp030_odBoxOk 4
      ⟨7071, 7103, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_52 :
    pcp030_odBoxOk 4
      ⟨7103, 7135, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_53 :
    pcp030_odBoxOk 4
      ⟨7135, 7167, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_54 :
    pcp030_odBoxOk 4
      ⟨7167, 7199, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_55 :
    pcp030_odBoxOk 4
      ⟨7199, 7231, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_56 :
    pcp030_odBoxOk 4
      ⟨7231, 7263, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_57 :
    pcp030_odBoxOk 4
      ⟨7263, 7295, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_58 :
    pcp030_odBoxOk 4
      ⟨7295, 7327, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_59 :
    pcp030_odBoxOk 4
      ⟨7327, 7359, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_60 :
    pcp030_odBoxOk 4
      ⟨7359, 7391, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_61 :
    pcp030_odBoxOk 4
      ⟨7391, 7423, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_62 :
    pcp030_odBoxOk 4
      ⟨7423, 7455, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_63 :
    pcp030_odBoxOk 4
      ⟨7455, 7487, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_64 :
    pcp030_odBoxOk 4
      ⟨7487, 7551, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_65 :
    pcp030_odBoxOk 4
      ⟨7551, 7615, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_66 :
    pcp030_odBoxOk 4
      ⟨7615, 7679, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_67 :
    pcp030_odBoxOk 4
      ⟨7679, 7743, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_68 :
    pcp030_odBoxOk 4
      ⟨7743, 7807, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_69 :
    pcp030_odBoxOk 4
      ⟨7807, 7871, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_70 :
    pcp030_odBoxOk 4
      ⟨7871, 7935, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_71 :
    pcp030_odBoxOk 4
      ⟨7935, 7999, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_72 :
    pcp030_odBoxOk 4
      ⟨7999, 8063, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_73 :
    pcp030_odBoxOk 4
      ⟨8063, 8127, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_74 :
    pcp030_odBoxOk 4
      ⟨8127, 8191, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_75 :
    pcp030_odBoxOk 4
      ⟨8191, 8255, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_76 :
    pcp030_odBoxOk 4
      ⟨8255, 8319, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_77 :
    pcp030_odBoxOk 4
      ⟨8319, 8383, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_78 :
    pcp030_odBoxOk 4
      ⟨8383, 8511, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_79 :
    pcp030_odBoxOk 4
      ⟨8511, 8639, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_80 :
    pcp030_odBoxOk 4
      ⟨8639, 8767, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_81 :
    pcp030_odBoxOk 4
      ⟨8767, 8895, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_82 :
    pcp030_odBoxOk 4
      ⟨8895, 9023, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_83 :
    pcp030_odBoxOk 4
      ⟨9023, 9151, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_84 :
    pcp030_odBoxOk 4
      ⟨9151, 9279, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_85 :
    pcp030_odBoxOk 4
      ⟨9279, 9407, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_86 :
    pcp030_odBoxOk 4
      ⟨9407, 9535, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_87 :
    pcp030_odBoxOk 4
      ⟨9535, 9663, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_88 :
    pcp030_odBoxOk 4
      ⟨9663, 9791, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_89 :
    pcp030_odBoxOk 4
      ⟨9791, 9919, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_90 :
    pcp030_odBoxOk 4
      ⟨9919, 10047, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_91 :
    pcp030_odBoxOk 4
      ⟨10047, 10303, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_92 :
    pcp030_odBoxOk 4
      ⟨10303, 10559, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_93 :
    pcp030_odBoxOk 4
      ⟨10559, 10815, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_94 :
    pcp030_odBoxOk 4
      ⟨10815, 11071, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_95 :
    pcp030_odBoxOk 4
      ⟨11071, 11327, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_96 :
    pcp030_odBoxOk 4
      ⟨11327, 11583, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_97 :
    pcp030_odBoxOk 4
      ⟨11583, 11839, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_98 :
    pcp030_odBoxOk 4
      ⟨11839, 12095, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_99 :
    pcp030_odBoxOk 4
      ⟨12095, 12351, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_100 :
    pcp030_odBoxOk 4
      ⟨12351, 12607, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_101 :
    pcp030_odBoxOk 4
      ⟨12607, 12863, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_102 :
    pcp030_odBoxOk 4
      ⟨12863, 13375, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_103 :
    pcp030_odBoxOk 4
      ⟨13375, 13887, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_104 :
    pcp030_odBoxOk 4
      ⟨13887, 14399, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_105 :
    pcp030_odBoxOk 4
      ⟨14399, 14911, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_106 :
    pcp030_odBoxOk 4
      ⟨14911, 15423, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_107 :
    pcp030_odBoxOk 4
      ⟨15423, 15935, 1024, 33, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_108 :
    pcp030_odBoxOk 4
      ⟨15935, 16447, 1024, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_109 :
    pcp030_odBoxOk 4
      ⟨16447, 16959, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_110 :
    pcp030_odBoxOk 4
      ⟨16959, 17471, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_111 :
    pcp030_odBoxOk 4
      ⟨17471, 18495, 1024, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_112 :
    pcp030_odBoxOk 4
      ⟨18495, 19519, 1024, 30, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_113 :
    pcp030_odBoxOk 4
      ⟨19519, 20543, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_114 :
    pcp030_odBoxOk 4
      ⟨20543, 21567, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_115 :
    pcp030_odBoxOk 4
      ⟨21567, 22591, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_116 :
    pcp030_odBoxOk 4
      ⟨22591, 23615, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_117 :
    pcp030_odBoxOk 4
      ⟨23615, 24639, 1024, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_118 :
    pcp030_odBoxOk 4
      ⟨24639, 25663, 1024, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_119 :
    pcp030_odBoxOk 4
      ⟨25663, 27711, 1024, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_120 :
    pcp030_odBoxOk 4
      ⟨27711, 29759, 1024, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_121 :
    pcp030_odBoxOk 4
      ⟨29759, 31807, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_122 :
    pcp030_odBoxOk 4
      ⟨31807, 33855, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_123 :
    pcp030_odBoxOk 4
      ⟨33855, 35903, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_124 :
    pcp030_odBoxOk 4
      ⟨35903, 37951, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_125 :
    pcp030_odBoxOk 4
      ⟨37951, 39999, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_126 :
    pcp030_odBoxOk 4
      ⟨39999, 42047, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_127 :
    pcp030_odBoxOk 4
      ⟨42047, 46143, 1024, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od4_s1_128 :
    pcp030_odBoxOk 4
      ⟨46143, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp030_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨6401, 6403, 1024, 48, 17, 1, false⟩, ⟨6403, 6407, 1024, 48, 17, 1, false⟩,
   ⟨6407, 6411, 1024, 48, 15, 1, false⟩, ⟨6411, 6415, 1024, 48, 15, 1, false⟩,
   ⟨6415, 6423, 1024, 42, 16, 2, false⟩, ⟨6423, 6431, 1024, 42, 15, 1, false⟩,
   ⟨6431, 6439, 1024, 42, 15, 1, false⟩, ⟨6439, 6447, 1024, 42, 14, 1, false⟩,
   ⟨6447, 6455, 1024, 42, 14, 1, false⟩, ⟨6455, 6463, 1024, 42, 14, 1, false⟩,
   ⟨6463, 6471, 1024, 42, 14, 1, false⟩, ⟨6471, 6479, 1024, 42, 13, 1, false⟩,
   ⟨6479, 6487, 1024, 42, 13, 1, false⟩, ⟨6487, 6495, 1024, 42, 13, 1, false⟩,
   ⟨6495, 6503, 1024, 42, 13, 1, false⟩, ⟨6503, 6511, 1024, 42, 13, 1, false⟩,
   ⟨6511, 6519, 1024, 42, 13, 1, false⟩, ⟨6519, 6527, 1024, 42, 13, 1, false⟩,
   ⟨6527, 6535, 1024, 42, 13, 1, false⟩, ⟨6535, 6543, 1024, 42, 13, 1, false⟩,
   ⟨6543, 6559, 1024, 42, 17, 2, false⟩, ⟨6559, 6575, 1024, 42, 16, 1, false⟩,
   ⟨6575, 6591, 1024, 42, 15, 1, false⟩, ⟨6591, 6607, 1024, 42, 15, 1, false⟩,
   ⟨6607, 6623, 1024, 42, 14, 1, false⟩, ⟨6623, 6639, 1024, 42, 14, 1, false⟩,
   ⟨6639, 6655, 1024, 42, 14, 1, false⟩, ⟨6655, 6671, 1024, 42, 13, 1, false⟩,
   ⟨6671, 6687, 1024, 42, 13, 1, false⟩, ⟨6687, 6703, 1024, 42, 13, 1, false⟩,
   ⟨6703, 6719, 1024, 42, 13, 1, false⟩, ⟨6719, 6735, 1024, 42, 13, 1, false⟩,
   ⟨6735, 6751, 1024, 42, 13, 1, false⟩, ⟨6751, 6767, 1024, 42, 13, 1, false⟩,
   ⟨6767, 6783, 1024, 42, 13, 1, false⟩, ⟨6783, 6799, 1024, 42, 13, 1, false⟩,
   ⟨6799, 6815, 1024, 42, 12, 1, false⟩, ⟨6815, 6831, 1024, 42, 12, 1, false⟩,
   ⟨6831, 6847, 1024, 42, 12, 1, false⟩, ⟨6847, 6863, 1024, 42, 12, 1, false⟩,
   ⟨6863, 6879, 1024, 42, 12, 1, false⟩, ⟨6879, 6895, 1024, 42, 12, 1, false⟩,
   ⟨6895, 6911, 1024, 42, 11, 1, false⟩, ⟨6911, 6927, 1024, 42, 11, 1, false⟩,
   ⟨6927, 6943, 1024, 42, 11, 1, false⟩, ⟨6943, 6959, 1024, 42, 11, 1, false⟩,
   ⟨6959, 6975, 1024, 42, 11, 1, false⟩, ⟨6975, 6991, 1024, 42, 11, 1, false⟩,
   ⟨6991, 7007, 1024, 42, 11, 1, false⟩, ⟨7007, 7039, 1024, 42, 15, 1, false⟩,
   ⟨7039, 7071, 1024, 42, 13, 1, false⟩, ⟨7071, 7103, 1024, 42, 12, 1, false⟩,
   ⟨7103, 7135, 1024, 42, 11, 1, false⟩, ⟨7135, 7167, 1024, 42, 11, 1, false⟩,
   ⟨7167, 7199, 1024, 42, 11, 1, false⟩, ⟨7199, 7231, 1024, 41, 11, 1, false⟩,
   ⟨7231, 7263, 1024, 41, 10, 1, false⟩, ⟨7263, 7295, 1024, 41, 10, 1, false⟩,
   ⟨7295, 7327, 1024, 41, 10, 1, false⟩, ⟨7327, 7359, 1024, 41, 10, 1, false⟩]
def pcp030_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨7359, 7391, 1024, 41, 9, 1, false⟩, ⟨7391, 7423, 1024, 41, 9, 1, false⟩,
   ⟨7423, 7455, 1024, 41, 9, 1, false⟩, ⟨7455, 7487, 1024, 41, 9, 1, false⟩,
   ⟨7487, 7551, 1024, 41, 13, 1, false⟩, ⟨7551, 7615, 1024, 41, 11, 1, false⟩,
   ⟨7615, 7679, 1024, 41, 10, 1, false⟩, ⟨7679, 7743, 1024, 41, 9, 1, false⟩,
   ⟨7743, 7807, 1024, 41, 9, 1, false⟩, ⟨7807, 7871, 1024, 41, 9, 1, false⟩,
   ⟨7871, 7935, 1024, 41, 9, 1, false⟩, ⟨7935, 7999, 1024, 41, 9, 1, false⟩,
   ⟨7999, 8063, 1024, 41, 9, 1, false⟩, ⟨8063, 8127, 1024, 41, 8, 1, false⟩,
   ⟨8127, 8191, 1024, 41, 8, 1, false⟩, ⟨8191, 8255, 1024, 41, 8, 1, false⟩,
   ⟨8255, 8319, 1024, 40, 8, 1, false⟩, ⟨8319, 8383, 1024, 40, 7, 1, false⟩,
   ⟨8383, 8511, 1024, 40, 10, 1, false⟩, ⟨8511, 8639, 1024, 40, 9, 1, false⟩,
   ⟨8639, 8767, 1024, 40, 9, 1, false⟩, ⟨8767, 8895, 1024, 40, 8, 1, false⟩,
   ⟨8895, 9023, 1024, 40, 8, 1, false⟩, ⟨9023, 9151, 1024, 40, 7, 1, false⟩,
   ⟨9151, 9279, 1024, 40, 7, 1, false⟩, ⟨9279, 9407, 1024, 39, 7, 1, false⟩,
   ⟨9407, 9535, 1024, 39, 7, 1, false⟩, ⟨9535, 9663, 1024, 39, 7, 1, false⟩,
   ⟨9663, 9791, 1024, 39, 7, 1, false⟩, ⟨9791, 9919, 1024, 39, 7, 1, false⟩,
   ⟨9919, 10047, 1024, 39, 7, 1, false⟩, ⟨10047, 10303, 1024, 39, 9, 1, false⟩,
   ⟨10303, 10559, 1024, 38, 7, 1, false⟩, ⟨10559, 10815, 1024, 38, 7, 1, false⟩,
   ⟨10815, 11071, 1024, 38, 7, 1, false⟩, ⟨11071, 11327, 1024, 38, 7, 1, false⟩,
   ⟨11327, 11583, 1024, 37, 6, 1, false⟩, ⟨11583, 11839, 1024, 37, 6, 1, false⟩,
   ⟨11839, 12095, 1024, 37, 5, 1, false⟩, ⟨12095, 12351, 1024, 37, 5, 1, false⟩,
   ⟨12351, 12607, 1024, 36, 5, 1, false⟩, ⟨12607, 12863, 1024, 36, 5, 1, false⟩,
   ⟨12863, 13375, 1024, 36, 7, 1, false⟩, ⟨13375, 13887, 1024, 35, 7, 1, false⟩,
   ⟨13887, 14399, 1024, 35, 6, 1, false⟩, ⟨14399, 14911, 1024, 34, 5, 1, false⟩,
   ⟨14911, 15423, 1024, 34, 5, 1, false⟩, ⟨15423, 15935, 1024, 33, 7, 0, false⟩,
   ⟨15935, 16447, 1024, 33, 6, 0, false⟩, ⟨16447, 16959, 1024, 32, 5, 0, false⟩,
   ⟨16959, 17471, 1024, 32, 5, 0, false⟩, ⟨17471, 18495, 1024, 31, 7, 1, false⟩,
   ⟨18495, 19519, 1024, 30, 7, 0, false⟩, ⟨19519, 20543, 1024, 29, 6, 0, false⟩,
   ⟨20543, 21567, 1024, 28, 5, 0, false⟩, ⟨21567, 22591, 1024, 27, 5, 0, false⟩,
   ⟨22591, 23615, 1024, 26, 5, 0, false⟩, ⟨23615, 24639, 1024, 25, 4, 0, false⟩,
   ⟨24639, 25663, 1024, 24, 4, 0, false⟩, ⟨25663, 27711, 1024, 23, 7, 0, false⟩]
def pcp030_od4_s1_boxes_c2 : List OddFastBox :=
  [⟨27711, 29759, 1024, 21, 6, 0, false⟩, ⟨29759, 31807, 1024, 19, 5, 0, false⟩,
   ⟨31807, 33855, 1024, 17, 5, 0, false⟩, ⟨33855, 35903, 1024, 15, 5, 0, false⟩,
   ⟨35903, 37951, 1024, 13, 4, 0, false⟩, ⟨37951, 39999, 1024, 11, 4, 0, false⟩,
   ⟨39999, 42047, 1024, 9, 4, 0, false⟩, ⟨42047, 46143, 1024, 7, 6, 0, false⟩,
   ⟨46143, 49152, 1024, 3, 3, 0, false⟩]
def pcp030_od4_s1_boxes : List OddFastBox :=
  pcp030_od4_s1_boxes_c0 ++ pcp030_od4_s1_boxes_c1 ++ pcp030_od4_s1_boxes_c2
private theorem pcp030_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp030_pPos pcp030_pNeg pcp030_pPosCol pcp030_pNegCol
      515 517 1406 1408 1000 4 48 1 49152 1024
      7359 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp030_pPos pcp030_pNeg pcp030_pPosCol pcp030_pNegCol
      515 517 1406 1408 1000 4 48 1 49152 1024
      6401 1024 (pcp030_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_59 <|
  hr
private theorem pcp030_od4_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp030_pPos pcp030_pNeg pcp030_pPosCol pcp030_pNegCol
      515 517 1406 1408 1000 4 48 1 49152 1024
      27711 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp030_pPos pcp030_pNeg pcp030_pPosCol pcp030_pNegCol
      515 517 1406 1408 1000 4 48 1 49152 1024
      7359 1024 (pcp030_od4_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_119 <|
  hr
private theorem pcp030_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp030_pPos pcp030_pNeg pcp030_pPosCol pcp030_pNegCol
      515 517 1406 1408 1000 4 48 1 49152 1024
      27711 1024 pcp030_od4_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od4_s1_128 <|
  checkOddSegFast_nil (by decide)
theorem pcp030_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp030_pPos pcp030_pNeg pcp030_pPosCol pcp030_pNegCol
      515 517 1406 1408 1000 4 48 1 49152 1024
      6401 1024 pcp030_od4_s1_boxes = true :=
  pcp030_od4_s1_ok_s0 <|
  pcp030_od4_s1_ok_s1 <|
  pcp030_od4_s1_ok_last

theorem pcp030_od4_s1 :
    OnRect 515 517 1406 1408 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp030_alpha 48 1 4
        6401 1024 49152 1024) :=
  pcp030_oddSeg 4 6401 1024 (by decide) 49152 1024 (by decide)
    pcp030_od4_s1_boxes rfl pcp030_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
