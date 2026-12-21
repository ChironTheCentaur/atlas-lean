/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP037Core

/-!
# Parent Odd Continuum Chunk 6 for `[517/1000,324/625]x[1311/1000,33/25]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp037_od6_s0_0 :
    pcp037_odBoxOk 6
      ⟨112, 113, 16, 41, 13, 5, true⟩ = true := by
  decide +kernel
theorem pcp037_od6_s0_1 :
    pcp037_odBoxOk 6
      ⟨113, 114, 16, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp037_od6_s0_2 :
    pcp037_odBoxOk 6
      ⟨228, 229, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp037_od6_s0_3 :
    pcp037_odBoxOk 6
      ⟨229, 230, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp037_od6_s0_4 :
    pcp037_odBoxOk 6
      ⟨230, 231, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp037_od6_s0_5 :
    pcp037_odBoxOk 6
      ⟨231, 232, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp037_od6_s0_6 :
    pcp037_odBoxOk 6
      ⟨232, 233, 32, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp037_od6_s0_7 :
    pcp037_odBoxOk 6
      ⟨466, 467, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp037_od6_s0_8 :
    pcp037_odBoxOk 6
      ⟨467, 468, 64, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp037_od6_s0_9 :
    pcp037_odBoxOk 6
      ⟨936, 937, 128, 41, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp037_od6_s0_10 :
    pcp037_odBoxOk 6
      ⟨937, 938, 128, 41, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp037_od6_s0_11 :
    pcp037_odBoxOk 6
      ⟨3752, 3753, 512, 47, 15, 5, true⟩ = true := by
  decide +kernel
def pcp037_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 13, 5, true⟩, ⟨113, 114, 16, 41, 13, 1, true⟩,
   ⟨228, 229, 32, 41, 11, 1, true⟩, ⟨229, 230, 32, 41, 11, 1, true⟩,
   ⟨230, 231, 32, 41, 11, 1, true⟩, ⟨231, 232, 32, 41, 11, 1, true⟩,
   ⟨232, 233, 32, 41, 13, 1, true⟩, ⟨466, 467, 64, 41, 12, 1, true⟩,
   ⟨467, 468, 64, 41, 13, 1, true⟩, ⟨936, 937, 128, 41, 14, 1, true⟩,
   ⟨937, 938, 128, 41, 14, 4, true⟩, ⟨3752, 3753, 512, 47, 15, 5, true⟩]
theorem pcp037_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp037_pPos pcp037_pNeg pcp037_pPosCol pcp037_pNegCol
      2585 2592 6555 6600 5000 6 48 1 3753 512 112 16 pcp037_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp037_od6_s0 :
    OnRect 2585 2592 6555 6600 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp037_alpha 48 1 6
        112 16 3753 512) :=
  pcp037_oddSeg 6 112 16 (by decide) 3753 512 (by decide)
    pcp037_od6_s0_boxes rfl pcp037_od6_s0_ok

theorem pcp037_od6_s1_0 :
    pcp037_odBoxOk 6
      ⟨3865, 3867, 512, 47, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_1 :
    pcp037_odBoxOk 6
      ⟨3867, 3871, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_2 :
    pcp037_odBoxOk 6
      ⟨3871, 3879, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_3 :
    pcp037_odBoxOk 6
      ⟨3879, 3895, 512, 41, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_4 :
    pcp037_odBoxOk 6
      ⟨3895, 3911, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_5 :
    pcp037_odBoxOk 6
      ⟨3911, 3927, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_6 :
    pcp037_odBoxOk 6
      ⟨3927, 3943, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_7 :
    pcp037_odBoxOk 6
      ⟨3943, 3959, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_8 :
    pcp037_odBoxOk 6
      ⟨3959, 3991, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_9 :
    pcp037_odBoxOk 6
      ⟨3991, 4023, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_10 :
    pcp037_odBoxOk 6
      ⟨4023, 4055, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_11 :
    pcp037_odBoxOk 6
      ⟨4055, 4087, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_12 :
    pcp037_odBoxOk 6
      ⟨4087, 4119, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_13 :
    pcp037_odBoxOk 6
      ⟨4119, 4151, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_14 :
    pcp037_odBoxOk 6
      ⟨4151, 4183, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_15 :
    pcp037_odBoxOk 6
      ⟨4183, 4247, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_16 :
    pcp037_odBoxOk 6
      ⟨4247, 4311, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_17 :
    pcp037_odBoxOk 6
      ⟨4311, 4375, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_18 :
    pcp037_odBoxOk 6
      ⟨4375, 4439, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_19 :
    pcp037_odBoxOk 6
      ⟨4439, 4503, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_20 :
    pcp037_odBoxOk 6
      ⟨4503, 4567, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_21 :
    pcp037_odBoxOk 6
      ⟨4567, 4631, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_22 :
    pcp037_odBoxOk 6
      ⟨4631, 4695, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_23 :
    pcp037_odBoxOk 6
      ⟨4695, 4759, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_24 :
    pcp037_odBoxOk 6
      ⟨4759, 4823, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_25 :
    pcp037_odBoxOk 6
      ⟨4823, 4887, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_26 :
    pcp037_odBoxOk 6
      ⟨4887, 4951, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_27 :
    pcp037_odBoxOk 6
      ⟨4951, 5079, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_28 :
    pcp037_odBoxOk 6
      ⟨5079, 5207, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_29 :
    pcp037_odBoxOk 6
      ⟨5207, 5335, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_30 :
    pcp037_odBoxOk 6
      ⟨5335, 5463, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_31 :
    pcp037_odBoxOk 6
      ⟨5463, 5591, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_32 :
    pcp037_odBoxOk 6
      ⟨5591, 5719, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_33 :
    pcp037_odBoxOk 6
      ⟨5719, 5847, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_34 :
    pcp037_odBoxOk 6
      ⟨5847, 5975, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_35 :
    pcp037_odBoxOk 6
      ⟨5975, 6103, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_36 :
    pcp037_odBoxOk 6
      ⟨6103, 6231, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_37 :
    pcp037_odBoxOk 6
      ⟨6231, 6359, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_38 :
    pcp037_odBoxOk 6
      ⟨6359, 6487, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_39 :
    pcp037_odBoxOk 6
      ⟨6487, 6615, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_40 :
    pcp037_odBoxOk 6
      ⟨6615, 6871, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_41 :
    pcp037_odBoxOk 6
      ⟨6871, 7127, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_42 :
    pcp037_odBoxOk 6
      ⟨7127, 7383, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_43 :
    pcp037_odBoxOk 6
      ⟨7383, 7639, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_44 :
    pcp037_odBoxOk 6
      ⟨7639, 7895, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_45 :
    pcp037_odBoxOk 6
      ⟨7895, 8151, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_46 :
    pcp037_odBoxOk 6
      ⟨8151, 8407, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_47 :
    pcp037_odBoxOk 6
      ⟨8407, 8663, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_48 :
    pcp037_odBoxOk 6
      ⟨8663, 9175, 512, 32, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_49 :
    pcp037_odBoxOk 6
      ⟨9175, 9687, 512, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_50 :
    pcp037_odBoxOk 6
      ⟨9687, 10199, 512, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_51 :
    pcp037_odBoxOk 6
      ⟨10199, 10711, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_52 :
    pcp037_odBoxOk 6
      ⟨10711, 11223, 512, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_53 :
    pcp037_odBoxOk 6
      ⟨11223, 11735, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_54 :
    pcp037_odBoxOk 6
      ⟨11735, 12247, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_55 :
    pcp037_odBoxOk 6
      ⟨12247, 12759, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_56 :
    pcp037_odBoxOk 6
      ⟨12759, 13783, 512, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_57 :
    pcp037_odBoxOk 6
      ⟨13783, 14807, 512, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_58 :
    pcp037_odBoxOk 6
      ⟨14807, 15831, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_59 :
    pcp037_odBoxOk 6
      ⟨15831, 16855, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_60 :
    pcp037_odBoxOk 6
      ⟨16855, 17879, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_61 :
    pcp037_odBoxOk 6
      ⟨17879, 18903, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_62 :
    pcp037_odBoxOk 6
      ⟨18903, 19927, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_63 :
    pcp037_odBoxOk 6
      ⟨19927, 20951, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_64 :
    pcp037_odBoxOk 6
      ⟨20951, 22999, 512, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od6_s1_65 :
    pcp037_odBoxOk 6
      ⟨22999, 24576, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp037_od6_s1_boxes : List OddFastBox :=
  [⟨3865, 3867, 512, 47, 12, 1, false⟩, ⟨3867, 3871, 512, 41, 12, 1, false⟩,
   ⟨3871, 3879, 512, 41, 12, 1, false⟩, ⟨3879, 3895, 512, 41, 14, 2, false⟩,
   ⟨3895, 3911, 512, 41, 11, 1, false⟩, ⟨3911, 3927, 512, 41, 11, 1, false⟩,
   ⟨3927, 3943, 512, 41, 10, 1, false⟩, ⟨3943, 3959, 512, 41, 10, 1, false⟩,
   ⟨3959, 3991, 512, 41, 11, 1, false⟩, ⟨3991, 4023, 512, 41, 10, 1, false⟩,
   ⟨4023, 4055, 512, 41, 9, 1, false⟩, ⟨4055, 4087, 512, 41, 9, 1, false⟩,
   ⟨4087, 4119, 512, 41, 9, 1, false⟩, ⟨4119, 4151, 512, 40, 8, 1, false⟩,
   ⟨4151, 4183, 512, 40, 8, 1, false⟩, ⟨4183, 4247, 512, 40, 10, 1, false⟩,
   ⟨4247, 4311, 512, 40, 9, 1, false⟩, ⟨4311, 4375, 512, 40, 8, 1, false⟩,
   ⟨4375, 4439, 512, 40, 8, 1, false⟩, ⟨4439, 4503, 512, 40, 8, 1, false⟩,
   ⟨4503, 4567, 512, 40, 7, 1, false⟩, ⟨4567, 4631, 512, 40, 7, 1, false⟩,
   ⟨4631, 4695, 512, 39, 7, 1, false⟩, ⟨4695, 4759, 512, 39, 7, 1, false⟩,
   ⟨4759, 4823, 512, 39, 7, 1, false⟩, ⟨4823, 4887, 512, 39, 7, 1, false⟩,
   ⟨4887, 4951, 512, 39, 7, 1, false⟩, ⟨4951, 5079, 512, 39, 9, 1, false⟩,
   ⟨5079, 5207, 512, 39, 8, 1, false⟩, ⟨5207, 5335, 512, 38, 8, 1, false⟩,
   ⟨5335, 5463, 512, 38, 7, 1, false⟩, ⟨5463, 5591, 512, 38, 7, 1, false⟩,
   ⟨5591, 5719, 512, 38, 7, 1, false⟩, ⟨5719, 5847, 512, 37, 7, 1, false⟩,
   ⟨5847, 5975, 512, 37, 6, 1, false⟩, ⟨5975, 6103, 512, 37, 6, 1, false⟩,
   ⟨6103, 6231, 512, 37, 6, 1, false⟩, ⟨6231, 6359, 512, 36, 6, 1, false⟩,
   ⟨6359, 6487, 512, 36, 6, 1, false⟩, ⟨6487, 6615, 512, 36, 5, 1, false⟩,
   ⟨6615, 6871, 512, 36, 8, 1, false⟩, ⟨6871, 7127, 512, 35, 7, 1, false⟩,
   ⟨7127, 7383, 512, 35, 6, 1, false⟩, ⟨7383, 7639, 512, 34, 6, 1, false⟩,
   ⟨7639, 7895, 512, 34, 5, 1, false⟩, ⟨7895, 8151, 512, 33, 5, 1, false⟩,
   ⟨8151, 8407, 512, 33, 5, 1, false⟩, ⟨8407, 8663, 512, 32, 5, 1, false⟩,
   ⟨8663, 9175, 512, 32, 8, 1, false⟩, ⟨9175, 9687, 512, 31, 6, 1, false⟩,
   ⟨9687, 10199, 512, 30, 6, 1, false⟩, ⟨10199, 10711, 512, 29, 5, 1, false⟩,
   ⟨10711, 11223, 512, 28, 6, 0, false⟩, ⟨11223, 11735, 512, 27, 5, 0, false⟩,
   ⟨11735, 12247, 512, 26, 5, 0, false⟩, ⟨12247, 12759, 512, 25, 5, 0, false⟩,
   ⟨12759, 13783, 512, 24, 6, 1, false⟩, ⟨13783, 14807, 512, 22, 6, 0, false⟩,
   ⟨14807, 15831, 512, 20, 5, 0, false⟩, ⟨15831, 16855, 512, 18, 5, 0, false⟩,
   ⟨16855, 17879, 512, 16, 5, 0, false⟩, ⟨17879, 18903, 512, 14, 4, 0, false⟩,
   ⟨18903, 19927, 512, 12, 4, 0, false⟩, ⟨19927, 20951, 512, 10, 4, 0, false⟩,
   ⟨20951, 22999, 512, 8, 6, 0, false⟩, ⟨22999, 24576, 512, 4, 4, 0, false⟩]
theorem pcp037_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp037_pPos pcp037_pNeg pcp037_pPosCol pcp037_pNegCol
      2585 2592 6555 6600 5000 6 48 1 24576 512 3865 512 pcp037_od6_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od6_s1_65 <|
  checkOddSegFast_nil (by decide)

theorem pcp037_od6_s1 :
    OnRect 2585 2592 6555 6600 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp037_alpha 48 1 6
        3865 512 24576 512) :=
  pcp037_oddSeg 6 3865 512 (by decide) 24576 512 (by decide)
    pcp037_od6_s1_boxes rfl pcp037_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
