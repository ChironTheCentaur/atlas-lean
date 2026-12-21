/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP046Core

/-!
# Parent Odd Continuum Chunk 3 for `[103/200,517/1000]x[351/250,703/500]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp046_od3_s0_0 :
    pcp046_odBoxOk 3
      ⟨257, 259, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp046_od3_s0_1 :
    pcp046_odBoxOk 3
      ⟨259, 263, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp046_od3_s0_2 :
    pcp046_odBoxOk 3
      ⟨263, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp046_od3_s0_3 :
    pcp046_odBoxOk 3
      ⟨267, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp046_od3_s0_4 :
    pcp046_odBoxOk 3
      ⟨271, 275, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp046_od3_s0_5 :
    pcp046_odBoxOk 3
      ⟨275, 279, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp046_od3_s0_6 :
    pcp046_odBoxOk 3
      ⟨279, 283, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp046_od3_s0_7 :
    pcp046_odBoxOk 3
      ⟨283, 285, 64, 44, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp046_od3_s0_8 :
    pcp046_odBoxOk 3
      ⟨285, 287, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp046_od3_s0_9 :
    pcp046_odBoxOk 3
      ⟨287, 289, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp046_od3_s0_10 :
    pcp046_odBoxOk 3
      ⟨289, 290, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s0_11 :
    pcp046_odBoxOk 3
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s0_12 :
    pcp046_odBoxOk 3
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s0_13 :
    pcp046_odBoxOk 3
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s0_14 :
    pcp046_odBoxOk 3
      ⟨586, 587, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s0_15 :
    pcp046_odBoxOk 3
      ⟨587, 588, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s0_16 :
    pcp046_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s0_17 :
    pcp046_odBoxOk 3
      ⟨1178, 1179, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s0_18 :
    pcp046_odBoxOk 3
      ⟨1179, 1180, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s0_19 :
    pcp046_odBoxOk 3
      ⟨4720, 4721, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
def pcp046_od3_s0_boxes : List OddFastBox :=
  [⟨257, 259, 64, 44, 12, 1, true⟩, ⟨259, 263, 64, 44, 15, 1, true⟩,
   ⟨263, 267, 64, 44, 12, 1, true⟩, ⟨267, 271, 64, 44, 12, 1, true⟩,
   ⟨271, 275, 64, 44, 12, 1, true⟩, ⟨275, 279, 64, 44, 12, 1, true⟩,
   ⟨279, 283, 64, 44, 14, 1, true⟩, ⟨283, 285, 64, 44, 11, 1, true⟩,
   ⟨285, 287, 64, 44, 12, 1, true⟩, ⟨287, 289, 64, 44, 12, 1, true⟩,
   ⟨289, 290, 64, 44, 12, 1, false⟩, ⟨290, 291, 64, 44, 12, 1, false⟩,
   ⟨291, 292, 64, 44, 12, 1, false⟩, ⟨292, 293, 64, 44, 13, 1, false⟩,
   ⟨586, 587, 128, 44, 12, 1, false⟩, ⟨587, 588, 128, 44, 13, 1, false⟩,
   ⟨588, 589, 128, 44, 14, 1, false⟩, ⟨1178, 1179, 256, 50, 14, 1, false⟩,
   ⟨1179, 1180, 256, 50, 15, 1, false⟩, ⟨4720, 4721, 1024, 50, 16, 1, false⟩]
theorem pcp046_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp046_pPos pcp046_pNeg pcp046_pPosCol pcp046_pNegCol
      515 517 1404 1406 1000 3 48 1 4721 1024 257 64 pcp046_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp046_od3_s0 :
    OnRect 515 517 1404 1406 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp046_alpha 48 1 3
        257 64 4721 1024) :=
  pcp046_oddSeg 3 257 64 (by decide) 4721 1024 (by decide)
    pcp046_od3_s0_boxes rfl pcp046_od3_s0_ok

theorem pcp046_od3_s1_0 :
    pcp046_odBoxOk 3
      ⟨4849, 4851, 1024, 50, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_1 :
    pcp046_odBoxOk 3
      ⟨4851, 4855, 1024, 50, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_2 :
    pcp046_odBoxOk 3
      ⟨4855, 4863, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_3 :
    pcp046_odBoxOk 3
      ⟨4863, 4879, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_4 :
    pcp046_odBoxOk 3
      ⟨4879, 4895, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_5 :
    pcp046_odBoxOk 3
      ⟨4895, 4927, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_6 :
    pcp046_odBoxOk 3
      ⟨4927, 4959, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_7 :
    pcp046_odBoxOk 3
      ⟨4959, 4991, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_8 :
    pcp046_odBoxOk 3
      ⟨4991, 5023, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_9 :
    pcp046_odBoxOk 3
      ⟨5023, 5055, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_10 :
    pcp046_odBoxOk 3
      ⟨5055, 5119, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_11 :
    pcp046_odBoxOk 3
      ⟨5119, 5183, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_12 :
    pcp046_odBoxOk 3
      ⟨5183, 5247, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_13 :
    pcp046_odBoxOk 3
      ⟨5247, 5311, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_14 :
    pcp046_odBoxOk 3
      ⟨5311, 5375, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_15 :
    pcp046_odBoxOk 3
      ⟨5375, 5439, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_16 :
    pcp046_odBoxOk 3
      ⟨5439, 5503, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_17 :
    pcp046_odBoxOk 3
      ⟨5503, 5631, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_18 :
    pcp046_odBoxOk 3
      ⟨5631, 5759, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_19 :
    pcp046_odBoxOk 3
      ⟨5759, 5887, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_20 :
    pcp046_odBoxOk 3
      ⟨5887, 6015, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_21 :
    pcp046_odBoxOk 3
      ⟨6015, 6143, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_22 :
    pcp046_odBoxOk 3
      ⟨6143, 6271, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_23 :
    pcp046_odBoxOk 3
      ⟨6271, 6399, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_24 :
    pcp046_odBoxOk 3
      ⟨6399, 6527, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_25 :
    pcp046_odBoxOk 3
      ⟨6527, 6655, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_26 :
    pcp046_odBoxOk 3
      ⟨6655, 6783, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_27 :
    pcp046_odBoxOk 3
      ⟨6783, 7039, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_28 :
    pcp046_odBoxOk 3
      ⟨7039, 7295, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_29 :
    pcp046_odBoxOk 3
      ⟨7295, 7551, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_30 :
    pcp046_odBoxOk 3
      ⟨7551, 7807, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_31 :
    pcp046_odBoxOk 3
      ⟨7807, 8063, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_32 :
    pcp046_odBoxOk 3
      ⟨8063, 8319, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_33 :
    pcp046_odBoxOk 3
      ⟨8319, 8575, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_34 :
    pcp046_odBoxOk 3
      ⟨8575, 8831, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_35 :
    pcp046_odBoxOk 3
      ⟨8831, 9087, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_36 :
    pcp046_odBoxOk 3
      ⟨9087, 9343, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_37 :
    pcp046_odBoxOk 3
      ⟨9343, 9599, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_38 :
    pcp046_odBoxOk 3
      ⟨9599, 9855, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_39 :
    pcp046_odBoxOk 3
      ⟨9855, 10111, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_40 :
    pcp046_odBoxOk 3
      ⟨10111, 10623, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_41 :
    pcp046_odBoxOk 3
      ⟨10623, 11135, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_42 :
    pcp046_odBoxOk 3
      ⟨11135, 11647, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_43 :
    pcp046_odBoxOk 3
      ⟨11647, 12159, 1024, 37, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_44 :
    pcp046_odBoxOk 3
      ⟨12159, 12671, 1024, 37, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_45 :
    pcp046_odBoxOk 3
      ⟨12671, 13183, 1024, 36, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_46 :
    pcp046_odBoxOk 3
      ⟨13183, 13695, 1024, 36, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_47 :
    pcp046_odBoxOk 3
      ⟨13695, 14207, 1024, 35, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_48 :
    pcp046_odBoxOk 3
      ⟨14207, 14719, 1024, 35, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_49 :
    pcp046_odBoxOk 3
      ⟨14719, 15231, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_50 :
    pcp046_odBoxOk 3
      ⟨15231, 16255, 1024, 34, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_51 :
    pcp046_odBoxOk 3
      ⟨16255, 17279, 1024, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_52 :
    pcp046_odBoxOk 3
      ⟨17279, 18303, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_53 :
    pcp046_odBoxOk 3
      ⟨18303, 19327, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_54 :
    pcp046_odBoxOk 3
      ⟨19327, 20351, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_55 :
    pcp046_odBoxOk 3
      ⟨20351, 21375, 1024, 29, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_56 :
    pcp046_odBoxOk 3
      ⟨21375, 22399, 1024, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_57 :
    pcp046_odBoxOk 3
      ⟨22399, 23423, 1024, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_58 :
    pcp046_odBoxOk 3
      ⟨23423, 25471, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_59 :
    pcp046_odBoxOk 3
      ⟨25471, 27519, 1024, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_60 :
    pcp046_odBoxOk 3
      ⟨27519, 29567, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_61 :
    pcp046_odBoxOk 3
      ⟨29567, 31615, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_62 :
    pcp046_odBoxOk 3
      ⟨31615, 33663, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_63 :
    pcp046_odBoxOk 3
      ⟨33663, 35711, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_64 :
    pcp046_odBoxOk 3
      ⟨35711, 37759, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_65 :
    pcp046_odBoxOk 3
      ⟨37759, 41855, 1024, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_66 :
    pcp046_odBoxOk 3
      ⟨41855, 45951, 1024, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od3_s1_67 :
    pcp046_odBoxOk 3
      ⟨45951, 49152, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp046_od3_s1_boxes : List OddFastBox :=
  [⟨4849, 4851, 1024, 50, 12, 1, false⟩, ⟨4851, 4855, 1024, 50, 12, 1, false⟩,
   ⟨4855, 4863, 1024, 44, 12, 1, false⟩, ⟨4863, 4879, 1024, 44, 13, 1, false⟩,
   ⟨4879, 4895, 1024, 44, 12, 1, false⟩, ⟨4895, 4927, 1024, 44, 14, 1, false⟩,
   ⟨4927, 4959, 1024, 44, 12, 1, false⟩, ⟨4959, 4991, 1024, 44, 11, 1, false⟩,
   ⟨4991, 5023, 1024, 44, 11, 1, false⟩, ⟨5023, 5055, 1024, 44, 10, 1, false⟩,
   ⟨5055, 5119, 1024, 44, 12, 1, false⟩, ⟨5119, 5183, 1024, 44, 11, 1, false⟩,
   ⟨5183, 5247, 1024, 43, 10, 1, false⟩, ⟨5247, 5311, 1024, 43, 10, 1, false⟩,
   ⟨5311, 5375, 1024, 43, 10, 1, false⟩, ⟨5375, 5439, 1024, 43, 9, 1, false⟩,
   ⟨5439, 5503, 1024, 43, 9, 1, false⟩, ⟨5503, 5631, 1024, 43, 10, 1, false⟩,
   ⟨5631, 5759, 1024, 43, 10, 1, false⟩, ⟨5759, 5887, 1024, 43, 9, 1, false⟩,
   ⟨5887, 6015, 1024, 43, 8, 1, false⟩, ⟨6015, 6143, 1024, 43, 8, 1, false⟩,
   ⟨6143, 6271, 1024, 43, 8, 1, false⟩, ⟨6271, 6399, 1024, 42, 8, 1, false⟩,
   ⟨6399, 6527, 1024, 42, 8, 1, false⟩, ⟨6527, 6655, 1024, 42, 7, 1, false⟩,
   ⟨6655, 6783, 1024, 42, 7, 1, false⟩, ⟨6783, 7039, 1024, 42, 10, 1, false⟩,
   ⟨7039, 7295, 1024, 42, 8, 1, false⟩, ⟨7295, 7551, 1024, 41, 8, 1, false⟩,
   ⟨7551, 7807, 1024, 41, 8, 1, false⟩, ⟨7807, 8063, 1024, 41, 7, 1, false⟩,
   ⟨8063, 8319, 1024, 41, 7, 1, false⟩, ⟨8319, 8575, 1024, 40, 6, 1, false⟩,
   ⟨8575, 8831, 1024, 40, 6, 1, false⟩, ⟨8831, 9087, 1024, 40, 6, 1, false⟩,
   ⟨9087, 9343, 1024, 40, 6, 1, false⟩, ⟨9343, 9599, 1024, 39, 6, 1, false⟩,
   ⟨9599, 9855, 1024, 39, 6, 1, false⟩, ⟨9855, 10111, 1024, 39, 5, 1, false⟩,
   ⟨10111, 10623, 1024, 39, 8, 1, false⟩, ⟨10623, 11135, 1024, 38, 7, 1, false⟩,
   ⟨11135, 11647, 1024, 38, 6, 1, false⟩, ⟨11647, 12159, 1024, 37, 7, 0, false⟩,
   ⟨12159, 12671, 1024, 37, 6, 0, false⟩, ⟨12671, 13183, 1024, 36, 6, 0, false⟩,
   ⟨13183, 13695, 1024, 36, 5, 0, false⟩, ⟨13695, 14207, 1024, 35, 5, 0, false⟩,
   ⟨14207, 14719, 1024, 35, 5, 0, false⟩, ⟨14719, 15231, 1024, 34, 5, 0, false⟩,
   ⟨15231, 16255, 1024, 34, 8, 0, false⟩, ⟨16255, 17279, 1024, 33, 6, 0, false⟩,
   ⟨17279, 18303, 1024, 32, 5, 0, false⟩, ⟨18303, 19327, 1024, 31, 5, 0, false⟩,
   ⟨19327, 20351, 1024, 30, 5, 0, false⟩, ⟨20351, 21375, 1024, 29, 4, 0, false⟩,
   ⟨21375, 22399, 1024, 28, 4, 0, false⟩, ⟨22399, 23423, 1024, 27, 4, 0, false⟩,
   ⟨23423, 25471, 1024, 26, 6, 0, false⟩, ⟨25471, 27519, 1024, 24, 6, 0, false⟩,
   ⟨27519, 29567, 1024, 22, 5, 0, false⟩, ⟨29567, 31615, 1024, 20, 5, 0, false⟩,
   ⟨31615, 33663, 1024, 18, 5, 0, false⟩, ⟨33663, 35711, 1024, 16, 4, 0, false⟩,
   ⟨35711, 37759, 1024, 14, 4, 0, false⟩, ⟨37759, 41855, 1024, 12, 7, 0, false⟩,
   ⟨41855, 45951, 1024, 8, 6, 0, false⟩, ⟨45951, 49152, 1024, 4, 4, 0, false⟩]
theorem pcp046_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp046_pPos pcp046_pNeg pcp046_pPosCol pcp046_pNegCol
      515 517 1404 1406 1000 3 48 1 49152 1024 4849 1024 pcp046_od3_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od3_s1_67 <|
  checkOddSegFast_nil (by decide)

theorem pcp046_od3_s1 :
    OnRect 515 517 1404 1406 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp046_alpha 48 1 3
        4849 1024 49152 1024) :=
  pcp046_oddSeg 3 4849 1024 (by decide) 49152 1024 (by decide)
    pcp046_od3_s1_boxes rfl pcp046_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
