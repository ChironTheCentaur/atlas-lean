/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP099Core

/-!
# Parent Odd Continuum Chunk 6 for `[64/125,1027/2000]x[51/40,257/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp099_od6_s0_0 :
    pcp099_odBoxOk 6
      ⟨112, 113, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp099_od6_s0_1 :
    pcp099_odBoxOk 6
      ⟨113, 114, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp099_od6_s0_2 :
    pcp099_odBoxOk 6
      ⟨114, 115, 16, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp099_od6_s0_3 :
    pcp099_odBoxOk 6
      ⟨230, 231, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp099_od6_s0_4 :
    pcp099_odBoxOk 6
      ⟨231, 232, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp099_od6_s0_5 :
    pcp099_odBoxOk 6
      ⟨232, 233, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp099_od6_s0_6 :
    pcp099_odBoxOk 6
      ⟨233, 234, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp099_od6_s0_7 :
    pcp099_odBoxOk 6
      ⟨234, 235, 32, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp099_od6_s0_8 :
    pcp099_odBoxOk 6
      ⟨470, 471, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp099_od6_s0_9 :
    pcp099_odBoxOk 6
      ⟨471, 472, 64, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp099_od6_s0_10 :
    pcp099_odBoxOk 6
      ⟨472, 473, 64, 41, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp099_od6_s0_11 :
    pcp099_odBoxOk 6
      ⟨473, 474, 64, 41, 15, 5, true⟩ = true := by
  decide +kernel
theorem pcp099_od6_s0_12 :
    pcp099_odBoxOk 6
      ⟨948, 949, 128, 41, 15, 5, true⟩ = true := by
  decide +kernel
theorem pcp099_od6_s0_13 :
    pcp099_odBoxOk 6
      ⟨3796, 3797, 512, 47, 15, 5, true⟩ = true := by
  decide +kernel
theorem pcp099_od6_s0_14 :
    pcp099_odBoxOk 6
      ⟨7594, 7595, 1024, 47, 17, 5, true⟩ = true := by
  decide +kernel
def pcp099_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 11, 1, true⟩, ⟨113, 114, 16, 41, 11, 1, true⟩,
   ⟨114, 115, 16, 41, 13, 1, true⟩, ⟨230, 231, 32, 41, 11, 1, true⟩,
   ⟨231, 232, 32, 41, 11, 1, true⟩, ⟨232, 233, 32, 41, 11, 1, true⟩,
   ⟨233, 234, 32, 41, 12, 1, true⟩, ⟨234, 235, 32, 41, 13, 1, true⟩,
   ⟨470, 471, 64, 41, 12, 1, true⟩, ⟨471, 472, 64, 41, 13, 1, true⟩,
   ⟨472, 473, 64, 41, 15, 1, true⟩, ⟨473, 474, 64, 41, 15, 5, true⟩,
   ⟨948, 949, 128, 41, 15, 5, true⟩, ⟨3796, 3797, 512, 47, 15, 5, true⟩,
   ⟨7594, 7595, 1024, 47, 17, 5, true⟩]
theorem pcp099_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp099_pPos pcp099_pNeg pcp099_pPosCol pcp099_pNegCol
      1024 1027 2550 2570 2000 6 48 1 7595 1024 112 16 pcp099_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp099_od6_s0 :
    OnRect 1024 1027 2550 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp099_alpha 48 1 6
        112 16 7595 1024) :=
  pcp099_oddSeg 6 112 16 (by decide) 7595 1024 (by decide)
    pcp099_od6_s0_boxes rfl pcp099_od6_s0_ok

theorem pcp099_od6_s1_0 :
    pcp099_odBoxOk 6
      ⟨7707, 7709, 1024, 47, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_1 :
    pcp099_odBoxOk 6
      ⟨7709, 7713, 1024, 47, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_2 :
    pcp099_odBoxOk 6
      ⟨7713, 7721, 1024, 41, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_3 :
    pcp099_odBoxOk 6
      ⟨7721, 7737, 1024, 41, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_4 :
    pcp099_odBoxOk 6
      ⟨7737, 7753, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_5 :
    pcp099_odBoxOk 6
      ⟨7753, 7769, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_6 :
    pcp099_odBoxOk 6
      ⟨7769, 7801, 1024, 41, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_7 :
    pcp099_odBoxOk 6
      ⟨7801, 7833, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_8 :
    pcp099_odBoxOk 6
      ⟨7833, 7865, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_9 :
    pcp099_odBoxOk 6
      ⟨7865, 7897, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_10 :
    pcp099_odBoxOk 6
      ⟨7897, 7929, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_11 :
    pcp099_odBoxOk 6
      ⟨7929, 7961, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_12 :
    pcp099_odBoxOk 6
      ⟨7961, 8025, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_13 :
    pcp099_odBoxOk 6
      ⟨8025, 8089, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_14 :
    pcp099_odBoxOk 6
      ⟨8089, 8153, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_15 :
    pcp099_odBoxOk 6
      ⟨8153, 8217, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_16 :
    pcp099_odBoxOk 6
      ⟨8217, 8281, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_17 :
    pcp099_odBoxOk 6
      ⟨8281, 8345, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_18 :
    pcp099_odBoxOk 6
      ⟨8345, 8409, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_19 :
    pcp099_odBoxOk 6
      ⟨8409, 8537, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_20 :
    pcp099_odBoxOk 6
      ⟨8537, 8665, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_21 :
    pcp099_odBoxOk 6
      ⟨8665, 8793, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_22 :
    pcp099_odBoxOk 6
      ⟨8793, 8921, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_23 :
    pcp099_odBoxOk 6
      ⟨8921, 9049, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_24 :
    pcp099_odBoxOk 6
      ⟨9049, 9177, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_25 :
    pcp099_odBoxOk 6
      ⟨9177, 9305, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_26 :
    pcp099_odBoxOk 6
      ⟨9305, 9433, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_27 :
    pcp099_odBoxOk 6
      ⟨9433, 9561, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_28 :
    pcp099_odBoxOk 6
      ⟨9561, 9689, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_29 :
    pcp099_odBoxOk 6
      ⟨9689, 9817, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_30 :
    pcp099_odBoxOk 6
      ⟨9817, 9945, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_31 :
    pcp099_odBoxOk 6
      ⟨9945, 10201, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_32 :
    pcp099_odBoxOk 6
      ⟨10201, 10457, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_33 :
    pcp099_odBoxOk 6
      ⟨10457, 10713, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_34 :
    pcp099_odBoxOk 6
      ⟨10713, 10969, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_35 :
    pcp099_odBoxOk 6
      ⟨10969, 11225, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_36 :
    pcp099_odBoxOk 6
      ⟨11225, 11481, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_37 :
    pcp099_odBoxOk 6
      ⟨11481, 11737, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_38 :
    pcp099_odBoxOk 6
      ⟨11737, 11993, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_39 :
    pcp099_odBoxOk 6
      ⟨11993, 12249, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_40 :
    pcp099_odBoxOk 6
      ⟨12249, 12505, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_41 :
    pcp099_odBoxOk 6
      ⟨12505, 12761, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_42 :
    pcp099_odBoxOk 6
      ⟨12761, 13017, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_43 :
    pcp099_odBoxOk 6
      ⟨13017, 13529, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_44 :
    pcp099_odBoxOk 6
      ⟨13529, 14041, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_45 :
    pcp099_odBoxOk 6
      ⟨14041, 14553, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_46 :
    pcp099_odBoxOk 6
      ⟨14553, 15065, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_47 :
    pcp099_odBoxOk 6
      ⟨15065, 15577, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_48 :
    pcp099_odBoxOk 6
      ⟨15577, 16089, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_49 :
    pcp099_odBoxOk 6
      ⟨16089, 16601, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_50 :
    pcp099_odBoxOk 6
      ⟨16601, 17113, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_51 :
    pcp099_odBoxOk 6
      ⟨17113, 17625, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_52 :
    pcp099_odBoxOk 6
      ⟨17625, 18137, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_53 :
    pcp099_odBoxOk 6
      ⟨18137, 18649, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_54 :
    pcp099_odBoxOk 6
      ⟨18649, 19673, 1024, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_55 :
    pcp099_odBoxOk 6
      ⟨19673, 20697, 1024, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_56 :
    pcp099_odBoxOk 6
      ⟨20697, 21721, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_57 :
    pcp099_odBoxOk 6
      ⟨21721, 22745, 1024, 27, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_58 :
    pcp099_odBoxOk 6
      ⟨22745, 23769, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_59 :
    pcp099_odBoxOk 6
      ⟨23769, 24793, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_60 :
    pcp099_odBoxOk 6
      ⟨24793, 25817, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_61 :
    pcp099_odBoxOk 6
      ⟨25817, 26841, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_62 :
    pcp099_odBoxOk 6
      ⟨26841, 27865, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_63 :
    pcp099_odBoxOk 6
      ⟨27865, 28889, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_64 :
    pcp099_odBoxOk 6
      ⟨28889, 30937, 1024, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_65 :
    pcp099_odBoxOk 6
      ⟨30937, 32985, 1024, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_66 :
    pcp099_odBoxOk 6
      ⟨32985, 35033, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_67 :
    pcp099_odBoxOk 6
      ⟨35033, 37081, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_68 :
    pcp099_odBoxOk 6
      ⟨37081, 39129, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_69 :
    pcp099_odBoxOk 6
      ⟨39129, 41177, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_70 :
    pcp099_odBoxOk 6
      ⟨41177, 43225, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_71 :
    pcp099_odBoxOk 6
      ⟨43225, 45273, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_72 :
    pcp099_odBoxOk 6
      ⟨90546, 94425, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od6_s1_73 :
    pcp099_odBoxOk 6
      ⟨94425, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp099_od6_s1_boxes : List OddFastBox :=
  [⟨7707, 7709, 1024, 47, 15, 2, false⟩, ⟨7709, 7713, 1024, 47, 15, 1, false⟩,
   ⟨7713, 7721, 1024, 41, 15, 1, false⟩, ⟨7721, 7737, 1024, 41, 17, 1, false⟩,
   ⟨7737, 7753, 1024, 41, 13, 1, false⟩, ⟨7753, 7769, 1024, 41, 12, 1, false⟩,
   ⟨7769, 7801, 1024, 41, 15, 2, false⟩, ⟨7801, 7833, 1024, 41, 12, 1, false⟩,
   ⟨7833, 7865, 1024, 41, 11, 1, false⟩, ⟨7865, 7897, 1024, 41, 11, 1, false⟩,
   ⟨7897, 7929, 1024, 41, 10, 1, false⟩, ⟨7929, 7961, 1024, 41, 10, 1, false⟩,
   ⟨7961, 8025, 1024, 41, 11, 1, false⟩, ⟨8025, 8089, 1024, 41, 10, 1, false⟩,
   ⟨8089, 8153, 1024, 41, 9, 1, false⟩, ⟨8153, 8217, 1024, 41, 9, 1, false⟩,
   ⟨8217, 8281, 1024, 40, 9, 1, false⟩, ⟨8281, 8345, 1024, 40, 8, 1, false⟩,
   ⟨8345, 8409, 1024, 40, 8, 1, false⟩, ⟨8409, 8537, 1024, 40, 12, 1, false⟩,
   ⟨8537, 8665, 1024, 40, 9, 1, false⟩, ⟨8665, 8793, 1024, 40, 9, 1, false⟩,
   ⟨8793, 8921, 1024, 40, 8, 1, false⟩, ⟨8921, 9049, 1024, 40, 8, 1, false⟩,
   ⟨9049, 9177, 1024, 40, 7, 1, false⟩, ⟨9177, 9305, 1024, 40, 7, 1, false⟩,
   ⟨9305, 9433, 1024, 39, 7, 1, false⟩, ⟨9433, 9561, 1024, 39, 7, 1, false⟩,
   ⟨9561, 9689, 1024, 39, 7, 1, false⟩, ⟨9689, 9817, 1024, 39, 7, 1, false⟩,
   ⟨9817, 9945, 1024, 39, 6, 1, false⟩, ⟨9945, 10201, 1024, 39, 9, 1, false⟩,
   ⟨10201, 10457, 1024, 39, 7, 1, false⟩, ⟨10457, 10713, 1024, 38, 7, 1, false⟩,
   ⟨10713, 10969, 1024, 38, 7, 1, false⟩, ⟨10969, 11225, 1024, 38, 7, 1, false⟩,
   ⟨11225, 11481, 1024, 38, 6, 1, false⟩, ⟨11481, 11737, 1024, 37, 6, 1, false⟩,
   ⟨11737, 11993, 1024, 37, 6, 1, false⟩, ⟨11993, 12249, 1024, 37, 6, 1, false⟩,
   ⟨12249, 12505, 1024, 37, 5, 1, false⟩, ⟨12505, 12761, 1024, 36, 5, 1, false⟩,
   ⟨12761, 13017, 1024, 36, 5, 1, false⟩, ⟨13017, 13529, 1024, 36, 9, 1, false⟩,
   ⟨13529, 14041, 1024, 35, 7, 1, false⟩, ⟨14041, 14553, 1024, 35, 6, 1, false⟩,
   ⟨14553, 15065, 1024, 34, 6, 1, false⟩, ⟨15065, 15577, 1024, 34, 5, 1, false⟩,
   ⟨15577, 16089, 1024, 33, 5, 1, false⟩, ⟨16089, 16601, 1024, 33, 5, 1, false⟩,
   ⟨16601, 17113, 1024, 32, 5, 1, false⟩, ⟨17113, 17625, 1024, 32, 5, 1, false⟩,
   ⟨17625, 18137, 1024, 31, 5, 1, false⟩, ⟨18137, 18649, 1024, 31, 5, 1, false⟩,
   ⟨18649, 19673, 1024, 30, 7, 1, false⟩, ⟨19673, 20697, 1024, 29, 6, 1, false⟩,
   ⟨20697, 21721, 1024, 28, 5, 1, false⟩, ⟨21721, 22745, 1024, 27, 8, 0, false⟩,
   ⟨22745, 23769, 1024, 26, 6, 0, false⟩, ⟨23769, 24793, 1024, 25, 5, 0, false⟩,
   ⟨24793, 25817, 1024, 24, 5, 0, false⟩, ⟨25817, 26841, 1024, 23, 5, 0, false⟩,
   ⟨26841, 27865, 1024, 22, 4, 0, false⟩, ⟨27865, 28889, 1024, 21, 4, 0, false⟩,
   ⟨28889, 30937, 1024, 20, 7, 1, false⟩, ⟨30937, 32985, 1024, 18, 6, 0, false⟩,
   ⟨32985, 35033, 1024, 16, 5, 0, false⟩, ⟨35033, 37081, 1024, 14, 5, 0, false⟩,
   ⟨37081, 39129, 1024, 12, 5, 0, false⟩, ⟨39129, 41177, 1024, 10, 5, 0, false⟩,
   ⟨41177, 43225, 1024, 8, 4, 0, false⟩, ⟨43225, 45273, 1024, 6, 4, 0, false⟩,
   ⟨90546, 94425, 2048, 4, 3, 0, false⟩, ⟨94425, 98304, 2048, 2, 2, 0, false⟩]
theorem pcp099_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp099_pPos pcp099_pNeg pcp099_pPosCol pcp099_pNegCol
      1024 1027 2550 2570 2000 6 48 1 98304 2048 7707 1024 pcp099_od6_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od6_s1_73 <|
  checkOddSegFast_nil (by decide)

theorem pcp099_od6_s1 :
    OnRect 1024 1027 2550 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp099_alpha 48 1 6
        7707 1024 98304 2048) :=
  pcp099_oddSeg 6 7707 1024 (by decide) 98304 2048 (by decide)
    pcp099_od6_s1_boxes rfl pcp099_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
