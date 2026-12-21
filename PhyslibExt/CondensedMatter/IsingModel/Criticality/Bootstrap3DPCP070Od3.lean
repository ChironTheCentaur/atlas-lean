/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP070Core

/-!
# Parent Odd Continuum Chunk 3 for `[517/1000,324/625]x[1269/1000,51/40]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp070_od3_s0_0 :
    pcp070_odBoxOk 3
      ⟨64, 65, 16, 44, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp070_od3_s0_1 :
    pcp070_odBoxOk 3
      ⟨65, 66, 16, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp070_od3_s0_2 :
    pcp070_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp070_od3_s0_3 :
    pcp070_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp070_od3_s0_4 :
    pcp070_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp070_od3_s0_5 :
    pcp070_odBoxOk 3
      ⟨135, 136, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp070_od3_s0_6 :
    pcp070_odBoxOk 3
      ⟨136, 137, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp070_od3_s0_7 :
    pcp070_odBoxOk 3
      ⟨137, 138, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp070_od3_s0_8 :
    pcp070_odBoxOk 3
      ⟨276, 277, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp070_od3_s0_9 :
    pcp070_odBoxOk 3
      ⟨277, 278, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp070_od3_s0_10 :
    pcp070_odBoxOk 3
      ⟨556, 557, 128, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp070_od3_s0_11 :
    pcp070_odBoxOk 3
      ⟨1114, 1115, 256, 50, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp070_od3_s0_12 :
    pcp070_odBoxOk 3
      ⟨4460, 4461, 1024, 50, 16, 5, true⟩ = true := by
  decide +kernel
def pcp070_od3_s0_boxes : List OddFastBox :=
  [⟨64, 65, 16, 44, 12, 4, true⟩, ⟨65, 66, 16, 44, 14, 4, true⟩, ⟨132, 133, 32, 44, 12, 1, true⟩,
   ⟨133, 134, 32, 44, 12, 1, true⟩, ⟨134, 135, 32, 44, 12, 1, true⟩,
   ⟨135, 136, 32, 44, 13, 1, true⟩, ⟨136, 137, 32, 44, 14, 1, true⟩,
   ⟨137, 138, 32, 44, 15, 4, true⟩, ⟨276, 277, 64, 44, 14, 1, true⟩,
   ⟨277, 278, 64, 44, 14, 4, true⟩, ⟨556, 557, 128, 44, 14, 4, true⟩,
   ⟨1114, 1115, 256, 50, 16, 4, true⟩, ⟨4460, 4461, 1024, 50, 16, 5, true⟩]
theorem pcp070_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp070_pPos pcp070_pNeg pcp070_pPosCol pcp070_pNegCol
      2585 2592 6345 6375 5000 3 48 1 4461 1024 64 16 pcp070_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp070_od3_s0 :
    OnRect 2585 2592 6345 6375 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp070_alpha 48 1 3
        64 16 4461 1024) :=
  pcp070_oddSeg 3 64 16 (by decide) 4461 1024 (by decide)
    pcp070_od3_s0_boxes rfl pcp070_od3_s0_ok

theorem pcp070_od3_s1_0 :
    pcp070_odBoxOk 3
      ⟨5037, 5039, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_1 :
    pcp070_odBoxOk 3
      ⟨5039, 5043, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_2 :
    pcp070_odBoxOk 3
      ⟨5043, 5051, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_3 :
    pcp070_odBoxOk 3
      ⟨5051, 5067, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_4 :
    pcp070_odBoxOk 3
      ⟨5067, 5083, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_5 :
    pcp070_odBoxOk 3
      ⟨5083, 5099, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_6 :
    pcp070_odBoxOk 3
      ⟨5099, 5115, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_7 :
    pcp070_odBoxOk 3
      ⟨5115, 5131, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_8 :
    pcp070_odBoxOk 3
      ⟨5131, 5147, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_9 :
    pcp070_odBoxOk 3
      ⟨5147, 5179, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_10 :
    pcp070_odBoxOk 3
      ⟨5179, 5211, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_11 :
    pcp070_odBoxOk 3
      ⟨5211, 5243, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_12 :
    pcp070_odBoxOk 3
      ⟨5243, 5275, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_13 :
    pcp070_odBoxOk 3
      ⟨5275, 5307, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_14 :
    pcp070_odBoxOk 3
      ⟨5307, 5339, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_15 :
    pcp070_odBoxOk 3
      ⟨5339, 5371, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_16 :
    pcp070_odBoxOk 3
      ⟨5371, 5403, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_17 :
    pcp070_odBoxOk 3
      ⟨5403, 5435, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_18 :
    pcp070_odBoxOk 3
      ⟨5435, 5467, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_19 :
    pcp070_odBoxOk 3
      ⟨5467, 5499, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_20 :
    pcp070_odBoxOk 3
      ⟨5499, 5531, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_21 :
    pcp070_odBoxOk 3
      ⟨5531, 5563, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_22 :
    pcp070_odBoxOk 3
      ⟨5563, 5595, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_23 :
    pcp070_odBoxOk 3
      ⟨5595, 5627, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_24 :
    pcp070_odBoxOk 3
      ⟨5627, 5659, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_25 :
    pcp070_odBoxOk 3
      ⟨5659, 5691, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_26 :
    pcp070_odBoxOk 3
      ⟨5691, 5723, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_27 :
    pcp070_odBoxOk 3
      ⟨5723, 5755, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_28 :
    pcp070_odBoxOk 3
      ⟨5755, 5787, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_29 :
    pcp070_odBoxOk 3
      ⟨5787, 5851, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_30 :
    pcp070_odBoxOk 3
      ⟨5851, 5915, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_31 :
    pcp070_odBoxOk 3
      ⟨5915, 5979, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_32 :
    pcp070_odBoxOk 3
      ⟨5979, 6043, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_33 :
    pcp070_odBoxOk 3
      ⟨6043, 6107, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_34 :
    pcp070_odBoxOk 3
      ⟨6107, 6171, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_35 :
    pcp070_odBoxOk 3
      ⟨6171, 6235, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_36 :
    pcp070_odBoxOk 3
      ⟨6235, 6299, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_37 :
    pcp070_odBoxOk 3
      ⟨6299, 6363, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_38 :
    pcp070_odBoxOk 3
      ⟨6363, 6427, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_39 :
    pcp070_odBoxOk 3
      ⟨6427, 6491, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_40 :
    pcp070_odBoxOk 3
      ⟨6491, 6555, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_41 :
    pcp070_odBoxOk 3
      ⟨6555, 6619, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_42 :
    pcp070_odBoxOk 3
      ⟨6619, 6683, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_43 :
    pcp070_odBoxOk 3
      ⟨6683, 6747, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_44 :
    pcp070_odBoxOk 3
      ⟨6747, 6811, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_45 :
    pcp070_odBoxOk 3
      ⟨6811, 6875, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_46 :
    pcp070_odBoxOk 3
      ⟨6875, 6939, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_47 :
    pcp070_odBoxOk 3
      ⟨6939, 7003, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_48 :
    pcp070_odBoxOk 3
      ⟨7003, 7067, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_49 :
    pcp070_odBoxOk 3
      ⟨7067, 7131, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_50 :
    pcp070_odBoxOk 3
      ⟨7131, 7195, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_51 :
    pcp070_odBoxOk 3
      ⟨7195, 7259, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_52 :
    pcp070_odBoxOk 3
      ⟨7259, 7323, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_53 :
    pcp070_odBoxOk 3
      ⟨7323, 7387, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_54 :
    pcp070_odBoxOk 3
      ⟨7387, 7451, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_55 :
    pcp070_odBoxOk 3
      ⟨7451, 7515, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_56 :
    pcp070_odBoxOk 3
      ⟨7515, 7579, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_57 :
    pcp070_odBoxOk 3
      ⟨7579, 7643, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_58 :
    pcp070_odBoxOk 3
      ⟨7643, 7707, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_59 :
    pcp070_odBoxOk 3
      ⟨7707, 7771, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_60 :
    pcp070_odBoxOk 3
      ⟨7771, 7835, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_61 :
    pcp070_odBoxOk 3
      ⟨7835, 7899, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_62 :
    pcp070_odBoxOk 3
      ⟨7899, 7963, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_63 :
    pcp070_odBoxOk 3
      ⟨7963, 8027, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_64 :
    pcp070_odBoxOk 3
      ⟨8027, 8091, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_65 :
    pcp070_odBoxOk 3
      ⟨8091, 8155, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_66 :
    pcp070_odBoxOk 3
      ⟨8155, 8219, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_67 :
    pcp070_odBoxOk 3
      ⟨8219, 8283, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_68 :
    pcp070_odBoxOk 3
      ⟨8283, 8347, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_69 :
    pcp070_odBoxOk 3
      ⟨8347, 8411, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_70 :
    pcp070_odBoxOk 3
      ⟨8411, 8539, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_71 :
    pcp070_odBoxOk 3
      ⟨8539, 8667, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_72 :
    pcp070_odBoxOk 3
      ⟨8667, 8795, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_73 :
    pcp070_odBoxOk 3
      ⟨8795, 8923, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_74 :
    pcp070_odBoxOk 3
      ⟨8923, 9051, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_75 :
    pcp070_odBoxOk 3
      ⟨9051, 9179, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_76 :
    pcp070_odBoxOk 3
      ⟨9179, 9307, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_77 :
    pcp070_odBoxOk 3
      ⟨9307, 9435, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_78 :
    pcp070_odBoxOk 3
      ⟨9435, 9563, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_79 :
    pcp070_odBoxOk 3
      ⟨9563, 9691, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_80 :
    pcp070_odBoxOk 3
      ⟨9691, 9819, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_81 :
    pcp070_odBoxOk 3
      ⟨9819, 9947, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_82 :
    pcp070_odBoxOk 3
      ⟨9947, 10075, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_83 :
    pcp070_odBoxOk 3
      ⟨10075, 10203, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_84 :
    pcp070_odBoxOk 3
      ⟨10203, 10331, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_85 :
    pcp070_odBoxOk 3
      ⟨10331, 10459, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_86 :
    pcp070_odBoxOk 3
      ⟨10459, 10587, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_87 :
    pcp070_odBoxOk 3
      ⟨10587, 10843, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_88 :
    pcp070_odBoxOk 3
      ⟨10843, 11099, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_89 :
    pcp070_odBoxOk 3
      ⟨11099, 11355, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_90 :
    pcp070_odBoxOk 3
      ⟨11355, 11611, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_91 :
    pcp070_odBoxOk 3
      ⟨11611, 11867, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_92 :
    pcp070_odBoxOk 3
      ⟨11867, 12123, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_93 :
    pcp070_odBoxOk 3
      ⟨12123, 12379, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_94 :
    pcp070_odBoxOk 3
      ⟨12379, 12635, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_95 :
    pcp070_odBoxOk 3
      ⟨12635, 12891, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_96 :
    pcp070_odBoxOk 3
      ⟨12891, 13147, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_97 :
    pcp070_odBoxOk 3
      ⟨13147, 13403, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_98 :
    pcp070_odBoxOk 3
      ⟨13403, 13659, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_99 :
    pcp070_odBoxOk 3
      ⟨13659, 13915, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_100 :
    pcp070_odBoxOk 3
      ⟨13915, 14171, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_101 :
    pcp070_odBoxOk 3
      ⟨14171, 14683, 1024, 35, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_102 :
    pcp070_odBoxOk 3
      ⟨14683, 15195, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_103 :
    pcp070_odBoxOk 3
      ⟨15195, 15707, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_104 :
    pcp070_odBoxOk 3
      ⟨15707, 16219, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_105 :
    pcp070_odBoxOk 3
      ⟨16219, 16731, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_106 :
    pcp070_odBoxOk 3
      ⟨16731, 17243, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_107 :
    pcp070_odBoxOk 3
      ⟨17243, 17755, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_108 :
    pcp070_odBoxOk 3
      ⟨17755, 18267, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_109 :
    pcp070_odBoxOk 3
      ⟨18267, 18779, 1024, 31, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_110 :
    pcp070_odBoxOk 3
      ⟨18779, 19291, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_111 :
    pcp070_odBoxOk 3
      ⟨19291, 19803, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_112 :
    pcp070_odBoxOk 3
      ⟨19803, 20315, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_113 :
    pcp070_odBoxOk 3
      ⟨20315, 20827, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_114 :
    pcp070_odBoxOk 3
      ⟨20827, 21339, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_115 :
    pcp070_odBoxOk 3
      ⟨21339, 22363, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_116 :
    pcp070_odBoxOk 3
      ⟨22363, 23387, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_117 :
    pcp070_odBoxOk 3
      ⟨23387, 24411, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_118 :
    pcp070_odBoxOk 3
      ⟨24411, 25435, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_119 :
    pcp070_odBoxOk 3
      ⟨25435, 26459, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_120 :
    pcp070_odBoxOk 3
      ⟨26459, 27483, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_121 :
    pcp070_odBoxOk 3
      ⟨27483, 28507, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_122 :
    pcp070_odBoxOk 3
      ⟨28507, 29531, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_123 :
    pcp070_odBoxOk 3
      ⟨29531, 30555, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_124 :
    pcp070_odBoxOk 3
      ⟨30555, 31579, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_125 :
    pcp070_odBoxOk 3
      ⟨31579, 32603, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_126 :
    pcp070_odBoxOk 3
      ⟨32603, 33627, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_127 :
    pcp070_odBoxOk 3
      ⟨33627, 34651, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_128 :
    pcp070_odBoxOk 3
      ⟨34651, 36699, 1024, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_129 :
    pcp070_odBoxOk 3
      ⟨36699, 38747, 1024, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_130 :
    pcp070_odBoxOk 3
      ⟨38747, 40795, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_131 :
    pcp070_odBoxOk 3
      ⟨40795, 42843, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_132 :
    pcp070_odBoxOk 3
      ⟨42843, 44891, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_133 :
    pcp070_odBoxOk 3
      ⟨44891, 46939, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp070_od3_s1_134 :
    pcp070_odBoxOk 3
      ⟨46939, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp070_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨5037, 5039, 1024, 50, 14, 1, false⟩, ⟨5039, 5043, 1024, 50, 14, 1, false⟩,
   ⟨5043, 5051, 1024, 44, 14, 1, false⟩, ⟨5051, 5067, 1024, 44, 15, 1, false⟩,
   ⟨5067, 5083, 1024, 44, 14, 1, false⟩, ⟨5083, 5099, 1024, 44, 13, 1, false⟩,
   ⟨5099, 5115, 1024, 44, 12, 1, false⟩, ⟨5115, 5131, 1024, 44, 12, 1, false⟩,
   ⟨5131, 5147, 1024, 43, 12, 1, false⟩, ⟨5147, 5179, 1024, 43, 14, 1, false⟩,
   ⟨5179, 5211, 1024, 43, 13, 1, false⟩, ⟨5211, 5243, 1024, 43, 12, 1, false⟩,
   ⟨5243, 5275, 1024, 43, 12, 1, false⟩, ⟨5275, 5307, 1024, 43, 12, 1, false⟩,
   ⟨5307, 5339, 1024, 43, 11, 1, false⟩, ⟨5339, 5371, 1024, 43, 11, 1, false⟩,
   ⟨5371, 5403, 1024, 43, 11, 1, false⟩, ⟨5403, 5435, 1024, 43, 11, 1, false⟩,
   ⟨5435, 5467, 1024, 43, 11, 1, false⟩, ⟨5467, 5499, 1024, 43, 11, 1, false⟩,
   ⟨5499, 5531, 1024, 43, 11, 1, false⟩, ⟨5531, 5563, 1024, 43, 10, 1, false⟩,
   ⟨5563, 5595, 1024, 43, 10, 1, false⟩, ⟨5595, 5627, 1024, 43, 10, 1, false⟩,
   ⟨5627, 5659, 1024, 43, 10, 1, false⟩, ⟨5659, 5691, 1024, 43, 10, 1, false⟩,
   ⟨5691, 5723, 1024, 43, 10, 1, false⟩, ⟨5723, 5755, 1024, 43, 10, 1, false⟩,
   ⟨5755, 5787, 1024, 43, 10, 1, false⟩, ⟨5787, 5851, 1024, 43, 13, 1, false⟩,
   ⟨5851, 5915, 1024, 43, 12, 1, false⟩, ⟨5915, 5979, 1024, 43, 12, 1, false⟩,
   ⟨5979, 6043, 1024, 43, 12, 1, false⟩, ⟨6043, 6107, 1024, 43, 11, 1, false⟩,
   ⟨6107, 6171, 1024, 43, 11, 1, false⟩, ⟨6171, 6235, 1024, 42, 11, 1, false⟩,
   ⟨6235, 6299, 1024, 42, 11, 1, false⟩, ⟨6299, 6363, 1024, 42, 11, 1, false⟩,
   ⟨6363, 6427, 1024, 42, 11, 1, false⟩, ⟨6427, 6491, 1024, 42, 11, 1, false⟩,
   ⟨6491, 6555, 1024, 42, 11, 1, false⟩, ⟨6555, 6619, 1024, 42, 11, 1, false⟩,
   ⟨6619, 6683, 1024, 42, 10, 1, false⟩, ⟨6683, 6747, 1024, 42, 10, 1, false⟩,
   ⟨6747, 6811, 1024, 42, 10, 1, false⟩, ⟨6811, 6875, 1024, 42, 10, 1, false⟩,
   ⟨6875, 6939, 1024, 42, 10, 1, false⟩, ⟨6939, 7003, 1024, 42, 10, 1, false⟩,
   ⟨7003, 7067, 1024, 42, 10, 1, false⟩, ⟨7067, 7131, 1024, 42, 10, 1, false⟩,
   ⟨7131, 7195, 1024, 42, 10, 1, false⟩, ⟨7195, 7259, 1024, 41, 10, 1, false⟩,
   ⟨7259, 7323, 1024, 41, 9, 1, false⟩, ⟨7323, 7387, 1024, 41, 9, 1, false⟩,
   ⟨7387, 7451, 1024, 41, 9, 1, false⟩, ⟨7451, 7515, 1024, 41, 9, 1, false⟩,
   ⟨7515, 7579, 1024, 41, 9, 1, false⟩, ⟨7579, 7643, 1024, 41, 9, 1, false⟩,
   ⟨7643, 7707, 1024, 41, 9, 1, false⟩, ⟨7707, 7771, 1024, 41, 9, 1, false⟩]
def pcp070_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨7771, 7835, 1024, 41, 9, 1, false⟩, ⟨7835, 7899, 1024, 41, 8, 1, false⟩,
   ⟨7899, 7963, 1024, 41, 8, 1, false⟩, ⟨7963, 8027, 1024, 41, 8, 1, false⟩,
   ⟨8027, 8091, 1024, 41, 8, 1, false⟩, ⟨8091, 8155, 1024, 41, 8, 1, false⟩,
   ⟨8155, 8219, 1024, 41, 8, 1, false⟩, ⟨8219, 8283, 1024, 40, 8, 1, false⟩,
   ⟨8283, 8347, 1024, 40, 8, 1, false⟩, ⟨8347, 8411, 1024, 40, 7, 1, false⟩,
   ⟨8411, 8539, 1024, 40, 10, 1, false⟩, ⟨8539, 8667, 1024, 40, 9, 1, false⟩,
   ⟨8667, 8795, 1024, 40, 9, 1, false⟩, ⟨8795, 8923, 1024, 40, 8, 1, false⟩,
   ⟨8923, 9051, 1024, 40, 8, 1, false⟩, ⟨9051, 9179, 1024, 40, 8, 1, false⟩,
   ⟨9179, 9307, 1024, 40, 7, 1, false⟩, ⟨9307, 9435, 1024, 39, 7, 1, false⟩,
   ⟨9435, 9563, 1024, 39, 7, 1, false⟩, ⟨9563, 9691, 1024, 39, 7, 1, false⟩,
   ⟨9691, 9819, 1024, 39, 7, 1, false⟩, ⟨9819, 9947, 1024, 39, 7, 1, false⟩,
   ⟨9947, 10075, 1024, 39, 7, 1, false⟩, ⟨10075, 10203, 1024, 39, 6, 1, false⟩,
   ⟨10203, 10331, 1024, 39, 6, 1, false⟩, ⟨10331, 10459, 1024, 38, 6, 1, false⟩,
   ⟨10459, 10587, 1024, 38, 6, 1, false⟩, ⟨10587, 10843, 1024, 38, 9, 1, false⟩,
   ⟨10843, 11099, 1024, 38, 7, 1, false⟩, ⟨11099, 11355, 1024, 38, 7, 1, false⟩,
   ⟨11355, 11611, 1024, 37, 7, 1, false⟩, ⟨11611, 11867, 1024, 37, 6, 1, false⟩,
   ⟨11867, 12123, 1024, 37, 6, 1, false⟩, ⟨12123, 12379, 1024, 37, 6, 1, false⟩,
   ⟨12379, 12635, 1024, 36, 6, 1, false⟩, ⟨12635, 12891, 1024, 36, 5, 1, false⟩,
   ⟨12891, 13147, 1024, 36, 5, 1, false⟩, ⟨13147, 13403, 1024, 36, 5, 1, false⟩,
   ⟨13403, 13659, 1024, 35, 5, 1, false⟩, ⟨13659, 13915, 1024, 35, 5, 1, false⟩,
   ⟨13915, 14171, 1024, 35, 5, 1, false⟩, ⟨14171, 14683, 1024, 35, 9, 1, false⟩,
   ⟨14683, 15195, 1024, 34, 7, 1, false⟩, ⟨15195, 15707, 1024, 34, 6, 1, false⟩,
   ⟨15707, 16219, 1024, 33, 6, 1, false⟩, ⟨16219, 16731, 1024, 33, 5, 1, false⟩,
   ⟨16731, 17243, 1024, 32, 5, 1, false⟩, ⟨17243, 17755, 1024, 32, 5, 1, false⟩,
   ⟨17755, 18267, 1024, 31, 5, 1, false⟩, ⟨18267, 18779, 1024, 31, 7, 0, false⟩,
   ⟨18779, 19291, 1024, 30, 6, 0, false⟩, ⟨19291, 19803, 1024, 30, 5, 0, false⟩,
   ⟨19803, 20315, 1024, 29, 5, 0, false⟩, ⟨20315, 20827, 1024, 29, 5, 0, false⟩,
   ⟨20827, 21339, 1024, 28, 5, 0, false⟩, ⟨21339, 22363, 1024, 28, 6, 1, false⟩,
   ⟨22363, 23387, 1024, 27, 6, 1, false⟩, ⟨23387, 24411, 1024, 26, 6, 0, false⟩,
   ⟨24411, 25435, 1024, 25, 5, 0, false⟩, ⟨25435, 26459, 1024, 24, 5, 0, false⟩]
def pcp070_od3_s1_boxes_c2 : List OddFastBox :=
  [⟨26459, 27483, 1024, 23, 5, 0, false⟩, ⟨27483, 28507, 1024, 22, 5, 0, false⟩,
   ⟨28507, 29531, 1024, 21, 4, 0, false⟩, ⟨29531, 30555, 1024, 20, 4, 0, false⟩,
   ⟨30555, 31579, 1024, 19, 4, 0, false⟩, ⟨31579, 32603, 1024, 18, 4, 0, false⟩,
   ⟨32603, 33627, 1024, 17, 4, 0, false⟩, ⟨33627, 34651, 1024, 16, 4, 0, false⟩,
   ⟨34651, 36699, 1024, 15, 6, 1, false⟩, ⟨36699, 38747, 1024, 13, 6, 0, false⟩,
   ⟨38747, 40795, 1024, 11, 5, 0, false⟩, ⟨40795, 42843, 1024, 9, 5, 0, false⟩,
   ⟨42843, 44891, 1024, 7, 5, 0, false⟩, ⟨44891, 46939, 1024, 5, 4, 0, false⟩,
   ⟨46939, 49152, 1024, 3, 3, 0, false⟩]
def pcp070_od3_s1_boxes : List OddFastBox :=
  pcp070_od3_s1_boxes_c0 ++ pcp070_od3_s1_boxes_c1 ++ pcp070_od3_s1_boxes_c2
private theorem pcp070_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp070_pPos pcp070_pNeg pcp070_pPosCol pcp070_pNegCol
      2585 2592 6345 6375 5000 3 48 1 49152 1024
      7771 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp070_pPos pcp070_pNeg pcp070_pPosCol pcp070_pNegCol
      2585 2592 6345 6375 5000 3 48 1 49152 1024
      5037 1024 (pcp070_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_59 <|
  hr
private theorem pcp070_od3_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp070_pPos pcp070_pNeg pcp070_pPosCol pcp070_pNegCol
      2585 2592 6345 6375 5000 3 48 1 49152 1024
      26459 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp070_pPos pcp070_pNeg pcp070_pPosCol pcp070_pNegCol
      2585 2592 6345 6375 5000 3 48 1 49152 1024
      7771 1024 (pcp070_od3_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_119 <|
  hr
private theorem pcp070_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp070_pPos pcp070_pNeg pcp070_pPosCol pcp070_pNegCol
      2585 2592 6345 6375 5000 3 48 1 49152 1024
      26459 1024 pcp070_od3_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od3_s1_134 <|
  checkOddSegFast_nil (by decide)
theorem pcp070_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp070_pPos pcp070_pNeg pcp070_pPosCol pcp070_pNegCol
      2585 2592 6345 6375 5000 3 48 1 49152 1024
      5037 1024 pcp070_od3_s1_boxes = true :=
  pcp070_od3_s1_ok_s0 <|
  pcp070_od3_s1_ok_s1 <|
  pcp070_od3_s1_ok_last

theorem pcp070_od3_s1 :
    OnRect 2585 2592 6345 6375 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp070_alpha 48 1 3
        5037 1024 49152 1024) :=
  pcp070_oddSeg 3 5037 1024 (by decide) 49152 1024 (by decide)
    pcp070_od3_s1_boxes rfl pcp070_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
