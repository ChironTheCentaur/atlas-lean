/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP041Core

/-!
# Parent Odd Continuum Chunk 3 for `[64/125,4111/8000]x[133/100,267/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp041_od3_s0_0 :
    pcp041_odBoxOk 3
      ⟨64, 65, 16, 44, 14, 5, true⟩ = true := by
  decide +kernel
theorem pcp041_od3_s0_1 :
    pcp041_odBoxOk 3
      ⟨130, 131, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od3_s0_2 :
    pcp041_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od3_s0_3 :
    pcp041_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od3_s0_4 :
    pcp041_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od3_s0_5 :
    pcp041_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od3_s0_6 :
    pcp041_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od3_s0_7 :
    pcp041_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od3_s0_8 :
    pcp041_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od3_s0_9 :
    pcp041_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od3_s0_10 :
    pcp041_odBoxOk 3
      ⟨139, 140, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od3_s0_11 :
    pcp041_odBoxOk 3
      ⟨140, 141, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od3_s0_12 :
    pcp041_odBoxOk 3
      ⟨141, 142, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od3_s0_13 :
    pcp041_odBoxOk 3
      ⟨142, 143, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od3_s0_14 :
    pcp041_odBoxOk 3
      ⟨143, 144, 32, 44, 15, 5, true⟩ = true := by
  decide +kernel
theorem pcp041_od3_s0_15 :
    pcp041_odBoxOk 3
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s0_16 :
    pcp041_odBoxOk 3
      ⟨289, 290, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s0_17 :
    pcp041_odBoxOk 3
      ⟨290, 291, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s0_18 :
    pcp041_odBoxOk 3
      ⟨291, 292, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s0_19 :
    pcp041_odBoxOk 3
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s0_20 :
    pcp041_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s0_21 :
    pcp041_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s0_22 :
    pcp041_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s0_23 :
    pcp041_odBoxOk 3
      ⟨588, 589, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s0_24 :
    pcp041_odBoxOk 3
      ⟨1178, 1179, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s0_25 :
    pcp041_odBoxOk 3
      ⟨1179, 1180, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s0_26 :
    pcp041_odBoxOk 3
      ⟨1180, 1181, 256, 50, 18, 2, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s0_27 :
    pcp041_odBoxOk 3
      ⟨4724, 4725, 1024, 50, 17, 2, false⟩ = true := by
  decide +kernel
def pcp041_od3_s0_boxes : List OddFastBox :=
  [⟨64, 65, 16, 44, 14, 5, true⟩, ⟨130, 131, 32, 44, 11, 1, true⟩,
   ⟨131, 132, 32, 44, 12, 1, true⟩, ⟨132, 133, 32, 44, 12, 1, true⟩,
   ⟨133, 134, 32, 44, 12, 1, true⟩, ⟨134, 135, 32, 44, 12, 1, true⟩,
   ⟨135, 136, 32, 44, 12, 1, true⟩, ⟨136, 137, 32, 44, 12, 1, true⟩,
   ⟨137, 138, 32, 44, 12, 1, true⟩, ⟨138, 139, 32, 44, 12, 1, true⟩,
   ⟨139, 140, 32, 44, 13, 1, true⟩, ⟨140, 141, 32, 44, 13, 1, true⟩,
   ⟨141, 142, 32, 44, 14, 1, true⟩, ⟨142, 143, 32, 44, 15, 1, true⟩,
   ⟨143, 144, 32, 44, 15, 5, true⟩, ⟨288, 289, 64, 44, 13, 1, false⟩,
   ⟨289, 290, 64, 44, 14, 1, false⟩, ⟨290, 291, 64, 44, 14, 1, false⟩,
   ⟨291, 292, 64, 44, 14, 1, false⟩, ⟨584, 585, 128, 44, 13, 1, false⟩,
   ⟨585, 586, 128, 44, 14, 1, false⟩, ⟨586, 587, 128, 44, 14, 1, false⟩,
   ⟨587, 588, 128, 44, 14, 1, false⟩, ⟨588, 589, 128, 44, 15, 1, false⟩,
   ⟨1178, 1179, 256, 50, 15, 1, false⟩, ⟨1179, 1180, 256, 50, 15, 1, false⟩,
   ⟨1180, 1181, 256, 50, 18, 2, false⟩, ⟨4724, 4725, 1024, 50, 17, 2, false⟩]
theorem pcp041_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp041_pPos pcp041_pNeg pcp041_pPosCol pcp041_pNegCol
      4096 4111 10640 10680 8000 3 48 1 4725 1024 64 16 pcp041_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s0_27 <|
  checkOddSegFast_nil (by decide)

theorem pcp041_od3_s0 :
    OnRect 4096 4111 10640 10680 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp041_alpha 48 1 3
        64 16 4725 1024) :=
  pcp041_oddSeg 3 64 16 (by decide) 4725 1024 (by decide)
    pcp041_od3_s0_boxes rfl pcp041_od3_s0_ok

theorem pcp041_od3_s1_0 :
    pcp041_odBoxOk 3
      ⟨5301, 5303, 1024, 49, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_1 :
    pcp041_odBoxOk 3
      ⟨5303, 5307, 1024, 49, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_2 :
    pcp041_odBoxOk 3
      ⟨5307, 5315, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_3 :
    pcp041_odBoxOk 3
      ⟨5315, 5331, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_4 :
    pcp041_odBoxOk 3
      ⟨5331, 5347, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_5 :
    pcp041_odBoxOk 3
      ⟨5347, 5379, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_6 :
    pcp041_odBoxOk 3
      ⟨5379, 5411, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_7 :
    pcp041_odBoxOk 3
      ⟨5411, 5443, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_8 :
    pcp041_odBoxOk 3
      ⟨5443, 5475, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_9 :
    pcp041_odBoxOk 3
      ⟨5475, 5507, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_10 :
    pcp041_odBoxOk 3
      ⟨5507, 5571, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_11 :
    pcp041_odBoxOk 3
      ⟨5571, 5635, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_12 :
    pcp041_odBoxOk 3
      ⟨5635, 5699, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_13 :
    pcp041_odBoxOk 3
      ⟨5699, 5763, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_14 :
    pcp041_odBoxOk 3
      ⟨5763, 5827, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_15 :
    pcp041_odBoxOk 3
      ⟨5827, 5891, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_16 :
    pcp041_odBoxOk 3
      ⟨5891, 5955, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_17 :
    pcp041_odBoxOk 3
      ⟨5955, 6019, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_18 :
    pcp041_odBoxOk 3
      ⟨6019, 6147, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_19 :
    pcp041_odBoxOk 3
      ⟨6147, 6275, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_20 :
    pcp041_odBoxOk 3
      ⟨6275, 6403, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_21 :
    pcp041_odBoxOk 3
      ⟨6403, 6531, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_22 :
    pcp041_odBoxOk 3
      ⟨6531, 6659, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_23 :
    pcp041_odBoxOk 3
      ⟨6659, 6787, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_24 :
    pcp041_odBoxOk 3
      ⟨6787, 6915, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_25 :
    pcp041_odBoxOk 3
      ⟨6915, 7043, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_26 :
    pcp041_odBoxOk 3
      ⟨7043, 7171, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_27 :
    pcp041_odBoxOk 3
      ⟨7171, 7299, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_28 :
    pcp041_odBoxOk 3
      ⟨7299, 7555, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_29 :
    pcp041_odBoxOk 3
      ⟨7555, 7811, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_30 :
    pcp041_odBoxOk 3
      ⟨7811, 8067, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_31 :
    pcp041_odBoxOk 3
      ⟨8067, 8323, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_32 :
    pcp041_odBoxOk 3
      ⟨8323, 8579, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_33 :
    pcp041_odBoxOk 3
      ⟨8579, 8835, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_34 :
    pcp041_odBoxOk 3
      ⟨8835, 9091, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_35 :
    pcp041_odBoxOk 3
      ⟨9091, 9347, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_36 :
    pcp041_odBoxOk 3
      ⟨9347, 9603, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_37 :
    pcp041_odBoxOk 3
      ⟨9603, 9859, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_38 :
    pcp041_odBoxOk 3
      ⟨9859, 10115, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_39 :
    pcp041_odBoxOk 3
      ⟨10115, 10371, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_40 :
    pcp041_odBoxOk 3
      ⟨10371, 10627, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_41 :
    pcp041_odBoxOk 3
      ⟨10627, 10883, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_42 :
    pcp041_odBoxOk 3
      ⟨10883, 11139, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_43 :
    pcp041_odBoxOk 3
      ⟨11139, 11395, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_44 :
    pcp041_odBoxOk 3
      ⟨11395, 11907, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_45 :
    pcp041_odBoxOk 3
      ⟨11907, 12419, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_46 :
    pcp041_odBoxOk 3
      ⟨12419, 12931, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_47 :
    pcp041_odBoxOk 3
      ⟨12931, 13443, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_48 :
    pcp041_odBoxOk 3
      ⟨13443, 13955, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_49 :
    pcp041_odBoxOk 3
      ⟨13955, 14467, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_50 :
    pcp041_odBoxOk 3
      ⟨14467, 14979, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_51 :
    pcp041_odBoxOk 3
      ⟨14979, 15491, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_52 :
    pcp041_odBoxOk 3
      ⟨15491, 16003, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_53 :
    pcp041_odBoxOk 3
      ⟨16003, 16515, 1024, 33, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_54 :
    pcp041_odBoxOk 3
      ⟨16515, 17027, 1024, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_55 :
    pcp041_odBoxOk 3
      ⟨17027, 17539, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_56 :
    pcp041_odBoxOk 3
      ⟨17539, 18051, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_57 :
    pcp041_odBoxOk 3
      ⟨18051, 18563, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_58 :
    pcp041_odBoxOk 3
      ⟨18563, 19075, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_59 :
    pcp041_odBoxOk 3
      ⟨19075, 19587, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_60 :
    pcp041_odBoxOk 3
      ⟨19587, 20611, 1024, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_61 :
    pcp041_odBoxOk 3
      ⟨20611, 21635, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_62 :
    pcp041_odBoxOk 3
      ⟨21635, 22659, 1024, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_63 :
    pcp041_odBoxOk 3
      ⟨22659, 23683, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_64 :
    pcp041_odBoxOk 3
      ⟨23683, 24707, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_65 :
    pcp041_odBoxOk 3
      ⟨24707, 25731, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_66 :
    pcp041_odBoxOk 3
      ⟨25731, 26755, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_67 :
    pcp041_odBoxOk 3
      ⟨26755, 27779, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_68 :
    pcp041_odBoxOk 3
      ⟨27779, 28803, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_69 :
    pcp041_odBoxOk 3
      ⟨28803, 29827, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_70 :
    pcp041_odBoxOk 3
      ⟨29827, 30851, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_71 :
    pcp041_odBoxOk 3
      ⟨30851, 31875, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_72 :
    pcp041_odBoxOk 3
      ⟨31875, 32899, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_73 :
    pcp041_odBoxOk 3
      ⟨32899, 34947, 1024, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_74 :
    pcp041_odBoxOk 3
      ⟨34947, 36995, 1024, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_75 :
    pcp041_odBoxOk 3
      ⟨36995, 39043, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_76 :
    pcp041_odBoxOk 3
      ⟨39043, 41091, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_77 :
    pcp041_odBoxOk 3
      ⟨41091, 43139, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_78 :
    pcp041_odBoxOk 3
      ⟨43139, 45187, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_79 :
    pcp041_odBoxOk 3
      ⟨90374, 94339, 2048, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od3_s1_80 :
    pcp041_odBoxOk 3
      ⟨94339, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp041_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨5301, 5303, 1024, 49, 13, 1, false⟩, ⟨5303, 5307, 1024, 49, 13, 1, false⟩,
   ⟨5307, 5315, 1024, 43, 13, 1, false⟩, ⟨5315, 5331, 1024, 43, 13, 1, false⟩,
   ⟨5331, 5347, 1024, 43, 12, 1, false⟩, ⟨5347, 5379, 1024, 43, 13, 1, false⟩,
   ⟨5379, 5411, 1024, 43, 12, 1, false⟩, ⟨5411, 5443, 1024, 43, 11, 1, false⟩,
   ⟨5443, 5475, 1024, 43, 11, 1, false⟩, ⟨5475, 5507, 1024, 43, 10, 1, false⟩,
   ⟨5507, 5571, 1024, 43, 14, 1, false⟩, ⟨5571, 5635, 1024, 43, 11, 1, false⟩,
   ⟨5635, 5699, 1024, 43, 10, 1, false⟩, ⟨5699, 5763, 1024, 43, 10, 1, false⟩,
   ⟨5763, 5827, 1024, 43, 9, 1, false⟩, ⟨5827, 5891, 1024, 43, 9, 1, false⟩,
   ⟨5891, 5955, 1024, 43, 8, 1, false⟩, ⟨5955, 6019, 1024, 43, 8, 1, false⟩,
   ⟨6019, 6147, 1024, 43, 11, 1, false⟩, ⟨6147, 6275, 1024, 42, 9, 1, false⟩,
   ⟨6275, 6403, 1024, 42, 9, 1, false⟩, ⟨6403, 6531, 1024, 42, 8, 1, false⟩,
   ⟨6531, 6659, 1024, 42, 8, 1, false⟩, ⟨6659, 6787, 1024, 42, 7, 1, false⟩,
   ⟨6787, 6915, 1024, 42, 7, 1, false⟩, ⟨6915, 7043, 1024, 42, 7, 1, false⟩,
   ⟨7043, 7171, 1024, 42, 7, 1, false⟩, ⟨7171, 7299, 1024, 41, 7, 1, false⟩,
   ⟨7299, 7555, 1024, 41, 9, 1, false⟩, ⟨7555, 7811, 1024, 41, 8, 1, false⟩,
   ⟨7811, 8067, 1024, 41, 7, 1, false⟩, ⟨8067, 8323, 1024, 41, 7, 1, false⟩,
   ⟨8323, 8579, 1024, 40, 7, 1, false⟩, ⟨8579, 8835, 1024, 40, 6, 1, false⟩,
   ⟨8835, 9091, 1024, 40, 6, 1, false⟩, ⟨9091, 9347, 1024, 40, 6, 1, false⟩,
   ⟨9347, 9603, 1024, 39, 6, 1, false⟩, ⟨9603, 9859, 1024, 39, 6, 1, false⟩,
   ⟨9859, 10115, 1024, 39, 6, 1, false⟩, ⟨10115, 10371, 1024, 39, 5, 1, false⟩,
   ⟨10371, 10627, 1024, 38, 5, 1, false⟩, ⟨10627, 10883, 1024, 38, 5, 1, false⟩,
   ⟨10883, 11139, 1024, 38, 5, 1, false⟩, ⟨11139, 11395, 1024, 38, 5, 1, false⟩,
   ⟨11395, 11907, 1024, 37, 8, 1, false⟩, ⟨11907, 12419, 1024, 37, 7, 1, false⟩,
   ⟨12419, 12931, 1024, 36, 6, 1, false⟩, ⟨12931, 13443, 1024, 36, 6, 1, false⟩,
   ⟨13443, 13955, 1024, 35, 6, 1, false⟩, ⟨13955, 14467, 1024, 35, 6, 1, false⟩,
   ⟨14467, 14979, 1024, 34, 5, 1, false⟩, ⟨14979, 15491, 1024, 34, 5, 1, false⟩,
   ⟨15491, 16003, 1024, 33, 5, 1, false⟩, ⟨16003, 16515, 1024, 33, 7, 0, false⟩,
   ⟨16515, 17027, 1024, 32, 6, 0, false⟩, ⟨17027, 17539, 1024, 32, 5, 0, false⟩,
   ⟨17539, 18051, 1024, 31, 5, 0, false⟩, ⟨18051, 18563, 1024, 31, 5, 0, false⟩,
   ⟨18563, 19075, 1024, 30, 5, 0, false⟩, ⟨19075, 19587, 1024, 30, 5, 0, false⟩]
def pcp041_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨19587, 20611, 1024, 29, 7, 1, false⟩, ⟨20611, 21635, 1024, 28, 6, 1, false⟩,
   ⟨21635, 22659, 1024, 27, 6, 0, false⟩, ⟨22659, 23683, 1024, 26, 6, 0, false⟩,
   ⟨23683, 24707, 1024, 25, 5, 0, false⟩, ⟨24707, 25731, 1024, 24, 5, 0, false⟩,
   ⟨25731, 26755, 1024, 23, 5, 0, false⟩, ⟨26755, 27779, 1024, 22, 5, 0, false⟩,
   ⟨27779, 28803, 1024, 21, 4, 0, false⟩, ⟨28803, 29827, 1024, 20, 4, 0, false⟩,
   ⟨29827, 30851, 1024, 19, 4, 0, false⟩, ⟨30851, 31875, 1024, 18, 4, 0, false⟩,
   ⟨31875, 32899, 1024, 17, 4, 0, false⟩, ⟨32899, 34947, 1024, 16, 7, 0, false⟩,
   ⟨34947, 36995, 1024, 14, 6, 0, false⟩, ⟨36995, 39043, 1024, 12, 5, 0, false⟩,
   ⟨39043, 41091, 1024, 10, 5, 0, false⟩, ⟨41091, 43139, 1024, 8, 5, 0, false⟩,
   ⟨43139, 45187, 1024, 6, 4, 0, false⟩, ⟨90374, 94339, 2048, 4, 4, 0, false⟩,
   ⟨94339, 98304, 2048, 2, 2, 0, false⟩]
def pcp041_od3_s1_boxes : List OddFastBox :=
  pcp041_od3_s1_boxes_c0 ++ pcp041_od3_s1_boxes_c1
private theorem pcp041_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp041_pPos pcp041_pNeg pcp041_pPosCol pcp041_pNegCol
      4096 4111 10640 10680 8000 3 48 1 98304 2048
      19587 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp041_pPos pcp041_pNeg pcp041_pPosCol pcp041_pNegCol
      4096 4111 10640 10680 8000 3 48 1 98304 2048
      5301 1024 (pcp041_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_59 <|
  hr
private theorem pcp041_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp041_pPos pcp041_pNeg pcp041_pPosCol pcp041_pNegCol
      4096 4111 10640 10680 8000 3 48 1 98304 2048
      19587 1024 pcp041_od3_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od3_s1_80 <|
  checkOddSegFast_nil (by decide)
theorem pcp041_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp041_pPos pcp041_pNeg pcp041_pPosCol pcp041_pNegCol
      4096 4111 10640 10680 8000 3 48 1 98304 2048
      5301 1024 pcp041_od3_s1_boxes = true :=
  pcp041_od3_s1_ok_s0 <|
  pcp041_od3_s1_ok_last

theorem pcp041_od3_s1 :
    OnRect 4096 4111 10640 10680 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp041_alpha 48 1 3
        5301 1024 98304 2048) :=
  pcp041_oddSeg 3 5301 1024 (by decide) 98304 2048 (by decide)
    pcp041_od3_s1_boxes rfl pcp041_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
