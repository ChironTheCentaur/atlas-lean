/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP024Core

/-!
# Parent Odd Continuum Chunk 6 for `[517/1000,5177/10000]x[1397/1000,699/500]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp024_od6_s0_0 :
    pcp024_odBoxOk 6
      ⟨112, 113, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp024_od6_s0_1 :
    pcp024_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp024_od6_s0_2 :
    pcp024_odBoxOk 6
      ⟨57, 58, 8, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp024_od6_s0_3 :
    pcp024_odBoxOk 6
      ⟨58, 59, 8, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp024_od6_s0_4 :
    pcp024_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp024_od6_s0_5 :
    pcp024_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp024_od6_s0_6 :
    pcp024_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s0_7 :
    pcp024_odBoxOk 6
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s0_8 :
    pcp024_odBoxOk 6
      ⟨122, 123, 16, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s0_9 :
    pcp024_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s0_10 :
    pcp024_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s0_11 :
    pcp024_odBoxOk 6
      ⟨248, 249, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s0_12 :
    pcp024_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s0_13 :
    pcp024_odBoxOk 6
      ⟨250, 251, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s0_14 :
    pcp024_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s0_15 :
    pcp024_odBoxOk 6
      ⟨503, 504, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s0_16 :
    pcp024_odBoxOk 6
      ⟨504, 505, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s0_17 :
    pcp024_odBoxOk 6
      ⟨505, 506, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s0_18 :
    pcp024_odBoxOk 6
      ⟨1012, 1013, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s0_19 :
    pcp024_odBoxOk 6
      ⟨1013, 1014, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s0_20 :
    pcp024_odBoxOk 6
      ⟨1014, 1015, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s0_21 :
    pcp024_odBoxOk 6
      ⟨1015, 1016, 128, 41, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s0_22 :
    pcp024_odBoxOk 6
      ⟨2032, 2033, 256, 47, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s0_23 :
    pcp024_odBoxOk 6
      ⟨8132, 8133, 1024, 47, 15, 1, false⟩ = true := by
  decide +kernel
def pcp024_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 10, 1, true⟩, ⟨113, 114, 16, 41, 9, 1, true⟩, ⟨57, 58, 8, 41, 13, 1, true⟩,
   ⟨58, 59, 8, 41, 13, 1, true⟩, ⟨118, 119, 16, 41, 9, 1, true⟩, ⟨119, 120, 16, 41, 9, 1, true⟩,
   ⟨120, 121, 16, 41, 11, 1, false⟩, ⟨121, 122, 16, 41, 11, 1, false⟩,
   ⟨122, 123, 16, 41, 13, 1, false⟩, ⟨246, 247, 32, 41, 10, 1, false⟩,
   ⟨247, 248, 32, 41, 10, 1, false⟩, ⟨248, 249, 32, 41, 10, 1, false⟩,
   ⟨249, 250, 32, 41, 11, 1, false⟩, ⟨250, 251, 32, 41, 12, 1, false⟩,
   ⟨502, 503, 64, 41, 11, 1, false⟩, ⟨503, 504, 64, 41, 11, 1, false⟩,
   ⟨504, 505, 64, 41, 12, 1, false⟩, ⟨505, 506, 64, 41, 13, 1, false⟩,
   ⟨1012, 1013, 128, 41, 12, 1, false⟩, ⟨1013, 1014, 128, 41, 13, 1, false⟩,
   ⟨1014, 1015, 128, 41, 13, 1, false⟩, ⟨1015, 1016, 128, 41, 16, 1, false⟩,
   ⟨2032, 2033, 256, 47, 15, 1, false⟩, ⟨8132, 8133, 1024, 47, 15, 1, false⟩]
theorem pcp024_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 6 48 1 8133 1024 112 16 pcp024_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp024_od6_s0 :
    OnRect 5170 5177 13970 13980 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 6
        112 16 8133 1024) :=
  pcp024_oddSeg 6 112 16 (by decide) 8133 1024 (by decide)
    pcp024_od6_s0_boxes rfl pcp024_od6_s0_ok

theorem pcp024_od6_s1_0 :
    pcp024_odBoxOk 6
      ⟨8165, 8167, 1024, 47, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_1 :
    pcp024_odBoxOk 6
      ⟨8167, 8171, 1024, 47, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_2 :
    pcp024_odBoxOk 6
      ⟨8171, 8179, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_3 :
    pcp024_odBoxOk 6
      ⟨8179, 8195, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_4 :
    pcp024_odBoxOk 6
      ⟨8195, 8211, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_5 :
    pcp024_odBoxOk 6
      ⟨8211, 8227, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_6 :
    pcp024_odBoxOk 6
      ⟨8227, 8259, 1024, 40, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_7 :
    pcp024_odBoxOk 6
      ⟨8259, 8291, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_8 :
    pcp024_odBoxOk 6
      ⟨8291, 8323, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_9 :
    pcp024_odBoxOk 6
      ⟨8323, 8355, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_10 :
    pcp024_odBoxOk 6
      ⟨8355, 8387, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_11 :
    pcp024_odBoxOk 6
      ⟨8387, 8419, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_12 :
    pcp024_odBoxOk 6
      ⟨8419, 8483, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_13 :
    pcp024_odBoxOk 6
      ⟨8483, 8547, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_14 :
    pcp024_odBoxOk 6
      ⟨8547, 8611, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_15 :
    pcp024_odBoxOk 6
      ⟨8611, 8675, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_16 :
    pcp024_odBoxOk 6
      ⟨8675, 8739, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_17 :
    pcp024_odBoxOk 6
      ⟨8739, 8803, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_18 :
    pcp024_odBoxOk 6
      ⟨8803, 8867, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_19 :
    pcp024_odBoxOk 6
      ⟨8867, 8931, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_20 :
    pcp024_odBoxOk 6
      ⟨8931, 8995, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_21 :
    pcp024_odBoxOk 6
      ⟨8995, 9059, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_22 :
    pcp024_odBoxOk 6
      ⟨9059, 9187, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_23 :
    pcp024_odBoxOk 6
      ⟨9187, 9315, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_24 :
    pcp024_odBoxOk 6
      ⟨9315, 9443, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_25 :
    pcp024_odBoxOk 6
      ⟨9443, 9571, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_26 :
    pcp024_odBoxOk 6
      ⟨9571, 9699, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_27 :
    pcp024_odBoxOk 6
      ⟨9699, 9827, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_28 :
    pcp024_odBoxOk 6
      ⟨9827, 9955, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_29 :
    pcp024_odBoxOk 6
      ⟨9955, 10083, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_30 :
    pcp024_odBoxOk 6
      ⟨10083, 10211, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_31 :
    pcp024_odBoxOk 6
      ⟨10211, 10339, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_32 :
    pcp024_odBoxOk 6
      ⟨10339, 10467, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_33 :
    pcp024_odBoxOk 6
      ⟨10467, 10595, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_34 :
    pcp024_odBoxOk 6
      ⟨10595, 10723, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_35 :
    pcp024_odBoxOk 6
      ⟨10723, 10851, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_36 :
    pcp024_odBoxOk 6
      ⟨10851, 10979, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_37 :
    pcp024_odBoxOk 6
      ⟨10979, 11107, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_38 :
    pcp024_odBoxOk 6
      ⟨11107, 11171, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_39 :
    pcp024_odBoxOk 6
      ⟨11171, 11235, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_40 :
    pcp024_odBoxOk 6
      ⟨11235, 11299, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_41 :
    pcp024_odBoxOk 6
      ⟨11299, 11363, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_42 :
    pcp024_odBoxOk 6
      ⟨11363, 11427, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_43 :
    pcp024_odBoxOk 6
      ⟨11427, 11491, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_44 :
    pcp024_odBoxOk 6
      ⟨11491, 11555, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_45 :
    pcp024_odBoxOk 6
      ⟨11555, 11619, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_46 :
    pcp024_odBoxOk 6
      ⟨11619, 11683, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_47 :
    pcp024_odBoxOk 6
      ⟨11683, 11747, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_48 :
    pcp024_odBoxOk 6
      ⟨11747, 11811, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_49 :
    pcp024_odBoxOk 6
      ⟨11811, 11875, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_50 :
    pcp024_odBoxOk 6
      ⟨11875, 11939, 1024, 37, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_51 :
    pcp024_odBoxOk 6
      ⟨11939, 11971, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_52 :
    pcp024_odBoxOk 6
      ⟨11971, 12003, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_53 :
    pcp024_odBoxOk 6
      ⟨12003, 12035, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_54 :
    pcp024_odBoxOk 6
      ⟨12035, 12067, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_55 :
    pcp024_odBoxOk 6
      ⟨12067, 12099, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_56 :
    pcp024_odBoxOk 6
      ⟨12099, 12131, 1024, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_57 :
    pcp024_odBoxOk 6
      ⟨12131, 12163, 1024, 37, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_58 :
    pcp024_odBoxOk 6
      ⟨12163, 12179, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_59 :
    pcp024_odBoxOk 6
      ⟨12179, 12195, 1024, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_60 :
    pcp024_odBoxOk 6
      ⟨12195, 12211, 1024, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_61 :
    pcp024_odBoxOk 6
      ⟨12211, 12227, 1024, 37, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_62 :
    pcp024_odBoxOk 6
      ⟨12227, 12243, 1024, 37, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_63 :
    pcp024_odBoxOk 6
      ⟨12243, 12259, 1024, 37, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_64 :
    pcp024_odBoxOk 6
      ⟨12259, 12275, 1024, 37, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_65 :
    pcp024_odBoxOk 6
      ⟨12275, 12291, 1024, 37, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_66 :
    pcp024_odBoxOk 6
      ⟨12291, 12307, 1024, 36, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_67 :
    pcp024_odBoxOk 6
      ⟨12307, 12323, 1024, 36, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_68 :
    pcp024_odBoxOk 6
      ⟨12323, 12339, 1024, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_69 :
    pcp024_odBoxOk 6
      ⟨12339, 12355, 1024, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_70 :
    pcp024_odBoxOk 6
      ⟨12355, 12371, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_71 :
    pcp024_odBoxOk 6
      ⟨12371, 12387, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_72 :
    pcp024_odBoxOk 6
      ⟨12387, 12419, 1024, 36, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_73 :
    pcp024_odBoxOk 6
      ⟨12419, 12451, 1024, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_74 :
    pcp024_odBoxOk 6
      ⟨12451, 12483, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_75 :
    pcp024_odBoxOk 6
      ⟨12483, 12515, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_76 :
    pcp024_odBoxOk 6
      ⟨12515, 12547, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_77 :
    pcp024_odBoxOk 6
      ⟨12547, 12579, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_78 :
    pcp024_odBoxOk 6
      ⟨12579, 12643, 1024, 36, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_79 :
    pcp024_odBoxOk 6
      ⟨12643, 12707, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_80 :
    pcp024_odBoxOk 6
      ⟨12707, 12771, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_81 :
    pcp024_odBoxOk 6
      ⟨12771, 12835, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_82 :
    pcp024_odBoxOk 6
      ⟨12835, 12899, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_83 :
    pcp024_odBoxOk 6
      ⟨12899, 12963, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_84 :
    pcp024_odBoxOk 6
      ⟨12963, 13027, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_85 :
    pcp024_odBoxOk 6
      ⟨13027, 13091, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_86 :
    pcp024_odBoxOk 6
      ⟨13091, 13155, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_87 :
    pcp024_odBoxOk 6
      ⟨13155, 13283, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_88 :
    pcp024_odBoxOk 6
      ⟨13283, 13411, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_89 :
    pcp024_odBoxOk 6
      ⟨13411, 13539, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_90 :
    pcp024_odBoxOk 6
      ⟨13539, 13667, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_91 :
    pcp024_odBoxOk 6
      ⟨13667, 13795, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_92 :
    pcp024_odBoxOk 6
      ⟨13795, 13923, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_93 :
    pcp024_odBoxOk 6
      ⟨13923, 14051, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_94 :
    pcp024_odBoxOk 6
      ⟨14051, 14179, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_95 :
    pcp024_odBoxOk 6
      ⟨14179, 14307, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_96 :
    pcp024_odBoxOk 6
      ⟨14307, 14435, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_97 :
    pcp024_odBoxOk 6
      ⟨14435, 14691, 1024, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_98 :
    pcp024_odBoxOk 6
      ⟨14691, 14947, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_99 :
    pcp024_odBoxOk 6
      ⟨14947, 15203, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_100 :
    pcp024_odBoxOk 6
      ⟨15203, 15459, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_101 :
    pcp024_odBoxOk 6
      ⟨15459, 15715, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_102 :
    pcp024_odBoxOk 6
      ⟨15715, 15971, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_103 :
    pcp024_odBoxOk 6
      ⟨15971, 16227, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_104 :
    pcp024_odBoxOk 6
      ⟨16227, 16483, 1024, 33, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_105 :
    pcp024_odBoxOk 6
      ⟨16483, 16739, 1024, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_106 :
    pcp024_odBoxOk 6
      ⟨16739, 16995, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_107 :
    pcp024_odBoxOk 6
      ⟨16995, 17251, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_108 :
    pcp024_odBoxOk 6
      ⟨17251, 17507, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_109 :
    pcp024_odBoxOk 6
      ⟨17507, 18019, 1024, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_110 :
    pcp024_odBoxOk 6
      ⟨18019, 18531, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_111 :
    pcp024_odBoxOk 6
      ⟨18531, 19043, 1024, 30, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_112 :
    pcp024_odBoxOk 6
      ⟨19043, 19555, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_113 :
    pcp024_odBoxOk 6
      ⟨19555, 20067, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_114 :
    pcp024_odBoxOk 6
      ⟨20067, 20579, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_115 :
    pcp024_odBoxOk 6
      ⟨20579, 21091, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_116 :
    pcp024_odBoxOk 6
      ⟨21091, 21603, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_117 :
    pcp024_odBoxOk 6
      ⟨21603, 22115, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_118 :
    pcp024_odBoxOk 6
      ⟨22115, 22627, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_119 :
    pcp024_odBoxOk 6
      ⟨22627, 23139, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_120 :
    pcp024_odBoxOk 6
      ⟨23139, 23651, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_121 :
    pcp024_odBoxOk 6
      ⟨23651, 24163, 1024, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_122 :
    pcp024_odBoxOk 6
      ⟨24163, 24675, 1024, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_123 :
    pcp024_odBoxOk 6
      ⟨24675, 25699, 1024, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_124 :
    pcp024_odBoxOk 6
      ⟨25699, 26723, 1024, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_125 :
    pcp024_odBoxOk 6
      ⟨26723, 27747, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_126 :
    pcp024_odBoxOk 6
      ⟨27747, 28771, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_127 :
    pcp024_odBoxOk 6
      ⟨28771, 29795, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_128 :
    pcp024_odBoxOk 6
      ⟨29795, 30819, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_129 :
    pcp024_odBoxOk 6
      ⟨30819, 31843, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_130 :
    pcp024_odBoxOk 6
      ⟨31843, 32867, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_131 :
    pcp024_odBoxOk 6
      ⟨32867, 33891, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_132 :
    pcp024_odBoxOk 6
      ⟨33891, 34915, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_133 :
    pcp024_odBoxOk 6
      ⟨34915, 35939, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_134 :
    pcp024_odBoxOk 6
      ⟨35939, 36963, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_135 :
    pcp024_odBoxOk 6
      ⟨36963, 37987, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_136 :
    pcp024_odBoxOk 6
      ⟨37987, 39011, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_137 :
    pcp024_odBoxOk 6
      ⟨39011, 40035, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_138 :
    pcp024_odBoxOk 6
      ⟨40035, 42083, 1024, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_139 :
    pcp024_odBoxOk 6
      ⟨42083, 44131, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_140 :
    pcp024_odBoxOk 6
      ⟨44131, 46179, 1024, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_141 :
    pcp024_odBoxOk 6
      ⟨92358, 95331, 2048, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od6_s1_142 :
    pcp024_odBoxOk 6
      ⟨95331, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp024_od6_s1_boxes_c0 : List OddFastBox :=
  [⟨8165, 8167, 1024, 47, 12, 1, false⟩, ⟨8167, 8171, 1024, 47, 12, 1, false⟩,
   ⟨8171, 8179, 1024, 41, 13, 1, false⟩, ⟨8179, 8195, 1024, 41, 13, 1, false⟩,
   ⟨8195, 8211, 1024, 40, 12, 1, false⟩, ⟨8211, 8227, 1024, 40, 11, 1, false⟩,
   ⟨8227, 8259, 1024, 40, 14, 1, false⟩, ⟨8259, 8291, 1024, 40, 11, 1, false⟩,
   ⟨8291, 8323, 1024, 40, 11, 1, false⟩, ⟨8323, 8355, 1024, 40, 10, 1, false⟩,
   ⟨8355, 8387, 1024, 40, 10, 1, false⟩, ⟨8387, 8419, 1024, 40, 9, 1, false⟩,
   ⟨8419, 8483, 1024, 40, 11, 1, false⟩, ⟨8483, 8547, 1024, 40, 10, 1, false⟩,
   ⟨8547, 8611, 1024, 40, 9, 1, false⟩, ⟨8611, 8675, 1024, 40, 9, 1, false⟩,
   ⟨8675, 8739, 1024, 40, 9, 1, false⟩, ⟨8739, 8803, 1024, 40, 8, 1, false⟩,
   ⟨8803, 8867, 1024, 40, 8, 1, false⟩, ⟨8867, 8931, 1024, 40, 8, 1, false⟩,
   ⟨8931, 8995, 1024, 40, 8, 1, false⟩, ⟨8995, 9059, 1024, 40, 7, 1, false⟩,
   ⟨9059, 9187, 1024, 40, 10, 1, false⟩, ⟨9187, 9315, 1024, 40, 9, 1, false⟩,
   ⟨9315, 9443, 1024, 39, 9, 1, false⟩, ⟨9443, 9571, 1024, 39, 8, 1, false⟩,
   ⟨9571, 9699, 1024, 39, 8, 1, false⟩, ⟨9699, 9827, 1024, 39, 8, 1, false⟩,
   ⟨9827, 9955, 1024, 39, 8, 1, false⟩, ⟨9955, 10083, 1024, 39, 8, 1, false⟩,
   ⟨10083, 10211, 1024, 39, 8, 1, false⟩, ⟨10211, 10339, 1024, 39, 8, 1, false⟩,
   ⟨10339, 10467, 1024, 38, 8, 1, false⟩, ⟨10467, 10595, 1024, 38, 8, 1, false⟩,
   ⟨10595, 10723, 1024, 38, 8, 1, false⟩, ⟨10723, 10851, 1024, 38, 8, 1, false⟩,
   ⟨10851, 10979, 1024, 38, 9, 1, false⟩, ⟨10979, 11107, 1024, 38, 9, 1, false⟩,
   ⟨11107, 11171, 1024, 38, 7, 1, false⟩, ⟨11171, 11235, 1024, 38, 7, 1, false⟩,
   ⟨11235, 11299, 1024, 38, 7, 1, false⟩, ⟨11299, 11363, 1024, 37, 7, 1, false⟩,
   ⟨11363, 11427, 1024, 37, 7, 1, false⟩, ⟨11427, 11491, 1024, 37, 7, 1, false⟩,
   ⟨11491, 11555, 1024, 37, 8, 1, false⟩, ⟨11555, 11619, 1024, 37, 8, 1, false⟩,
   ⟨11619, 11683, 1024, 37, 8, 1, false⟩, ⟨11683, 11747, 1024, 37, 9, 1, false⟩,
   ⟨11747, 11811, 1024, 37, 9, 1, false⟩, ⟨11811, 11875, 1024, 37, 9, 1, false⟩,
   ⟨11875, 11939, 1024, 37, 11, 1, false⟩, ⟨11939, 11971, 1024, 37, 9, 1, false⟩,
   ⟨11971, 12003, 1024, 37, 9, 1, false⟩, ⟨12003, 12035, 1024, 37, 9, 1, false⟩,
   ⟨12035, 12067, 1024, 37, 9, 1, false⟩, ⟨12067, 12099, 1024, 37, 9, 1, false⟩,
   ⟨12099, 12131, 1024, 37, 10, 1, false⟩, ⟨12131, 12163, 1024, 37, 11, 1, false⟩,
   ⟨12163, 12179, 1024, 37, 9, 1, false⟩, ⟨12179, 12195, 1024, 37, 10, 1, false⟩]
def pcp024_od6_s1_boxes_c1 : List OddFastBox :=
  [⟨12195, 12211, 1024, 37, 10, 1, false⟩, ⟨12211, 12227, 1024, 37, 11, 1, false⟩,
   ⟨12227, 12243, 1024, 37, 11, 1, false⟩, ⟨12243, 12259, 1024, 37, 11, 1, false⟩,
   ⟨12259, 12275, 1024, 37, 11, 1, false⟩, ⟨12275, 12291, 1024, 37, 11, 1, false⟩,
   ⟨12291, 12307, 1024, 36, 11, 1, false⟩, ⟨12307, 12323, 1024, 36, 11, 1, false⟩,
   ⟨12323, 12339, 1024, 36, 10, 1, false⟩, ⟨12339, 12355, 1024, 36, 10, 1, false⟩,
   ⟨12355, 12371, 1024, 36, 9, 1, false⟩, ⟨12371, 12387, 1024, 36, 9, 1, false⟩,
   ⟨12387, 12419, 1024, 36, 11, 1, false⟩, ⟨12419, 12451, 1024, 36, 10, 1, false⟩,
   ⟨12451, 12483, 1024, 36, 9, 1, false⟩, ⟨12483, 12515, 1024, 36, 9, 1, false⟩,
   ⟨12515, 12547, 1024, 36, 9, 1, false⟩, ⟨12547, 12579, 1024, 36, 8, 1, false⟩,
   ⟨12579, 12643, 1024, 36, 11, 1, false⟩, ⟨12643, 12707, 1024, 36, 9, 1, false⟩,
   ⟨12707, 12771, 1024, 36, 9, 1, false⟩, ⟨12771, 12835, 1024, 36, 8, 1, false⟩,
   ⟨12835, 12899, 1024, 36, 7, 1, false⟩, ⟨12899, 12963, 1024, 36, 7, 1, false⟩,
   ⟨12963, 13027, 1024, 36, 7, 1, false⟩, ⟨13027, 13091, 1024, 36, 7, 1, false⟩,
   ⟨13091, 13155, 1024, 36, 7, 1, false⟩, ⟨13155, 13283, 1024, 36, 9, 1, false⟩,
   ⟨13283, 13411, 1024, 36, 7, 1, false⟩, ⟨13411, 13539, 1024, 35, 7, 1, false⟩,
   ⟨13539, 13667, 1024, 35, 7, 1, false⟩, ⟨13667, 13795, 1024, 35, 7, 1, false⟩,
   ⟨13795, 13923, 1024, 35, 6, 1, false⟩, ⟨13923, 14051, 1024, 35, 6, 1, false⟩,
   ⟨14051, 14179, 1024, 35, 6, 1, false⟩, ⟨14179, 14307, 1024, 35, 6, 1, false⟩,
   ⟨14307, 14435, 1024, 35, 5, 1, false⟩, ⟨14435, 14691, 1024, 34, 8, 1, false⟩,
   ⟨14691, 14947, 1024, 34, 7, 1, false⟩, ⟨14947, 15203, 1024, 34, 7, 1, false⟩,
   ⟨15203, 15459, 1024, 34, 6, 1, false⟩, ⟨15459, 15715, 1024, 33, 6, 1, false⟩,
   ⟨15715, 15971, 1024, 33, 5, 1, false⟩, ⟨15971, 16227, 1024, 33, 5, 1, false⟩,
   ⟨16227, 16483, 1024, 33, 7, 0, false⟩, ⟨16483, 16739, 1024, 32, 6, 0, false⟩,
   ⟨16739, 16995, 1024, 32, 5, 0, false⟩, ⟨16995, 17251, 1024, 32, 5, 0, false⟩,
   ⟨17251, 17507, 1024, 32, 5, 0, false⟩, ⟨17507, 18019, 1024, 31, 7, 1, false⟩,
   ⟨18019, 18531, 1024, 31, 6, 1, false⟩, ⟨18531, 19043, 1024, 30, 7, 0, false⟩,
   ⟨19043, 19555, 1024, 30, 6, 0, false⟩, ⟨19555, 20067, 1024, 29, 5, 0, false⟩,
   ⟨20067, 20579, 1024, 29, 5, 0, false⟩, ⟨20579, 21091, 1024, 28, 5, 0, false⟩,
   ⟨21091, 21603, 1024, 28, 5, 0, false⟩, ⟨21603, 22115, 1024, 27, 5, 0, false⟩,
   ⟨22115, 22627, 1024, 27, 5, 0, false⟩, ⟨22627, 23139, 1024, 26, 5, 0, false⟩]
def pcp024_od6_s1_boxes_c2 : List OddFastBox :=
  [⟨23139, 23651, 1024, 26, 5, 0, false⟩, ⟨23651, 24163, 1024, 25, 4, 0, false⟩,
   ⟨24163, 24675, 1024, 25, 4, 0, false⟩, ⟨24675, 25699, 1024, 24, 7, 0, false⟩,
   ⟨25699, 26723, 1024, 23, 6, 0, false⟩, ⟨26723, 27747, 1024, 22, 5, 0, false⟩,
   ⟨27747, 28771, 1024, 21, 5, 0, false⟩, ⟨28771, 29795, 1024, 20, 5, 0, false⟩,
   ⟨29795, 30819, 1024, 19, 5, 0, false⟩, ⟨30819, 31843, 1024, 18, 5, 0, false⟩,
   ⟨31843, 32867, 1024, 17, 5, 0, false⟩, ⟨32867, 33891, 1024, 16, 5, 0, false⟩,
   ⟨33891, 34915, 1024, 15, 4, 0, false⟩, ⟨34915, 35939, 1024, 14, 4, 0, false⟩,
   ⟨35939, 36963, 1024, 13, 4, 0, false⟩, ⟨36963, 37987, 1024, 12, 4, 0, false⟩,
   ⟨37987, 39011, 1024, 11, 4, 0, false⟩, ⟨39011, 40035, 1024, 10, 4, 0, false⟩,
   ⟨40035, 42083, 1024, 9, 7, 0, false⟩, ⟨42083, 44131, 1024, 7, 5, 0, false⟩,
   ⟨44131, 46179, 1024, 5, 5, 0, false⟩, ⟨92358, 95331, 2048, 3, 3, 0, false⟩,
   ⟨95331, 98304, 2048, 2, 2, 0, false⟩]
def pcp024_od6_s1_boxes : List OddFastBox :=
  pcp024_od6_s1_boxes_c0 ++ pcp024_od6_s1_boxes_c1 ++ pcp024_od6_s1_boxes_c2
private theorem pcp024_od6_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 6 48 1 98304 2048
      12195 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 6 48 1 98304 2048
      8165 1024 (pcp024_od6_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_59 <|
  hr
private theorem pcp024_od6_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 6 48 1 98304 2048
      23139 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 6 48 1 98304 2048
      12195 1024 (pcp024_od6_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_119 <|
  hr
private theorem pcp024_od6_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 6 48 1 98304 2048
      23139 1024 pcp024_od6_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_139 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_140 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_141 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od6_s1_142 <|
  checkOddSegFast_nil (by decide)
theorem pcp024_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 6 48 1 98304 2048
      8165 1024 pcp024_od6_s1_boxes = true :=
  pcp024_od6_s1_ok_s0 <|
  pcp024_od6_s1_ok_s1 <|
  pcp024_od6_s1_ok_last

theorem pcp024_od6_s1 :
    OnRect 5170 5177 13970 13980 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 6
        8165 1024 98304 2048) :=
  pcp024_oddSeg 6 8165 1024 (by decide) 98304 2048 (by decide)
    pcp024_od6_s1_boxes rfl pcp024_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
