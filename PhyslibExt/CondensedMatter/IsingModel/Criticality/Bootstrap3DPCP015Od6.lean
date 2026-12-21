/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP015Core

/-!
# Parent Odd Continuum Chunk 6 for `[103/200,517/1000]x[693/500,347/250]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp015_od6_s0_0 :
    pcp015_odBoxOk 6
      ⟨56, 57, 8, 41, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od6_s0_1 :
    pcp015_odBoxOk 6
      ⟨57, 58, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od6_s0_2 :
    pcp015_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od6_s0_3 :
    pcp015_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od6_s0_4 :
    pcp015_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od6_s0_5 :
    pcp015_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od6_s0_6 :
    pcp015_odBoxOk 6
      ⟨120, 121, 16, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s0_7 :
    pcp015_odBoxOk 6
      ⟨242, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s0_8 :
    pcp015_odBoxOk 6
      ⟨243, 244, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s0_9 :
    pcp015_odBoxOk 6
      ⟨244, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s0_10 :
    pcp015_odBoxOk 6
      ⟨245, 246, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s0_11 :
    pcp015_odBoxOk 6
      ⟨246, 247, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s0_12 :
    pcp015_odBoxOk 6
      ⟨247, 248, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s0_13 :
    pcp015_odBoxOk 6
      ⟨496, 497, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s0_14 :
    pcp015_odBoxOk 6
      ⟨497, 498, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s0_15 :
    pcp015_odBoxOk 6
      ⟨498, 499, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s0_16 :
    pcp015_odBoxOk 6
      ⟨499, 500, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s0_17 :
    pcp015_odBoxOk 6
      ⟨1000, 1001, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s0_18 :
    pcp015_odBoxOk 6
      ⟨1001, 1002, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s0_19 :
    pcp015_odBoxOk 6
      ⟨2004, 2005, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s0_20 :
    pcp015_odBoxOk 6
      ⟨2005, 2006, 256, 47, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s0_21 :
    pcp015_odBoxOk 6
      ⟨8024, 8025, 1024, 47, 19, 1, false⟩ = true := by
  decide +kernel
def pcp015_od6_s0_boxes : List OddFastBox :=
  [⟨56, 57, 8, 41, 14, 1, true⟩, ⟨57, 58, 8, 41, 11, 1, true⟩, ⟨116, 117, 16, 41, 9, 1, true⟩,
   ⟨117, 118, 16, 41, 9, 1, true⟩, ⟨118, 119, 16, 41, 9, 1, true⟩, ⟨119, 120, 16, 41, 9, 1, true⟩,
   ⟨120, 121, 16, 41, 13, 1, false⟩, ⟨242, 243, 32, 41, 9, 1, false⟩,
   ⟨243, 244, 32, 41, 10, 1, false⟩, ⟨244, 245, 32, 41, 10, 1, false⟩,
   ⟨245, 246, 32, 41, 10, 1, false⟩, ⟨246, 247, 32, 41, 11, 1, false⟩,
   ⟨247, 248, 32, 41, 12, 1, false⟩, ⟨496, 497, 64, 41, 11, 1, false⟩,
   ⟨497, 498, 64, 41, 11, 1, false⟩, ⟨498, 499, 64, 41, 12, 1, false⟩,
   ⟨499, 500, 64, 41, 13, 1, false⟩, ⟨1000, 1001, 128, 41, 13, 1, false⟩,
   ⟨1001, 1002, 128, 41, 14, 1, false⟩, ⟨2004, 2005, 256, 47, 14, 1, false⟩,
   ⟨2005, 2006, 256, 47, 17, 1, false⟩, ⟨8024, 8025, 1024, 47, 19, 1, false⟩]
theorem pcp015_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 6 48 1 8025 1024 56 8 pcp015_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp015_od6_s0 :
    OnRect 515 517 1386 1388 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 6
        56 8 8025 1024) :=
  pcp015_oddSeg 6 56 8 (by decide) 8025 1024 (by decide)
    pcp015_od6_s0_boxes rfl pcp015_od6_s0_ok

theorem pcp015_od6_s1_0 :
    pcp015_odBoxOk 6
      ⟨8041, 8043, 1024, 47, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_1 :
    pcp015_odBoxOk 6
      ⟨8043, 8047, 1024, 47, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_2 :
    pcp015_odBoxOk 6
      ⟨8047, 8055, 1024, 41, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_3 :
    pcp015_odBoxOk 6
      ⟨8055, 8063, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_4 :
    pcp015_odBoxOk 6
      ⟨8063, 8079, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_5 :
    pcp015_odBoxOk 6
      ⟨8079, 8095, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_6 :
    pcp015_odBoxOk 6
      ⟨8095, 8111, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_7 :
    pcp015_odBoxOk 6
      ⟨8111, 8143, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_8 :
    pcp015_odBoxOk 6
      ⟨8143, 8175, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_9 :
    pcp015_odBoxOk 6
      ⟨8175, 8207, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_10 :
    pcp015_odBoxOk 6
      ⟨8207, 8239, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_11 :
    pcp015_odBoxOk 6
      ⟨8239, 8271, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_12 :
    pcp015_odBoxOk 6
      ⟨8271, 8335, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_13 :
    pcp015_odBoxOk 6
      ⟨8335, 8399, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_14 :
    pcp015_odBoxOk 6
      ⟨8399, 8463, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_15 :
    pcp015_odBoxOk 6
      ⟨8463, 8527, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_16 :
    pcp015_odBoxOk 6
      ⟨8527, 8591, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_17 :
    pcp015_odBoxOk 6
      ⟨8591, 8655, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_18 :
    pcp015_odBoxOk 6
      ⟨8655, 8719, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_19 :
    pcp015_odBoxOk 6
      ⟨8719, 8847, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_20 :
    pcp015_odBoxOk 6
      ⟨8847, 8975, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_21 :
    pcp015_odBoxOk 6
      ⟨8975, 9103, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_22 :
    pcp015_odBoxOk 6
      ⟨9103, 9231, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_23 :
    pcp015_odBoxOk 6
      ⟨9231, 9359, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_24 :
    pcp015_odBoxOk 6
      ⟨9359, 9487, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_25 :
    pcp015_odBoxOk 6
      ⟨9487, 9615, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_26 :
    pcp015_odBoxOk 6
      ⟨9615, 9743, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_27 :
    pcp015_odBoxOk 6
      ⟨9743, 9871, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_28 :
    pcp015_odBoxOk 6
      ⟨9871, 9999, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_29 :
    pcp015_odBoxOk 6
      ⟨9999, 10127, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_30 :
    pcp015_odBoxOk 6
      ⟨10127, 10255, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_31 :
    pcp015_odBoxOk 6
      ⟨10255, 10383, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_32 :
    pcp015_odBoxOk 6
      ⟨10383, 10511, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_33 :
    pcp015_odBoxOk 6
      ⟨10511, 10639, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_34 :
    pcp015_odBoxOk 6
      ⟨10639, 10767, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_35 :
    pcp015_odBoxOk 6
      ⟨10767, 10895, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_36 :
    pcp015_odBoxOk 6
      ⟨10895, 11023, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_37 :
    pcp015_odBoxOk 6
      ⟨11023, 11151, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_38 :
    pcp015_odBoxOk 6
      ⟨11151, 11279, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_39 :
    pcp015_odBoxOk 6
      ⟨11279, 11407, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_40 :
    pcp015_odBoxOk 6
      ⟨11407, 11535, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_41 :
    pcp015_odBoxOk 6
      ⟨11535, 11599, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_42 :
    pcp015_odBoxOk 6
      ⟨11599, 11663, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_43 :
    pcp015_odBoxOk 6
      ⟨11663, 11727, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_44 :
    pcp015_odBoxOk 6
      ⟨11727, 11791, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_45 :
    pcp015_odBoxOk 6
      ⟨11791, 11855, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_46 :
    pcp015_odBoxOk 6
      ⟨11855, 11919, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_47 :
    pcp015_odBoxOk 6
      ⟨11919, 11983, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_48 :
    pcp015_odBoxOk 6
      ⟨11983, 12047, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_49 :
    pcp015_odBoxOk 6
      ⟨12047, 12111, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_50 :
    pcp015_odBoxOk 6
      ⟨12111, 12175, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_51 :
    pcp015_odBoxOk 6
      ⟨12175, 12239, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_52 :
    pcp015_odBoxOk 6
      ⟨12239, 12303, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_53 :
    pcp015_odBoxOk 6
      ⟨12303, 12367, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_54 :
    pcp015_odBoxOk 6
      ⟨12367, 12431, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_55 :
    pcp015_odBoxOk 6
      ⟨12431, 12495, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_56 :
    pcp015_odBoxOk 6
      ⟨12495, 12559, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_57 :
    pcp015_odBoxOk 6
      ⟨12559, 12623, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_58 :
    pcp015_odBoxOk 6
      ⟨12623, 12687, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_59 :
    pcp015_odBoxOk 6
      ⟨12687, 12751, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_60 :
    pcp015_odBoxOk 6
      ⟨12751, 12815, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_61 :
    pcp015_odBoxOk 6
      ⟨12815, 12879, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_62 :
    pcp015_odBoxOk 6
      ⟨12879, 12943, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_63 :
    pcp015_odBoxOk 6
      ⟨12943, 13071, 1024, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_64 :
    pcp015_odBoxOk 6
      ⟨13071, 13199, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_65 :
    pcp015_odBoxOk 6
      ⟨13199, 13327, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_66 :
    pcp015_odBoxOk 6
      ⟨13327, 13455, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_67 :
    pcp015_odBoxOk 6
      ⟨13455, 13583, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_68 :
    pcp015_odBoxOk 6
      ⟨13583, 13711, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_69 :
    pcp015_odBoxOk 6
      ⟨13711, 13839, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_70 :
    pcp015_odBoxOk 6
      ⟨13839, 13967, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_71 :
    pcp015_odBoxOk 6
      ⟨13967, 14095, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_72 :
    pcp015_odBoxOk 6
      ⟨14095, 14351, 1024, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_73 :
    pcp015_odBoxOk 6
      ⟨14351, 14607, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_74 :
    pcp015_odBoxOk 6
      ⟨14607, 14863, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_75 :
    pcp015_odBoxOk 6
      ⟨14863, 15119, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_76 :
    pcp015_odBoxOk 6
      ⟨15119, 15375, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_77 :
    pcp015_odBoxOk 6
      ⟨15375, 15631, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_78 :
    pcp015_odBoxOk 6
      ⟨15631, 15887, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_79 :
    pcp015_odBoxOk 6
      ⟨15887, 16143, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_80 :
    pcp015_odBoxOk 6
      ⟨16143, 16399, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_81 :
    pcp015_odBoxOk 6
      ⟨16399, 16655, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_82 :
    pcp015_odBoxOk 6
      ⟨16655, 17167, 1024, 32, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_83 :
    pcp015_odBoxOk 6
      ⟨17167, 17679, 1024, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_84 :
    pcp015_odBoxOk 6
      ⟨17679, 18191, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_85 :
    pcp015_odBoxOk 6
      ⟨18191, 18703, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_86 :
    pcp015_odBoxOk 6
      ⟨18703, 19215, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_87 :
    pcp015_odBoxOk 6
      ⟨19215, 19727, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_88 :
    pcp015_odBoxOk 6
      ⟨19727, 20239, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_89 :
    pcp015_odBoxOk 6
      ⟨20239, 20751, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_90 :
    pcp015_odBoxOk 6
      ⟨20751, 21263, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_91 :
    pcp015_odBoxOk 6
      ⟨21263, 21775, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_92 :
    pcp015_odBoxOk 6
      ⟨21775, 22287, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_93 :
    pcp015_odBoxOk 6
      ⟨22287, 22799, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_94 :
    pcp015_odBoxOk 6
      ⟨22799, 23823, 1024, 26, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_95 :
    pcp015_odBoxOk 6
      ⟨23823, 24847, 1024, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_96 :
    pcp015_odBoxOk 6
      ⟨24847, 25871, 1024, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_97 :
    pcp015_odBoxOk 6
      ⟨25871, 26895, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_98 :
    pcp015_odBoxOk 6
      ⟨26895, 27919, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_99 :
    pcp015_odBoxOk 6
      ⟨27919, 28943, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_100 :
    pcp015_odBoxOk 6
      ⟨28943, 29967, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_101 :
    pcp015_odBoxOk 6
      ⟨29967, 30991, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_102 :
    pcp015_odBoxOk 6
      ⟨30991, 32015, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_103 :
    pcp015_odBoxOk 6
      ⟨32015, 33039, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_104 :
    pcp015_odBoxOk 6
      ⟨33039, 34063, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_105 :
    pcp015_odBoxOk 6
      ⟨34063, 35087, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_106 :
    pcp015_odBoxOk 6
      ⟨35087, 36111, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_107 :
    pcp015_odBoxOk 6
      ⟨36111, 37135, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_108 :
    pcp015_odBoxOk 6
      ⟨37135, 39183, 1024, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_109 :
    pcp015_odBoxOk 6
      ⟨39183, 41231, 1024, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_110 :
    pcp015_odBoxOk 6
      ⟨41231, 43279, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_111 :
    pcp015_odBoxOk 6
      ⟨43279, 45327, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_112 :
    pcp015_odBoxOk 6
      ⟨90654, 94479, 2048, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od6_s1_113 :
    pcp015_odBoxOk 6
      ⟨94479, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp015_od6_s1_boxes_c0 : List OddFastBox :=
  [⟨8041, 8043, 1024, 47, 16, 1, false⟩, ⟨8043, 8047, 1024, 47, 15, 1, false⟩,
   ⟨8047, 8055, 1024, 41, 15, 1, false⟩, ⟨8055, 8063, 1024, 41, 13, 1, false⟩,
   ⟨8063, 8079, 1024, 41, 14, 1, false⟩, ⟨8079, 8095, 1024, 41, 12, 1, false⟩,
   ⟨8095, 8111, 1024, 41, 11, 1, false⟩, ⟨8111, 8143, 1024, 41, 13, 1, false⟩,
   ⟨8143, 8175, 1024, 41, 11, 1, false⟩, ⟨8175, 8207, 1024, 41, 11, 1, false⟩,
   ⟨8207, 8239, 1024, 40, 10, 1, false⟩, ⟨8239, 8271, 1024, 40, 9, 1, false⟩,
   ⟨8271, 8335, 1024, 40, 11, 1, false⟩, ⟨8335, 8399, 1024, 40, 10, 1, false⟩,
   ⟨8399, 8463, 1024, 40, 9, 1, false⟩, ⟨8463, 8527, 1024, 40, 9, 1, false⟩,
   ⟨8527, 8591, 1024, 40, 9, 1, false⟩, ⟨8591, 8655, 1024, 40, 8, 1, false⟩,
   ⟨8655, 8719, 1024, 40, 8, 1, false⟩, ⟨8719, 8847, 1024, 40, 11, 1, false⟩,
   ⟨8847, 8975, 1024, 40, 9, 1, false⟩, ⟨8975, 9103, 1024, 40, 9, 1, false⟩,
   ⟨9103, 9231, 1024, 40, 8, 1, false⟩, ⟨9231, 9359, 1024, 39, 8, 1, false⟩,
   ⟨9359, 9487, 1024, 39, 8, 1, false⟩, ⟨9487, 9615, 1024, 39, 8, 1, false⟩,
   ⟨9615, 9743, 1024, 39, 8, 1, false⟩, ⟨9743, 9871, 1024, 39, 7, 1, false⟩,
   ⟨9871, 9999, 1024, 39, 7, 1, false⟩, ⟨9999, 10127, 1024, 39, 7, 1, false⟩,
   ⟨10127, 10255, 1024, 39, 7, 1, false⟩, ⟨10255, 10383, 1024, 38, 7, 1, false⟩,
   ⟨10383, 10511, 1024, 38, 7, 1, false⟩, ⟨10511, 10639, 1024, 38, 7, 1, false⟩,
   ⟨10639, 10767, 1024, 38, 7, 1, false⟩, ⟨10767, 10895, 1024, 38, 8, 1, false⟩,
   ⟨10895, 11023, 1024, 38, 8, 1, false⟩, ⟨11023, 11151, 1024, 38, 8, 1, false⟩,
   ⟨11151, 11279, 1024, 38, 8, 1, false⟩, ⟨11279, 11407, 1024, 37, 9, 1, false⟩,
   ⟨11407, 11535, 1024, 37, 9, 1, false⟩, ⟨11535, 11599, 1024, 37, 7, 1, false⟩,
   ⟨11599, 11663, 1024, 37, 7, 1, false⟩, ⟨11663, 11727, 1024, 37, 8, 1, false⟩,
   ⟨11727, 11791, 1024, 37, 8, 1, false⟩, ⟨11791, 11855, 1024, 37, 8, 1, false⟩,
   ⟨11855, 11919, 1024, 37, 8, 1, false⟩, ⟨11919, 11983, 1024, 37, 8, 1, false⟩,
   ⟨11983, 12047, 1024, 37, 9, 1, false⟩, ⟨12047, 12111, 1024, 37, 9, 1, false⟩,
   ⟨12111, 12175, 1024, 37, 9, 1, false⟩, ⟨12175, 12239, 1024, 37, 9, 1, false⟩,
   ⟨12239, 12303, 1024, 37, 9, 1, false⟩, ⟨12303, 12367, 1024, 36, 9, 1, false⟩,
   ⟨12367, 12431, 1024, 36, 9, 1, false⟩, ⟨12431, 12495, 1024, 36, 9, 1, false⟩,
   ⟨12495, 12559, 1024, 36, 9, 1, false⟩, ⟨12559, 12623, 1024, 36, 9, 1, false⟩,
   ⟨12623, 12687, 1024, 36, 8, 1, false⟩, ⟨12687, 12751, 1024, 36, 8, 1, false⟩]
def pcp015_od6_s1_boxes_c1 : List OddFastBox :=
  [⟨12751, 12815, 1024, 36, 8, 1, false⟩, ⟨12815, 12879, 1024, 36, 7, 1, false⟩,
   ⟨12879, 12943, 1024, 36, 7, 1, false⟩, ⟨12943, 13071, 1024, 36, 10, 1, false⟩,
   ⟨13071, 13199, 1024, 36, 8, 1, false⟩, ⟨13199, 13327, 1024, 36, 8, 1, false⟩,
   ⟨13327, 13455, 1024, 35, 7, 1, false⟩, ⟨13455, 13583, 1024, 35, 7, 1, false⟩,
   ⟨13583, 13711, 1024, 35, 7, 1, false⟩, ⟨13711, 13839, 1024, 35, 7, 1, false⟩,
   ⟨13839, 13967, 1024, 35, 6, 1, false⟩, ⟨13967, 14095, 1024, 35, 6, 1, false⟩,
   ⟨14095, 14351, 1024, 35, 8, 1, false⟩, ⟨14351, 14607, 1024, 34, 7, 1, false⟩,
   ⟨14607, 14863, 1024, 34, 7, 1, false⟩, ⟨14863, 15119, 1024, 34, 6, 1, false⟩,
   ⟨15119, 15375, 1024, 34, 6, 1, false⟩, ⟨15375, 15631, 1024, 33, 6, 1, false⟩,
   ⟨15631, 15887, 1024, 33, 5, 1, false⟩, ⟨15887, 16143, 1024, 33, 5, 1, false⟩,
   ⟨16143, 16399, 1024, 33, 5, 1, false⟩, ⟨16399, 16655, 1024, 32, 5, 1, false⟩,
   ⟨16655, 17167, 1024, 32, 8, 1, false⟩, ⟨17167, 17679, 1024, 32, 7, 1, false⟩,
   ⟨17679, 18191, 1024, 31, 6, 1, false⟩, ⟨18191, 18703, 1024, 31, 6, 1, false⟩,
   ⟨18703, 19215, 1024, 30, 5, 1, false⟩, ⟨19215, 19727, 1024, 30, 5, 1, false⟩,
   ⟨19727, 20239, 1024, 29, 5, 1, false⟩, ⟨20239, 20751, 1024, 29, 6, 0, false⟩,
   ⟨20751, 21263, 1024, 28, 5, 0, false⟩, ⟨21263, 21775, 1024, 28, 5, 0, false⟩,
   ⟨21775, 22287, 1024, 27, 5, 0, false⟩, ⟨22287, 22799, 1024, 27, 5, 0, false⟩,
   ⟨22799, 23823, 1024, 26, 8, 1, false⟩, ⟨23823, 24847, 1024, 25, 6, 1, false⟩,
   ⟨24847, 25871, 1024, 24, 6, 0, false⟩, ⟨25871, 26895, 1024, 23, 5, 0, false⟩,
   ⟨26895, 27919, 1024, 22, 5, 0, false⟩, ⟨27919, 28943, 1024, 21, 5, 0, false⟩,
   ⟨28943, 29967, 1024, 20, 5, 0, false⟩, ⟨29967, 30991, 1024, 19, 5, 0, false⟩,
   ⟨30991, 32015, 1024, 18, 5, 0, false⟩, ⟨32015, 33039, 1024, 17, 5, 0, false⟩,
   ⟨33039, 34063, 1024, 16, 5, 0, false⟩, ⟨34063, 35087, 1024, 15, 4, 0, false⟩,
   ⟨35087, 36111, 1024, 14, 4, 0, false⟩, ⟨36111, 37135, 1024, 13, 4, 0, false⟩,
   ⟨37135, 39183, 1024, 12, 7, 1, false⟩, ⟨39183, 41231, 1024, 10, 6, 0, false⟩,
   ⟨41231, 43279, 1024, 8, 5, 0, false⟩, ⟨43279, 45327, 1024, 6, 5, 0, false⟩,
   ⟨90654, 94479, 2048, 4, 4, 0, false⟩, ⟨94479, 98304, 2048, 2, 2, 0, false⟩]
def pcp015_od6_s1_boxes : List OddFastBox :=
  pcp015_od6_s1_boxes_c0 ++ pcp015_od6_s1_boxes_c1
private theorem pcp015_od6_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 6 48 1 98304 2048
      12751 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 6 48 1 98304 2048
      8041 1024 (pcp015_od6_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_59 <|
  hr
private theorem pcp015_od6_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 6 48 1 98304 2048
      12751 1024 pcp015_od6_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od6_s1_113 <|
  checkOddSegFast_nil (by decide)
theorem pcp015_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 6 48 1 98304 2048
      8041 1024 pcp015_od6_s1_boxes = true :=
  pcp015_od6_s1_ok_s0 <|
  pcp015_od6_s1_ok_last

theorem pcp015_od6_s1 :
    OnRect 515 517 1386 1388 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 6
        8041 1024 98304 2048) :=
  pcp015_oddSeg 6 8041 1024 (by decide) 98304 2048 (by decide)
    pcp015_od6_s1_boxes rfl pcp015_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
