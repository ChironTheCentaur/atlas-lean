/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP017Core

/-!
# Parent Odd Continuum Chunk 6 for `[517/1000,324/625]x[2767/2000,5549/4000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp017_od6_s0_0 :
    pcp017_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od6_s0_1 :
    pcp017_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od6_s0_2 :
    pcp017_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od6_s0_3 :
    pcp017_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od6_s0_4 :
    pcp017_odBoxOk 6
      ⟨116, 117, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od6_s0_5 :
    pcp017_odBoxOk 6
      ⟨117, 118, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od6_s0_6 :
    pcp017_odBoxOk 6
      ⟨236, 237, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od6_s0_7 :
    pcp017_odBoxOk 6
      ⟨237, 238, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od6_s0_8 :
    pcp017_odBoxOk 6
      ⟨238, 239, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od6_s0_9 :
    pcp017_odBoxOk 6
      ⟨239, 240, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od6_s0_10 :
    pcp017_odBoxOk 6
      ⟨240, 241, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s0_11 :
    pcp017_odBoxOk 6
      ⟨482, 483, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s0_12 :
    pcp017_odBoxOk 6
      ⟨483, 484, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s0_13 :
    pcp017_odBoxOk 6
      ⟨484, 485, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s0_14 :
    pcp017_odBoxOk 6
      ⟨485, 486, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s0_15 :
    pcp017_odBoxOk 6
      ⟨486, 487, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s0_16 :
    pcp017_odBoxOk 6
      ⟨487, 488, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s0_17 :
    pcp017_odBoxOk 6
      ⟨976, 977, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s0_18 :
    pcp017_odBoxOk 6
      ⟨977, 978, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s0_19 :
    pcp017_odBoxOk 6
      ⟨978, 979, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s0_20 :
    pcp017_odBoxOk 6
      ⟨1958, 1959, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s0_21 :
    pcp017_odBoxOk 6
      ⟨1959, 1960, 256, 47, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s0_22 :
    pcp017_odBoxOk 6
      ⟨7840, 7841, 1024, 47, 15, 1, false⟩ = true := by
  decide +kernel
def pcp017_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 9, 1, true⟩, ⟨113, 114, 16, 41, 9, 1, true⟩, ⟨114, 115, 16, 41, 9, 1, true⟩,
   ⟨115, 116, 16, 41, 9, 1, true⟩, ⟨116, 117, 16, 41, 10, 1, true⟩,
   ⟨117, 118, 16, 41, 11, 1, true⟩, ⟨236, 237, 32, 41, 9, 1, true⟩,
   ⟨237, 238, 32, 41, 10, 1, true⟩, ⟨238, 239, 32, 41, 10, 1, true⟩,
   ⟨239, 240, 32, 41, 10, 1, true⟩, ⟨240, 241, 32, 41, 11, 1, false⟩,
   ⟨482, 483, 64, 41, 10, 1, false⟩, ⟨483, 484, 64, 41, 11, 1, false⟩,
   ⟨484, 485, 64, 41, 11, 1, false⟩, ⟨485, 486, 64, 41, 11, 1, false⟩,
   ⟨486, 487, 64, 41, 11, 1, false⟩, ⟨487, 488, 64, 41, 13, 1, false⟩,
   ⟨976, 977, 128, 41, 12, 1, false⟩, ⟨977, 978, 128, 41, 12, 1, false⟩,
   ⟨978, 979, 128, 41, 13, 1, false⟩, ⟨1958, 1959, 256, 47, 13, 1, false⟩,
   ⟨1959, 1960, 256, 47, 15, 1, false⟩, ⟨7840, 7841, 1024, 47, 15, 1, false⟩]
theorem pcp017_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 6 48 1 7841 1024 112 16 pcp017_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp017_od6_s0 :
    OnRect 10340 10368 27670 27745 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 6
        112 16 7841 1024) :=
  pcp017_oddSeg 6 112 16 (by decide) 7841 1024 (by decide)
    pcp017_od6_s0_boxes rfl pcp017_od6_s0_ok

theorem pcp017_od6_s1_0 :
    pcp017_odBoxOk 6
      ⟨7953, 7955, 1024, 47, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_1 :
    pcp017_odBoxOk 6
      ⟨7955, 7959, 1024, 47, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_2 :
    pcp017_odBoxOk 6
      ⟨7959, 7967, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_3 :
    pcp017_odBoxOk 6
      ⟨7967, 7983, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_4 :
    pcp017_odBoxOk 6
      ⟨7983, 7999, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_5 :
    pcp017_odBoxOk 6
      ⟨7999, 8015, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_6 :
    pcp017_odBoxOk 6
      ⟨8015, 8031, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_7 :
    pcp017_odBoxOk 6
      ⟨8031, 8047, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_8 :
    pcp017_odBoxOk 6
      ⟨8047, 8079, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_9 :
    pcp017_odBoxOk 6
      ⟨8079, 8111, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_10 :
    pcp017_odBoxOk 6
      ⟨8111, 8143, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_11 :
    pcp017_odBoxOk 6
      ⟨8143, 8175, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_12 :
    pcp017_odBoxOk 6
      ⟨8175, 8207, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_13 :
    pcp017_odBoxOk 6
      ⟨8207, 8239, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_14 :
    pcp017_odBoxOk 6
      ⟨8239, 8271, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_15 :
    pcp017_odBoxOk 6
      ⟨8271, 8303, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_16 :
    pcp017_odBoxOk 6
      ⟨8303, 8335, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_17 :
    pcp017_odBoxOk 6
      ⟨8335, 8399, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_18 :
    pcp017_odBoxOk 6
      ⟨8399, 8463, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_19 :
    pcp017_odBoxOk 6
      ⟨8463, 8527, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_20 :
    pcp017_odBoxOk 6
      ⟨8527, 8591, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_21 :
    pcp017_odBoxOk 6
      ⟨8591, 8655, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_22 :
    pcp017_odBoxOk 6
      ⟨8655, 8719, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_23 :
    pcp017_odBoxOk 6
      ⟨8719, 8783, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_24 :
    pcp017_odBoxOk 6
      ⟨8783, 8847, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_25 :
    pcp017_odBoxOk 6
      ⟨8847, 8911, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_26 :
    pcp017_odBoxOk 6
      ⟨8911, 8975, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_27 :
    pcp017_odBoxOk 6
      ⟨8975, 9039, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_28 :
    pcp017_odBoxOk 6
      ⟨9039, 9103, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_29 :
    pcp017_odBoxOk 6
      ⟨9103, 9167, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_30 :
    pcp017_odBoxOk 6
      ⟨9167, 9231, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_31 :
    pcp017_odBoxOk 6
      ⟨9231, 9295, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_32 :
    pcp017_odBoxOk 6
      ⟨9295, 9359, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_33 :
    pcp017_odBoxOk 6
      ⟨9359, 9423, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_34 :
    pcp017_odBoxOk 6
      ⟨9423, 9487, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_35 :
    pcp017_odBoxOk 6
      ⟨9487, 9551, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_36 :
    pcp017_odBoxOk 6
      ⟨9551, 9615, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_37 :
    pcp017_odBoxOk 6
      ⟨9615, 9679, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_38 :
    pcp017_odBoxOk 6
      ⟨9679, 9743, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_39 :
    pcp017_odBoxOk 6
      ⟨9743, 9807, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_40 :
    pcp017_odBoxOk 6
      ⟨9807, 9871, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_41 :
    pcp017_odBoxOk 6
      ⟨9871, 9935, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_42 :
    pcp017_odBoxOk 6
      ⟨9935, 9999, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_43 :
    pcp017_odBoxOk 6
      ⟨9999, 10063, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_44 :
    pcp017_odBoxOk 6
      ⟨10063, 10127, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_45 :
    pcp017_odBoxOk 6
      ⟨10127, 10191, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_46 :
    pcp017_odBoxOk 6
      ⟨10191, 10255, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_47 :
    pcp017_odBoxOk 6
      ⟨10255, 10319, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_48 :
    pcp017_odBoxOk 6
      ⟨10319, 10383, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_49 :
    pcp017_odBoxOk 6
      ⟨10383, 10447, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_50 :
    pcp017_odBoxOk 6
      ⟨10447, 10511, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_51 :
    pcp017_odBoxOk 6
      ⟨10511, 10575, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_52 :
    pcp017_odBoxOk 6
      ⟨10575, 10639, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_53 :
    pcp017_odBoxOk 6
      ⟨10639, 10703, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_54 :
    pcp017_odBoxOk 6
      ⟨10703, 10767, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_55 :
    pcp017_odBoxOk 6
      ⟨10767, 10831, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_56 :
    pcp017_odBoxOk 6
      ⟨10831, 10895, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_57 :
    pcp017_odBoxOk 6
      ⟨10895, 10959, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_58 :
    pcp017_odBoxOk 6
      ⟨10959, 11023, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_59 :
    pcp017_odBoxOk 6
      ⟨11023, 11087, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_60 :
    pcp017_odBoxOk 6
      ⟨11087, 11151, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_61 :
    pcp017_odBoxOk 6
      ⟨11151, 11215, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_62 :
    pcp017_odBoxOk 6
      ⟨11215, 11279, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_63 :
    pcp017_odBoxOk 6
      ⟨11279, 11343, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_64 :
    pcp017_odBoxOk 6
      ⟨11343, 11407, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_65 :
    pcp017_odBoxOk 6
      ⟨11407, 11471, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_66 :
    pcp017_odBoxOk 6
      ⟨11471, 11535, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_67 :
    pcp017_odBoxOk 6
      ⟨11535, 11599, 1024, 37, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_68 :
    pcp017_odBoxOk 6
      ⟨11599, 11663, 1024, 37, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_69 :
    pcp017_odBoxOk 6
      ⟨11663, 11695, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_70 :
    pcp017_odBoxOk 6
      ⟨11695, 11727, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_71 :
    pcp017_odBoxOk 6
      ⟨11727, 11759, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_72 :
    pcp017_odBoxOk 6
      ⟨11759, 11791, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_73 :
    pcp017_odBoxOk 6
      ⟨11791, 11823, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_74 :
    pcp017_odBoxOk 6
      ⟨11823, 11855, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_75 :
    pcp017_odBoxOk 6
      ⟨11855, 11887, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_76 :
    pcp017_odBoxOk 6
      ⟨11887, 11919, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_77 :
    pcp017_odBoxOk 6
      ⟨11919, 11951, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_78 :
    pcp017_odBoxOk 6
      ⟨11951, 11983, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_79 :
    pcp017_odBoxOk 6
      ⟨11983, 12047, 1024, 37, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_80 :
    pcp017_odBoxOk 6
      ⟨12047, 12111, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_81 :
    pcp017_odBoxOk 6
      ⟨12111, 12175, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_82 :
    pcp017_odBoxOk 6
      ⟨12175, 12239, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_83 :
    pcp017_odBoxOk 6
      ⟨12239, 12303, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_84 :
    pcp017_odBoxOk 6
      ⟨12303, 12367, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_85 :
    pcp017_odBoxOk 6
      ⟨12367, 12431, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_86 :
    pcp017_odBoxOk 6
      ⟨12431, 12495, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_87 :
    pcp017_odBoxOk 6
      ⟨12495, 12559, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_88 :
    pcp017_odBoxOk 6
      ⟨12559, 12623, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_89 :
    pcp017_odBoxOk 6
      ⟨12623, 12687, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_90 :
    pcp017_odBoxOk 6
      ⟨12687, 12751, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_91 :
    pcp017_odBoxOk 6
      ⟨12751, 12815, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_92 :
    pcp017_odBoxOk 6
      ⟨12815, 12879, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_93 :
    pcp017_odBoxOk 6
      ⟨12879, 12943, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_94 :
    pcp017_odBoxOk 6
      ⟨12943, 13007, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_95 :
    pcp017_odBoxOk 6
      ⟨13007, 13071, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_96 :
    pcp017_odBoxOk 6
      ⟨13071, 13199, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_97 :
    pcp017_odBoxOk 6
      ⟨13199, 13327, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_98 :
    pcp017_odBoxOk 6
      ⟨13327, 13455, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_99 :
    pcp017_odBoxOk 6
      ⟨13455, 13583, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_100 :
    pcp017_odBoxOk 6
      ⟨13583, 13711, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_101 :
    pcp017_odBoxOk 6
      ⟨13711, 13839, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_102 :
    pcp017_odBoxOk 6
      ⟨13839, 13967, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_103 :
    pcp017_odBoxOk 6
      ⟨13967, 14095, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_104 :
    pcp017_odBoxOk 6
      ⟨14095, 14223, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_105 :
    pcp017_odBoxOk 6
      ⟨14223, 14351, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_106 :
    pcp017_odBoxOk 6
      ⟨14351, 14479, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_107 :
    pcp017_odBoxOk 6
      ⟨14479, 14607, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_108 :
    pcp017_odBoxOk 6
      ⟨14607, 14735, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_109 :
    pcp017_odBoxOk 6
      ⟨14735, 14863, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_110 :
    pcp017_odBoxOk 6
      ⟨14863, 14991, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_111 :
    pcp017_odBoxOk 6
      ⟨14991, 15247, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_112 :
    pcp017_odBoxOk 6
      ⟨15247, 15503, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_113 :
    pcp017_odBoxOk 6
      ⟨15503, 15759, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_114 :
    pcp017_odBoxOk 6
      ⟨15759, 16015, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_115 :
    pcp017_odBoxOk 6
      ⟨16015, 16271, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_116 :
    pcp017_odBoxOk 6
      ⟨16271, 16527, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_117 :
    pcp017_odBoxOk 6
      ⟨16527, 16783, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_118 :
    pcp017_odBoxOk 6
      ⟨16783, 17039, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_119 :
    pcp017_odBoxOk 6
      ⟨17039, 17295, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_120 :
    pcp017_odBoxOk 6
      ⟨17295, 17551, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_121 :
    pcp017_odBoxOk 6
      ⟨17551, 17807, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_122 :
    pcp017_odBoxOk 6
      ⟨17807, 18063, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_123 :
    pcp017_odBoxOk 6
      ⟨18063, 18319, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_124 :
    pcp017_odBoxOk 6
      ⟨18319, 18575, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_125 :
    pcp017_odBoxOk 6
      ⟨18575, 18831, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_126 :
    pcp017_odBoxOk 6
      ⟨18831, 19087, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_127 :
    pcp017_odBoxOk 6
      ⟨19087, 19599, 1024, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_128 :
    pcp017_odBoxOk 6
      ⟨19599, 20111, 1024, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_129 :
    pcp017_odBoxOk 6
      ⟨20111, 20623, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_130 :
    pcp017_odBoxOk 6
      ⟨20623, 21135, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_131 :
    pcp017_odBoxOk 6
      ⟨21135, 21647, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_132 :
    pcp017_odBoxOk 6
      ⟨21647, 22159, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_133 :
    pcp017_odBoxOk 6
      ⟨22159, 22671, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_134 :
    pcp017_odBoxOk 6
      ⟨22671, 23183, 1024, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_135 :
    pcp017_odBoxOk 6
      ⟨23183, 23695, 1024, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_136 :
    pcp017_odBoxOk 6
      ⟨23695, 24207, 1024, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_137 :
    pcp017_odBoxOk 6
      ⟨24207, 24719, 1024, 25, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_138 :
    pcp017_odBoxOk 6
      ⟨24719, 25231, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_139 :
    pcp017_odBoxOk 6
      ⟨25231, 25743, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_140 :
    pcp017_odBoxOk 6
      ⟨25743, 26255, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_141 :
    pcp017_odBoxOk 6
      ⟨26255, 26767, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_142 :
    pcp017_odBoxOk 6
      ⟨26767, 27279, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_143 :
    pcp017_odBoxOk 6
      ⟨27279, 27791, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_144 :
    pcp017_odBoxOk 6
      ⟨27791, 28815, 1024, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_145 :
    pcp017_odBoxOk 6
      ⟨28815, 29839, 1024, 20, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_146 :
    pcp017_odBoxOk 6
      ⟨29839, 30863, 1024, 19, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_147 :
    pcp017_odBoxOk 6
      ⟨30863, 31887, 1024, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_148 :
    pcp017_odBoxOk 6
      ⟨31887, 32911, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_149 :
    pcp017_odBoxOk 6
      ⟨32911, 33935, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_150 :
    pcp017_odBoxOk 6
      ⟨33935, 34959, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_151 :
    pcp017_odBoxOk 6
      ⟨34959, 35983, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_152 :
    pcp017_odBoxOk 6
      ⟨35983, 37007, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_153 :
    pcp017_odBoxOk 6
      ⟨37007, 38031, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_154 :
    pcp017_odBoxOk 6
      ⟨38031, 39055, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_155 :
    pcp017_odBoxOk 6
      ⟨39055, 40079, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_156 :
    pcp017_odBoxOk 6
      ⟨40079, 41103, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_157 :
    pcp017_odBoxOk 6
      ⟨41103, 42127, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_158 :
    pcp017_odBoxOk 6
      ⟨42127, 43151, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_159 :
    pcp017_odBoxOk 6
      ⟨43151, 44175, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_160 :
    pcp017_odBoxOk 6
      ⟨44175, 45199, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_161 :
    pcp017_odBoxOk 6
      ⟨45199, 47247, 1024, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od6_s1_162 :
    pcp017_odBoxOk 6
      ⟨47247, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp017_od6_s1_boxes_c0 : List OddFastBox :=
  [⟨7953, 7955, 1024, 47, 12, 1, false⟩, ⟨7955, 7959, 1024, 47, 12, 1, false⟩,
   ⟨7959, 7967, 1024, 41, 12, 1, false⟩, ⟨7967, 7983, 1024, 41, 13, 1, false⟩,
   ⟨7983, 7999, 1024, 41, 12, 1, false⟩, ⟨7999, 8015, 1024, 41, 11, 1, false⟩,
   ⟨8015, 8031, 1024, 41, 11, 1, false⟩, ⟨8031, 8047, 1024, 41, 11, 1, false⟩,
   ⟨8047, 8079, 1024, 41, 12, 1, false⟩, ⟨8079, 8111, 1024, 41, 11, 1, false⟩,
   ⟨8111, 8143, 1024, 41, 10, 1, false⟩, ⟨8143, 8175, 1024, 41, 10, 1, false⟩,
   ⟨8175, 8207, 1024, 41, 9, 1, false⟩, ⟨8207, 8239, 1024, 40, 9, 1, false⟩,
   ⟨8239, 8271, 1024, 40, 9, 1, false⟩, ⟨8271, 8303, 1024, 40, 9, 1, false⟩,
   ⟨8303, 8335, 1024, 40, 9, 1, false⟩, ⟨8335, 8399, 1024, 40, 11, 1, false⟩,
   ⟨8399, 8463, 1024, 40, 10, 1, false⟩, ⟨8463, 8527, 1024, 40, 9, 1, false⟩,
   ⟨8527, 8591, 1024, 40, 9, 1, false⟩, ⟨8591, 8655, 1024, 40, 9, 1, false⟩,
   ⟨8655, 8719, 1024, 40, 9, 1, false⟩, ⟨8719, 8783, 1024, 40, 8, 1, false⟩,
   ⟨8783, 8847, 1024, 40, 8, 1, false⟩, ⟨8847, 8911, 1024, 40, 8, 1, false⟩,
   ⟨8911, 8975, 1024, 40, 8, 1, false⟩, ⟨8975, 9039, 1024, 40, 8, 1, false⟩,
   ⟨9039, 9103, 1024, 40, 8, 1, false⟩, ⟨9103, 9167, 1024, 40, 7, 1, false⟩,
   ⟨9167, 9231, 1024, 40, 7, 1, false⟩, ⟨9231, 9295, 1024, 39, 7, 1, false⟩,
   ⟨9295, 9359, 1024, 39, 7, 1, false⟩, ⟨9359, 9423, 1024, 39, 7, 1, false⟩,
   ⟨9423, 9487, 1024, 39, 7, 1, false⟩, ⟨9487, 9551, 1024, 39, 7, 1, false⟩,
   ⟨9551, 9615, 1024, 39, 7, 1, false⟩, ⟨9615, 9679, 1024, 39, 7, 1, false⟩,
   ⟨9679, 9743, 1024, 39, 7, 1, false⟩, ⟨9743, 9807, 1024, 39, 7, 1, false⟩,
   ⟨9807, 9871, 1024, 39, 7, 1, false⟩, ⟨9871, 9935, 1024, 39, 7, 1, false⟩,
   ⟨9935, 9999, 1024, 39, 7, 1, false⟩, ⟨9999, 10063, 1024, 39, 7, 1, false⟩,
   ⟨10063, 10127, 1024, 39, 7, 1, false⟩, ⟨10127, 10191, 1024, 39, 7, 1, false⟩,
   ⟨10191, 10255, 1024, 39, 7, 1, false⟩, ⟨10255, 10319, 1024, 38, 7, 1, false⟩,
   ⟨10319, 10383, 1024, 38, 7, 1, false⟩, ⟨10383, 10447, 1024, 38, 7, 1, false⟩,
   ⟨10447, 10511, 1024, 38, 7, 1, false⟩, ⟨10511, 10575, 1024, 38, 7, 1, false⟩,
   ⟨10575, 10639, 1024, 38, 7, 1, false⟩, ⟨10639, 10703, 1024, 38, 7, 1, false⟩,
   ⟨10703, 10767, 1024, 38, 7, 1, false⟩, ⟨10767, 10831, 1024, 38, 7, 1, false⟩,
   ⟨10831, 10895, 1024, 38, 8, 1, false⟩, ⟨10895, 10959, 1024, 38, 8, 1, false⟩,
   ⟨10959, 11023, 1024, 38, 8, 1, false⟩, ⟨11023, 11087, 1024, 38, 8, 1, false⟩]
def pcp017_od6_s1_boxes_c1 : List OddFastBox :=
  [⟨11087, 11151, 1024, 38, 8, 1, false⟩, ⟨11151, 11215, 1024, 38, 9, 1, false⟩,
   ⟨11215, 11279, 1024, 38, 9, 1, false⟩, ⟨11279, 11343, 1024, 37, 9, 1, false⟩,
   ⟨11343, 11407, 1024, 37, 9, 1, false⟩, ⟨11407, 11471, 1024, 37, 9, 1, false⟩,
   ⟨11471, 11535, 1024, 37, 9, 1, false⟩, ⟨11535, 11599, 1024, 37, 11, 1, false⟩,
   ⟨11599, 11663, 1024, 37, 13, 1, false⟩, ⟨11663, 11695, 1024, 37, 8, 1, false⟩,
   ⟨11695, 11727, 1024, 37, 8, 1, false⟩, ⟨11727, 11759, 1024, 37, 8, 1, false⟩,
   ⟨11759, 11791, 1024, 37, 8, 1, false⟩, ⟨11791, 11823, 1024, 37, 8, 1, false⟩,
   ⟨11823, 11855, 1024, 37, 8, 1, false⟩, ⟨11855, 11887, 1024, 37, 8, 1, false⟩,
   ⟨11887, 11919, 1024, 37, 8, 1, false⟩, ⟨11919, 11951, 1024, 37, 8, 1, false⟩,
   ⟨11951, 11983, 1024, 37, 8, 1, false⟩, ⟨11983, 12047, 1024, 37, 11, 1, false⟩,
   ⟨12047, 12111, 1024, 37, 9, 1, false⟩, ⟨12111, 12175, 1024, 37, 9, 1, false⟩,
   ⟨12175, 12239, 1024, 37, 9, 1, false⟩, ⟨12239, 12303, 1024, 37, 9, 1, false⟩,
   ⟨12303, 12367, 1024, 36, 8, 1, false⟩, ⟨12367, 12431, 1024, 36, 8, 1, false⟩,
   ⟨12431, 12495, 1024, 36, 7, 1, false⟩, ⟨12495, 12559, 1024, 36, 7, 1, false⟩,
   ⟨12559, 12623, 1024, 36, 7, 1, false⟩, ⟨12623, 12687, 1024, 36, 7, 1, false⟩,
   ⟨12687, 12751, 1024, 36, 7, 1, false⟩, ⟨12751, 12815, 1024, 36, 7, 1, false⟩,
   ⟨12815, 12879, 1024, 36, 7, 1, false⟩, ⟨12879, 12943, 1024, 36, 7, 1, false⟩,
   ⟨12943, 13007, 1024, 36, 7, 1, false⟩, ⟨13007, 13071, 1024, 36, 7, 1, false⟩,
   ⟨13071, 13199, 1024, 36, 9, 1, false⟩, ⟨13199, 13327, 1024, 36, 7, 1, false⟩,
   ⟨13327, 13455, 1024, 35, 7, 1, false⟩, ⟨13455, 13583, 1024, 35, 7, 1, false⟩,
   ⟨13583, 13711, 1024, 35, 7, 1, false⟩, ⟨13711, 13839, 1024, 35, 7, 1, false⟩,
   ⟨13839, 13967, 1024, 35, 7, 1, false⟩, ⟨13967, 14095, 1024, 35, 6, 1, false⟩,
   ⟨14095, 14223, 1024, 35, 6, 1, false⟩, ⟨14223, 14351, 1024, 35, 6, 1, false⟩,
   ⟨14351, 14479, 1024, 34, 5, 1, false⟩, ⟨14479, 14607, 1024, 34, 5, 1, false⟩,
   ⟨14607, 14735, 1024, 34, 5, 1, false⟩, ⟨14735, 14863, 1024, 34, 5, 1, false⟩,
   ⟨14863, 14991, 1024, 34, 5, 1, false⟩, ⟨14991, 15247, 1024, 34, 7, 1, false⟩,
   ⟨15247, 15503, 1024, 34, 7, 1, false⟩, ⟨15503, 15759, 1024, 33, 7, 1, false⟩,
   ⟨15759, 16015, 1024, 33, 6, 1, false⟩, ⟨16015, 16271, 1024, 33, 6, 1, false⟩,
   ⟨16271, 16527, 1024, 33, 5, 1, false⟩, ⟨16527, 16783, 1024, 32, 5, 1, false⟩,
   ⟨16783, 17039, 1024, 32, 5, 1, false⟩, ⟨17039, 17295, 1024, 32, 5, 1, false⟩]
def pcp017_od6_s1_boxes_c2 : List OddFastBox :=
  [⟨17295, 17551, 1024, 32, 5, 1, false⟩, ⟨17551, 17807, 1024, 31, 5, 1, false⟩,
   ⟨17807, 18063, 1024, 31, 5, 1, false⟩, ⟨18063, 18319, 1024, 31, 5, 1, false⟩,
   ⟨18319, 18575, 1024, 31, 5, 1, false⟩, ⟨18575, 18831, 1024, 30, 5, 1, false⟩,
   ⟨18831, 19087, 1024, 30, 5, 1, false⟩, ⟨19087, 19599, 1024, 30, 7, 1, false⟩,
   ⟨19599, 20111, 1024, 29, 6, 1, false⟩, ⟨20111, 20623, 1024, 29, 5, 1, false⟩,
   ⟨20623, 21135, 1024, 28, 5, 1, false⟩, ⟨21135, 21647, 1024, 28, 5, 1, false⟩,
   ⟨21647, 22159, 1024, 27, 5, 1, false⟩, ⟨22159, 22671, 1024, 27, 5, 1, false⟩,
   ⟨22671, 23183, 1024, 26, 5, 1, false⟩, ⟨23183, 23695, 1024, 26, 5, 1, false⟩,
   ⟨23695, 24207, 1024, 25, 5, 1, false⟩, ⟨24207, 24719, 1024, 25, 7, 0, false⟩,
   ⟨24719, 25231, 1024, 24, 5, 0, false⟩, ⟨25231, 25743, 1024, 24, 5, 0, false⟩,
   ⟨25743, 26255, 1024, 23, 5, 0, false⟩, ⟨26255, 26767, 1024, 23, 5, 0, false⟩,
   ⟨26767, 27279, 1024, 22, 5, 0, false⟩, ⟨27279, 27791, 1024, 22, 5, 0, false⟩,
   ⟨27791, 28815, 1024, 21, 7, 1, false⟩, ⟨28815, 29839, 1024, 20, 5, 1, false⟩,
   ⟨29839, 30863, 1024, 19, 5, 1, false⟩, ⟨30863, 31887, 1024, 18, 6, 0, false⟩,
   ⟨31887, 32911, 1024, 17, 5, 0, false⟩, ⟨32911, 33935, 1024, 16, 5, 0, false⟩,
   ⟨33935, 34959, 1024, 15, 5, 0, false⟩, ⟨34959, 35983, 1024, 14, 5, 0, false⟩,
   ⟨35983, 37007, 1024, 13, 5, 0, false⟩, ⟨37007, 38031, 1024, 12, 5, 0, false⟩,
   ⟨38031, 39055, 1024, 11, 5, 0, false⟩, ⟨39055, 40079, 1024, 10, 4, 0, false⟩,
   ⟨40079, 41103, 1024, 9, 4, 0, false⟩, ⟨41103, 42127, 1024, 8, 4, 0, false⟩,
   ⟨42127, 43151, 1024, 7, 4, 0, false⟩, ⟨43151, 44175, 1024, 6, 4, 0, false⟩,
   ⟨44175, 45199, 1024, 5, 4, 0, false⟩, ⟨45199, 47247, 1024, 4, 4, 1, false⟩,
   ⟨47247, 49152, 1024, 2, 2, 0, false⟩]
def pcp017_od6_s1_boxes : List OddFastBox :=
  pcp017_od6_s1_boxes_c0 ++ pcp017_od6_s1_boxes_c1 ++ pcp017_od6_s1_boxes_c2
private theorem pcp017_od6_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 6 48 1 49152 1024
      11087 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 6 48 1 49152 1024
      7953 1024 (pcp017_od6_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_59 <|
  hr
private theorem pcp017_od6_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 6 48 1 49152 1024
      17295 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 6 48 1 49152 1024
      11087 1024 (pcp017_od6_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_119 <|
  hr
private theorem pcp017_od6_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 6 48 1 49152 1024
      17295 1024 pcp017_od6_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_139 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_140 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_141 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_142 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_143 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_144 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_145 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_146 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_147 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_148 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_149 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_150 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_151 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_152 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_153 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_154 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_155 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_156 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_157 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_158 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_159 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_160 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_161 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od6_s1_162 <|
  checkOddSegFast_nil (by decide)
theorem pcp017_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 6 48 1 49152 1024
      7953 1024 pcp017_od6_s1_boxes = true :=
  pcp017_od6_s1_ok_s0 <|
  pcp017_od6_s1_ok_s1 <|
  pcp017_od6_s1_ok_last

theorem pcp017_od6_s1 :
    OnRect 10340 10368 27670 27745 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 6
        7953 1024 49152 1024) :=
  pcp017_oddSeg 6 7953 1024 (by decide) 49152 1024 (by decide)
    pcp017_od6_s1_boxes rfl pcp017_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
