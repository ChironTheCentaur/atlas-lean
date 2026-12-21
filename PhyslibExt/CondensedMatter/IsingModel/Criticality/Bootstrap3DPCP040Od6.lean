/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP040Core

/-!
# Parent Odd Continuum Chunk 6 for `[1027/2000,103/200]x[101/80,509/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp040_od6_s0_0 :
    pcp040_odBoxOk 6
      ⟨112, 113, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp040_od6_s0_1 :
    pcp040_odBoxOk 6
      ⟨113, 114, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp040_od6_s0_2 :
    pcp040_odBoxOk 6
      ⟨228, 229, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp040_od6_s0_3 :
    pcp040_odBoxOk 6
      ⟨229, 230, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp040_od6_s0_4 :
    pcp040_odBoxOk 6
      ⟨230, 231, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp040_od6_s0_5 :
    pcp040_odBoxOk 6
      ⟨231, 232, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp040_od6_s0_6 :
    pcp040_odBoxOk 6
      ⟨232, 233, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp040_od6_s0_7 :
    pcp040_odBoxOk 6
      ⟨233, 234, 32, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp040_od6_s0_8 :
    pcp040_odBoxOk 6
      ⟨468, 469, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp040_od6_s0_9 :
    pcp040_odBoxOk 6
      ⟨469, 470, 64, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp040_od6_s0_10 :
    pcp040_odBoxOk 6
      ⟨470, 471, 64, 41, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp040_od6_s0_11 :
    pcp040_odBoxOk 6
      ⟨942, 943, 128, 41, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp040_od6_s0_12 :
    pcp040_odBoxOk 6
      ⟨943, 944, 128, 41, 15, 5, true⟩ = true := by
  decide +kernel
theorem pcp040_od6_s0_13 :
    pcp040_odBoxOk 6
      ⟨7552, 7553, 1024, 47, 15, 5, true⟩ = true := by
  decide +kernel
def pcp040_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 11, 1, true⟩, ⟨113, 114, 16, 41, 12, 1, true⟩,
   ⟨228, 229, 32, 41, 11, 1, true⟩, ⟨229, 230, 32, 41, 11, 1, true⟩,
   ⟨230, 231, 32, 41, 11, 1, true⟩, ⟨231, 232, 32, 41, 11, 1, true⟩,
   ⟨232, 233, 32, 41, 12, 1, true⟩, ⟨233, 234, 32, 41, 13, 1, true⟩,
   ⟨468, 469, 64, 41, 12, 1, true⟩, ⟨469, 470, 64, 41, 13, 1, true⟩,
   ⟨470, 471, 64, 41, 13, 4, true⟩, ⟨942, 943, 128, 41, 13, 4, true⟩,
   ⟨943, 944, 128, 41, 15, 5, true⟩, ⟨7552, 7553, 1024, 47, 15, 5, true⟩]
theorem pcp040_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp040_pPos pcp040_pNeg pcp040_pPosCol pcp040_pNegCol
      1027 1030 2525 2545 2000 6 48 1 7553 1024 112 16 pcp040_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp040_od6_s0 :
    OnRect 1027 1030 2525 2545 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp040_alpha 48 1 6
        112 16 7553 1024) :=
  pcp040_oddSeg 6 112 16 (by decide) 7553 1024 (by decide)
    pcp040_od6_s0_boxes rfl pcp040_od6_s0_ok

theorem pcp040_od6_s1_0 :
    pcp040_odBoxOk 6
      ⟨7713, 7715, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_1 :
    pcp040_odBoxOk 6
      ⟨7715, 7719, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_2 :
    pcp040_odBoxOk 6
      ⟨7719, 7727, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_3 :
    pcp040_odBoxOk 6
      ⟨7727, 7743, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_4 :
    pcp040_odBoxOk 6
      ⟨7743, 7759, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_5 :
    pcp040_odBoxOk 6
      ⟨7759, 7791, 1024, 41, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_6 :
    pcp040_odBoxOk 6
      ⟨7791, 7823, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_7 :
    pcp040_odBoxOk 6
      ⟨7823, 7855, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_8 :
    pcp040_odBoxOk 6
      ⟨7855, 7887, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_9 :
    pcp040_odBoxOk 6
      ⟨7887, 7919, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_10 :
    pcp040_odBoxOk 6
      ⟨7919, 7983, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_11 :
    pcp040_odBoxOk 6
      ⟨7983, 8047, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_12 :
    pcp040_odBoxOk 6
      ⟨8047, 8111, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_13 :
    pcp040_odBoxOk 6
      ⟨8111, 8175, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_14 :
    pcp040_odBoxOk 6
      ⟨8175, 8239, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_15 :
    pcp040_odBoxOk 6
      ⟨8239, 8303, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_16 :
    pcp040_odBoxOk 6
      ⟨8303, 8367, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_17 :
    pcp040_odBoxOk 6
      ⟨8367, 8431, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_18 :
    pcp040_odBoxOk 6
      ⟨8431, 8559, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_19 :
    pcp040_odBoxOk 6
      ⟨8559, 8687, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_20 :
    pcp040_odBoxOk 6
      ⟨8687, 8815, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_21 :
    pcp040_odBoxOk 6
      ⟨8815, 8943, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_22 :
    pcp040_odBoxOk 6
      ⟨8943, 9071, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_23 :
    pcp040_odBoxOk 6
      ⟨9071, 9199, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_24 :
    pcp040_odBoxOk 6
      ⟨9199, 9327, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_25 :
    pcp040_odBoxOk 6
      ⟨9327, 9455, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_26 :
    pcp040_odBoxOk 6
      ⟨9455, 9583, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_27 :
    pcp040_odBoxOk 6
      ⟨9583, 9711, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_28 :
    pcp040_odBoxOk 6
      ⟨9711, 9839, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_29 :
    pcp040_odBoxOk 6
      ⟨9839, 10095, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_30 :
    pcp040_odBoxOk 6
      ⟨10095, 10351, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_31 :
    pcp040_odBoxOk 6
      ⟨10351, 10607, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_32 :
    pcp040_odBoxOk 6
      ⟨10607, 10863, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_33 :
    pcp040_odBoxOk 6
      ⟨10863, 11119, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_34 :
    pcp040_odBoxOk 6
      ⟨11119, 11375, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_35 :
    pcp040_odBoxOk 6
      ⟨11375, 11631, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_36 :
    pcp040_odBoxOk 6
      ⟨11631, 11887, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_37 :
    pcp040_odBoxOk 6
      ⟨11887, 12143, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_38 :
    pcp040_odBoxOk 6
      ⟨12143, 12399, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_39 :
    pcp040_odBoxOk 6
      ⟨12399, 12655, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_40 :
    pcp040_odBoxOk 6
      ⟨12655, 12911, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_41 :
    pcp040_odBoxOk 6
      ⟨12911, 13167, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_42 :
    pcp040_odBoxOk 6
      ⟨13167, 13679, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_43 :
    pcp040_odBoxOk 6
      ⟨13679, 14191, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_44 :
    pcp040_odBoxOk 6
      ⟨14191, 14703, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_45 :
    pcp040_odBoxOk 6
      ⟨14703, 15215, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_46 :
    pcp040_odBoxOk 6
      ⟨15215, 15727, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_47 :
    pcp040_odBoxOk 6
      ⟨15727, 16239, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_48 :
    pcp040_odBoxOk 6
      ⟨16239, 16751, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_49 :
    pcp040_odBoxOk 6
      ⟨16751, 17263, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_50 :
    pcp040_odBoxOk 6
      ⟨17263, 17775, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_51 :
    pcp040_odBoxOk 6
      ⟨17775, 18287, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_52 :
    pcp040_odBoxOk 6
      ⟨18287, 18799, 1024, 31, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_53 :
    pcp040_odBoxOk 6
      ⟨18799, 19823, 1024, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_54 :
    pcp040_odBoxOk 6
      ⟨19823, 20847, 1024, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_55 :
    pcp040_odBoxOk 6
      ⟨20847, 21871, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_56 :
    pcp040_odBoxOk 6
      ⟨21871, 22895, 1024, 27, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_57 :
    pcp040_odBoxOk 6
      ⟨22895, 23919, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_58 :
    pcp040_odBoxOk 6
      ⟨23919, 24943, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_59 :
    pcp040_odBoxOk 6
      ⟨24943, 25967, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_60 :
    pcp040_odBoxOk 6
      ⟨25967, 26991, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_61 :
    pcp040_odBoxOk 6
      ⟨26991, 28015, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_62 :
    pcp040_odBoxOk 6
      ⟨28015, 29039, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_63 :
    pcp040_odBoxOk 6
      ⟨29039, 31087, 1024, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_64 :
    pcp040_odBoxOk 6
      ⟨31087, 33135, 1024, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_65 :
    pcp040_odBoxOk 6
      ⟨33135, 35183, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_66 :
    pcp040_odBoxOk 6
      ⟨35183, 37231, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_67 :
    pcp040_odBoxOk 6
      ⟨37231, 39279, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_68 :
    pcp040_odBoxOk 6
      ⟨39279, 41327, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_69 :
    pcp040_odBoxOk 6
      ⟨41327, 43375, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_70 :
    pcp040_odBoxOk 6
      ⟨43375, 45423, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od6_s1_71 :
    pcp040_odBoxOk 6
      ⟨45423, 49152, 1024, 4, 4, 1, false⟩ = true := by
  decide +kernel
def pcp040_od6_s1_boxes : List OddFastBox :=
  [⟨7713, 7715, 1024, 47, 13, 1, false⟩, ⟨7715, 7719, 1024, 47, 13, 1, false⟩,
   ⟨7719, 7727, 1024, 41, 13, 1, false⟩, ⟨7727, 7743, 1024, 41, 13, 1, false⟩,
   ⟨7743, 7759, 1024, 41, 12, 1, false⟩, ⟨7759, 7791, 1024, 41, 15, 1, false⟩,
   ⟨7791, 7823, 1024, 41, 11, 1, false⟩, ⟨7823, 7855, 1024, 41, 11, 1, false⟩,
   ⟨7855, 7887, 1024, 41, 10, 1, false⟩, ⟨7887, 7919, 1024, 41, 10, 1, false⟩,
   ⟨7919, 7983, 1024, 41, 13, 1, false⟩, ⟨7983, 8047, 1024, 41, 10, 1, false⟩,
   ⟨8047, 8111, 1024, 41, 9, 1, false⟩, ⟨8111, 8175, 1024, 41, 9, 1, false⟩,
   ⟨8175, 8239, 1024, 41, 9, 1, false⟩, ⟨8239, 8303, 1024, 40, 9, 1, false⟩,
   ⟨8303, 8367, 1024, 40, 8, 1, false⟩, ⟨8367, 8431, 1024, 40, 8, 1, false⟩,
   ⟨8431, 8559, 1024, 40, 10, 1, false⟩, ⟨8559, 8687, 1024, 40, 9, 1, false⟩,
   ⟨8687, 8815, 1024, 40, 8, 1, false⟩, ⟨8815, 8943, 1024, 40, 8, 1, false⟩,
   ⟨8943, 9071, 1024, 40, 7, 1, false⟩, ⟨9071, 9199, 1024, 40, 7, 1, false⟩,
   ⟨9199, 9327, 1024, 40, 7, 1, false⟩, ⟨9327, 9455, 1024, 39, 7, 1, false⟩,
   ⟨9455, 9583, 1024, 39, 7, 1, false⟩, ⟨9583, 9711, 1024, 39, 7, 1, false⟩,
   ⟨9711, 9839, 1024, 39, 7, 1, false⟩, ⟨9839, 10095, 1024, 39, 9, 1, false⟩,
   ⟨10095, 10351, 1024, 39, 8, 1, false⟩, ⟨10351, 10607, 1024, 38, 7, 1, false⟩,
   ⟨10607, 10863, 1024, 38, 7, 1, false⟩, ⟨10863, 11119, 1024, 38, 7, 1, false⟩,
   ⟨11119, 11375, 1024, 38, 6, 1, false⟩, ⟨11375, 11631, 1024, 37, 6, 1, false⟩,
   ⟨11631, 11887, 1024, 37, 6, 1, false⟩, ⟨11887, 12143, 1024, 37, 6, 1, false⟩,
   ⟨12143, 12399, 1024, 37, 5, 1, false⟩, ⟨12399, 12655, 1024, 36, 5, 1, false⟩,
   ⟨12655, 12911, 1024, 36, 5, 1, false⟩, ⟨12911, 13167, 1024, 36, 5, 1, false⟩,
   ⟨13167, 13679, 1024, 36, 7, 1, false⟩, ⟨13679, 14191, 1024, 35, 7, 1, false⟩,
   ⟨14191, 14703, 1024, 35, 6, 1, false⟩, ⟨14703, 15215, 1024, 34, 6, 1, false⟩,
   ⟨15215, 15727, 1024, 34, 5, 1, false⟩, ⟨15727, 16239, 1024, 33, 5, 1, false⟩,
   ⟨16239, 16751, 1024, 33, 5, 1, false⟩, ⟨16751, 17263, 1024, 32, 5, 1, false⟩,
   ⟨17263, 17775, 1024, 32, 5, 1, false⟩, ⟨17775, 18287, 1024, 31, 5, 1, false⟩,
   ⟨18287, 18799, 1024, 31, 4, 1, false⟩, ⟨18799, 19823, 1024, 30, 7, 1, false⟩,
   ⟨19823, 20847, 1024, 29, 6, 1, false⟩, ⟨20847, 21871, 1024, 28, 5, 1, false⟩,
   ⟨21871, 22895, 1024, 27, 7, 0, false⟩, ⟨22895, 23919, 1024, 26, 5, 0, false⟩,
   ⟨23919, 24943, 1024, 25, 5, 0, false⟩, ⟨24943, 25967, 1024, 24, 5, 0, false⟩,
   ⟨25967, 26991, 1024, 23, 5, 0, false⟩, ⟨26991, 28015, 1024, 22, 4, 0, false⟩,
   ⟨28015, 29039, 1024, 21, 4, 0, false⟩, ⟨29039, 31087, 1024, 20, 7, 1, false⟩,
   ⟨31087, 33135, 1024, 18, 6, 0, false⟩, ⟨33135, 35183, 1024, 16, 5, 0, false⟩,
   ⟨35183, 37231, 1024, 14, 5, 0, false⟩, ⟨37231, 39279, 1024, 12, 5, 0, false⟩,
   ⟨39279, 41327, 1024, 10, 5, 0, false⟩, ⟨41327, 43375, 1024, 8, 4, 0, false⟩,
   ⟨43375, 45423, 1024, 6, 4, 0, false⟩, ⟨45423, 49152, 1024, 4, 4, 1, false⟩]
theorem pcp040_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp040_pPos pcp040_pNeg pcp040_pPosCol pcp040_pNegCol
      1027 1030 2525 2545 2000 6 48 1 49152 1024 7713 1024 pcp040_od6_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od6_s1_71 <|
  checkOddSegFast_nil (by decide)

theorem pcp040_od6_s1 :
    OnRect 1027 1030 2525 2545 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp040_alpha 48 1 6
        7713 1024 49152 1024) :=
  pcp040_oddSeg 6 7713 1024 (by decide) 49152 1024 (by decide)
    pcp040_od6_s1_boxes rfl pcp040_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
