/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP100Core

/-!
# Parent Odd Continuum Chunk 5 for `[64/125,1027/2000]x[129/100,13/10]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp100_od5_s0_0 :
    pcp100_odBoxOk 5
      ⟨96, 97, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od5_s0_1 :
    pcp100_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od5_s0_2 :
    pcp100_odBoxOk 5
      ⟨98, 99, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od5_s0_3 :
    pcp100_odBoxOk 5
      ⟨198, 199, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od5_s0_4 :
    pcp100_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od5_s0_5 :
    pcp100_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od5_s0_6 :
    pcp100_odBoxOk 5
      ⟨402, 403, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od5_s0_7 :
    pcp100_odBoxOk 5
      ⟨806, 807, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od5_s0_8 :
    pcp100_odBoxOk 5
      ⟨807, 808, 128, 42, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp100_od5_s0_9 :
    pcp100_odBoxOk 5
      ⟨6464, 6465, 1024, 48, 14, 4, true⟩ = true := by
  decide +kernel
def pcp100_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 9, 1, true⟩, ⟨97, 98, 16, 42, 10, 1, true⟩, ⟨98, 99, 16, 42, 11, 1, true⟩,
   ⟨198, 199, 32, 42, 10, 1, true⟩, ⟨199, 200, 32, 42, 11, 1, true⟩,
   ⟨200, 201, 32, 42, 12, 1, true⟩, ⟨402, 403, 64, 42, 12, 1, true⟩,
   ⟨806, 807, 128, 42, 13, 1, true⟩, ⟨807, 808, 128, 42, 14, 4, true⟩,
   ⟨6464, 6465, 1024, 48, 14, 4, true⟩]
theorem pcp100_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp100_pPos pcp100_pNeg pcp100_pPosCol pcp100_pNegCol
      1024 1027 2580 2600 2000 5 48 1 6465 1024 96 16 pcp100_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp100_od5_s0 :
    OnRect 1024 1027 2580 2600 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp100_alpha 48 1 5
        96 16 6465 1024) :=
  pcp100_oddSeg 5 96 16 (by decide) 6465 1024 (by decide)
    pcp100_od5_s0_boxes rfl pcp100_od5_s0_ok

theorem pcp100_od5_s1_0 :
    pcp100_odBoxOk 5
      ⟨7345, 7347, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_1 :
    pcp100_odBoxOk 5
      ⟨7347, 7351, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_2 :
    pcp100_odBoxOk 5
      ⟨7351, 7359, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_3 :
    pcp100_odBoxOk 5
      ⟨7359, 7375, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_4 :
    pcp100_odBoxOk 5
      ⟨7375, 7391, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_5 :
    pcp100_odBoxOk 5
      ⟨7391, 7407, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_6 :
    pcp100_odBoxOk 5
      ⟨7407, 7439, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_7 :
    pcp100_odBoxOk 5
      ⟨7439, 7471, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_8 :
    pcp100_odBoxOk 5
      ⟨7471, 7503, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_9 :
    pcp100_odBoxOk 5
      ⟨7503, 7535, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_10 :
    pcp100_odBoxOk 5
      ⟨7535, 7567, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_11 :
    pcp100_odBoxOk 5
      ⟨7567, 7599, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_12 :
    pcp100_odBoxOk 5
      ⟨7599, 7631, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_13 :
    pcp100_odBoxOk 5
      ⟨7631, 7695, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_14 :
    pcp100_odBoxOk 5
      ⟨7695, 7759, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_15 :
    pcp100_odBoxOk 5
      ⟨7759, 7823, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_16 :
    pcp100_odBoxOk 5
      ⟨7823, 7887, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_17 :
    pcp100_odBoxOk 5
      ⟨7887, 7951, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_18 :
    pcp100_odBoxOk 5
      ⟨7951, 8015, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_19 :
    pcp100_odBoxOk 5
      ⟨8015, 8079, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_20 :
    pcp100_odBoxOk 5
      ⟨8079, 8143, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_21 :
    pcp100_odBoxOk 5
      ⟨8143, 8207, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_22 :
    pcp100_odBoxOk 5
      ⟨8207, 8335, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_23 :
    pcp100_odBoxOk 5
      ⟨8335, 8463, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_24 :
    pcp100_odBoxOk 5
      ⟨8463, 8591, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_25 :
    pcp100_odBoxOk 5
      ⟨8591, 8719, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_26 :
    pcp100_odBoxOk 5
      ⟨8719, 8847, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_27 :
    pcp100_odBoxOk 5
      ⟨8847, 8975, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_28 :
    pcp100_odBoxOk 5
      ⟨8975, 9103, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_29 :
    pcp100_odBoxOk 5
      ⟨9103, 9231, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_30 :
    pcp100_odBoxOk 5
      ⟨9231, 9359, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_31 :
    pcp100_odBoxOk 5
      ⟨9359, 9487, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_32 :
    pcp100_odBoxOk 5
      ⟨9487, 9615, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_33 :
    pcp100_odBoxOk 5
      ⟨9615, 9871, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_34 :
    pcp100_odBoxOk 5
      ⟨9871, 10127, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_35 :
    pcp100_odBoxOk 5
      ⟨10127, 10383, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_36 :
    pcp100_odBoxOk 5
      ⟨10383, 10639, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_37 :
    pcp100_odBoxOk 5
      ⟨10639, 10895, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_38 :
    pcp100_odBoxOk 5
      ⟨10895, 11151, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_39 :
    pcp100_odBoxOk 5
      ⟨11151, 11407, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_40 :
    pcp100_odBoxOk 5
      ⟨11407, 11663, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_41 :
    pcp100_odBoxOk 5
      ⟨11663, 11919, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_42 :
    pcp100_odBoxOk 5
      ⟨11919, 12175, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_43 :
    pcp100_odBoxOk 5
      ⟨12175, 12431, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_44 :
    pcp100_odBoxOk 5
      ⟨12431, 12687, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_45 :
    pcp100_odBoxOk 5
      ⟨12687, 12943, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_46 :
    pcp100_odBoxOk 5
      ⟨12943, 13199, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_47 :
    pcp100_odBoxOk 5
      ⟨13199, 13711, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_48 :
    pcp100_odBoxOk 5
      ⟨13711, 14223, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_49 :
    pcp100_odBoxOk 5
      ⟨14223, 14735, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_50 :
    pcp100_odBoxOk 5
      ⟨14735, 15247, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_51 :
    pcp100_odBoxOk 5
      ⟨15247, 15759, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_52 :
    pcp100_odBoxOk 5
      ⟨15759, 16271, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_53 :
    pcp100_odBoxOk 5
      ⟨16271, 16783, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_54 :
    pcp100_odBoxOk 5
      ⟨16783, 17295, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_55 :
    pcp100_odBoxOk 5
      ⟨17295, 17807, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_56 :
    pcp100_odBoxOk 5
      ⟨17807, 18319, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_57 :
    pcp100_odBoxOk 5
      ⟨18319, 18831, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_58 :
    pcp100_odBoxOk 5
      ⟨18831, 19343, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_59 :
    pcp100_odBoxOk 5
      ⟨19343, 19855, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_60 :
    pcp100_odBoxOk 5
      ⟨19855, 20879, 1024, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_61 :
    pcp100_odBoxOk 5
      ⟨20879, 21903, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_62 :
    pcp100_odBoxOk 5
      ⟨21903, 22927, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_63 :
    pcp100_odBoxOk 5
      ⟨22927, 23951, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_64 :
    pcp100_odBoxOk 5
      ⟨23951, 24975, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_65 :
    pcp100_odBoxOk 5
      ⟨24975, 25999, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_66 :
    pcp100_odBoxOk 5
      ⟨25999, 27023, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_67 :
    pcp100_odBoxOk 5
      ⟨27023, 28047, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_68 :
    pcp100_odBoxOk 5
      ⟨28047, 29071, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_69 :
    pcp100_odBoxOk 5
      ⟨29071, 30095, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_70 :
    pcp100_odBoxOk 5
      ⟨30095, 31119, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_71 :
    pcp100_odBoxOk 5
      ⟨31119, 32143, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_72 :
    pcp100_odBoxOk 5
      ⟨32143, 33167, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_73 :
    pcp100_odBoxOk 5
      ⟨33167, 35215, 1024, 16, 10, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_74 :
    pcp100_odBoxOk 5
      ⟨35215, 37263, 1024, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_75 :
    pcp100_odBoxOk 5
      ⟨37263, 39311, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_76 :
    pcp100_odBoxOk 5
      ⟨39311, 41359, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_77 :
    pcp100_odBoxOk 5
      ⟨41359, 43407, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_78 :
    pcp100_odBoxOk 5
      ⟨43407, 45455, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_79 :
    pcp100_odBoxOk 5
      ⟨90910, 94607, 2048, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od5_s1_80 :
    pcp100_odBoxOk 5
      ⟨94607, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp100_od5_s1_boxes_c0 : List OddFastBox :=
  [⟨7345, 7347, 1024, 47, 13, 1, false⟩, ⟨7347, 7351, 1024, 47, 13, 1, false⟩,
   ⟨7351, 7359, 1024, 41, 13, 1, false⟩, ⟨7359, 7375, 1024, 41, 13, 1, false⟩,
   ⟨7375, 7391, 1024, 41, 12, 1, false⟩, ⟨7391, 7407, 1024, 41, 11, 1, false⟩,
   ⟨7407, 7439, 1024, 41, 14, 1, false⟩, ⟨7439, 7471, 1024, 41, 12, 1, false⟩,
   ⟨7471, 7503, 1024, 41, 11, 1, false⟩, ⟨7503, 7535, 1024, 41, 10, 1, false⟩,
   ⟨7535, 7567, 1024, 41, 10, 1, false⟩, ⟨7567, 7599, 1024, 41, 10, 1, false⟩,
   ⟨7599, 7631, 1024, 41, 9, 1, false⟩, ⟨7631, 7695, 1024, 41, 12, 1, false⟩,
   ⟨7695, 7759, 1024, 41, 10, 1, false⟩, ⟨7759, 7823, 1024, 41, 9, 1, false⟩,
   ⟨7823, 7887, 1024, 41, 9, 1, false⟩, ⟨7887, 7951, 1024, 41, 9, 1, false⟩,
   ⟨7951, 8015, 1024, 41, 8, 1, false⟩, ⟨8015, 8079, 1024, 41, 8, 1, false⟩,
   ⟨8079, 8143, 1024, 41, 8, 1, false⟩, ⟨8143, 8207, 1024, 41, 8, 1, false⟩,
   ⟨8207, 8335, 1024, 40, 10, 1, false⟩, ⟨8335, 8463, 1024, 40, 9, 1, false⟩,
   ⟨8463, 8591, 1024, 40, 8, 1, false⟩, ⟨8591, 8719, 1024, 40, 8, 1, false⟩,
   ⟨8719, 8847, 1024, 40, 7, 1, false⟩, ⟨8847, 8975, 1024, 40, 7, 1, false⟩,
   ⟨8975, 9103, 1024, 40, 7, 1, false⟩, ⟨9103, 9231, 1024, 40, 7, 1, false⟩,
   ⟨9231, 9359, 1024, 39, 6, 1, false⟩, ⟨9359, 9487, 1024, 39, 6, 1, false⟩,
   ⟨9487, 9615, 1024, 39, 6, 1, false⟩, ⟨9615, 9871, 1024, 39, 8, 1, false⟩,
   ⟨9871, 10127, 1024, 39, 7, 1, false⟩, ⟨10127, 10383, 1024, 39, 7, 1, false⟩,
   ⟨10383, 10639, 1024, 38, 7, 1, false⟩, ⟨10639, 10895, 1024, 38, 6, 1, false⟩,
   ⟨10895, 11151, 1024, 38, 6, 1, false⟩, ⟨11151, 11407, 1024, 38, 6, 1, false⟩,
   ⟨11407, 11663, 1024, 37, 6, 1, false⟩, ⟨11663, 11919, 1024, 37, 6, 1, false⟩,
   ⟨11919, 12175, 1024, 37, 5, 1, false⟩, ⟨12175, 12431, 1024, 37, 5, 1, false⟩,
   ⟨12431, 12687, 1024, 36, 5, 1, false⟩, ⟨12687, 12943, 1024, 36, 5, 1, false⟩,
   ⟨12943, 13199, 1024, 36, 5, 1, false⟩, ⟨13199, 13711, 1024, 36, 7, 1, false⟩,
   ⟨13711, 14223, 1024, 35, 7, 1, false⟩, ⟨14223, 14735, 1024, 35, 6, 1, false⟩,
   ⟨14735, 15247, 1024, 34, 6, 1, false⟩, ⟨15247, 15759, 1024, 34, 5, 1, false⟩,
   ⟨15759, 16271, 1024, 33, 5, 1, false⟩, ⟨16271, 16783, 1024, 33, 5, 1, false⟩,
   ⟨16783, 17295, 1024, 32, 5, 1, false⟩, ⟨17295, 17807, 1024, 32, 5, 1, false⟩,
   ⟨17807, 18319, 1024, 31, 5, 1, false⟩, ⟨18319, 18831, 1024, 31, 5, 1, false⟩,
   ⟨18831, 19343, 1024, 30, 6, 0, false⟩, ⟨19343, 19855, 1024, 30, 6, 0, false⟩]
def pcp100_od5_s1_boxes_c1 : List OddFastBox :=
  [⟨19855, 20879, 1024, 29, 8, 1, false⟩, ⟨20879, 21903, 1024, 28, 6, 1, false⟩,
   ⟨21903, 22927, 1024, 27, 6, 1, false⟩, ⟨22927, 23951, 1024, 26, 6, 0, false⟩,
   ⟨23951, 24975, 1024, 25, 6, 0, false⟩, ⟨24975, 25999, 1024, 24, 5, 0, false⟩,
   ⟨25999, 27023, 1024, 23, 5, 0, false⟩, ⟨27023, 28047, 1024, 22, 5, 0, false⟩,
   ⟨28047, 29071, 1024, 21, 5, 0, false⟩, ⟨29071, 30095, 1024, 20, 4, 0, false⟩,
   ⟨30095, 31119, 1024, 19, 4, 0, false⟩, ⟨31119, 32143, 1024, 18, 4, 0, false⟩,
   ⟨32143, 33167, 1024, 17, 4, 0, false⟩, ⟨33167, 35215, 1024, 16, 10, 0, false⟩,
   ⟨35215, 37263, 1024, 14, 6, 0, false⟩, ⟨37263, 39311, 1024, 12, 5, 0, false⟩,
   ⟨39311, 41359, 1024, 10, 5, 0, false⟩, ⟨41359, 43407, 1024, 8, 5, 0, false⟩,
   ⟨43407, 45455, 1024, 6, 4, 0, false⟩, ⟨90910, 94607, 2048, 4, 4, 0, false⟩,
   ⟨94607, 98304, 2048, 2, 2, 0, false⟩]
def pcp100_od5_s1_boxes : List OddFastBox :=
  pcp100_od5_s1_boxes_c0 ++ pcp100_od5_s1_boxes_c1
private theorem pcp100_od5_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp100_pPos pcp100_pNeg pcp100_pPosCol pcp100_pNegCol
      1024 1027 2580 2600 2000 5 48 1 98304 2048
      19855 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp100_pPos pcp100_pNeg pcp100_pPosCol pcp100_pNegCol
      1024 1027 2580 2600 2000 5 48 1 98304 2048
      7345 1024 (pcp100_od5_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_59 <|
  hr
private theorem pcp100_od5_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp100_pPos pcp100_pNeg pcp100_pPosCol pcp100_pNegCol
      1024 1027 2580 2600 2000 5 48 1 98304 2048
      19855 1024 pcp100_od5_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od5_s1_80 <|
  checkOddSegFast_nil (by decide)
theorem pcp100_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp100_pPos pcp100_pNeg pcp100_pPosCol pcp100_pNegCol
      1024 1027 2580 2600 2000 5 48 1 98304 2048
      7345 1024 pcp100_od5_s1_boxes = true :=
  pcp100_od5_s1_ok_s0 <|
  pcp100_od5_s1_ok_last

theorem pcp100_od5_s1 :
    OnRect 1024 1027 2580 2600 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp100_alpha 48 1 5
        7345 1024 98304 2048) :=
  pcp100_oddSeg 5 7345 1024 (by decide) 98304 2048 (by decide)
    pcp100_od5_s1_boxes rfl pcp100_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
