/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP072Core

/-!
# Parent Odd Continuum Chunk 7 for `[517/1000,324/625]x[67/50,27/20]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp072_od7_s0_0 :
    pcp072_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od7_s0_1 :
    pcp072_odBoxOk 7
      ⟨129, 130, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od7_s0_2 :
    pcp072_odBoxOk 7
      ⟨130, 131, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od7_s0_3 :
    pcp072_odBoxOk 7
      ⟨131, 132, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od7_s0_4 :
    pcp072_odBoxOk 7
      ⟨264, 265, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od7_s0_5 :
    pcp072_odBoxOk 7
      ⟨265, 266, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od7_s0_6 :
    pcp072_odBoxOk 7
      ⟨266, 267, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od7_s0_7 :
    pcp072_odBoxOk 7
      ⟨267, 268, 32, 40, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od7_s0_8 :
    pcp072_odBoxOk 7
      ⟨268, 269, 32, 40, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od7_s0_9 :
    pcp072_odBoxOk 7
      ⟨538, 539, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od7_s0_10 :
    pcp072_odBoxOk 7
      ⟨539, 540, 64, 40, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od7_s0_11 :
    pcp072_odBoxOk 7
      ⟨540, 541, 64, 40, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od7_s0_12 :
    pcp072_odBoxOk 7
      ⟨541, 542, 64, 40, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od7_s0_13 :
    pcp072_odBoxOk 7
      ⟨1084, 1085, 128, 40, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od7_s0_14 :
    pcp072_odBoxOk 7
      ⟨1085, 1086, 128, 40, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp072_od7_s0_15 :
    pcp072_odBoxOk 7
      ⟨2172, 2173, 256, 46, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp072_od7_s0_16 :
    pcp072_odBoxOk 7
      ⟨2173, 2174, 256, 46, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp072_od7_s0_17 :
    pcp072_odBoxOk 7
      ⟨8696, 8697, 1024, 46, 17, 4, true⟩ = true := by
  decide +kernel
def pcp072_od7_s0_boxes : List OddFastBox :=
  [⟨128, 129, 16, 40, 8, 1, true⟩, ⟨129, 130, 16, 40, 9, 1, true⟩,
   ⟨130, 131, 16, 40, 10, 1, true⟩, ⟨131, 132, 16, 40, 10, 1, true⟩,
   ⟨264, 265, 32, 40, 10, 1, true⟩, ⟨265, 266, 32, 40, 10, 1, true⟩,
   ⟨266, 267, 32, 40, 10, 1, true⟩, ⟨267, 268, 32, 40, 11, 1, true⟩,
   ⟨268, 269, 32, 40, 12, 1, true⟩, ⟨538, 539, 64, 40, 11, 1, true⟩,
   ⟨539, 540, 64, 40, 12, 1, true⟩, ⟨540, 541, 64, 40, 12, 1, true⟩,
   ⟨541, 542, 64, 40, 14, 1, true⟩, ⟨1084, 1085, 128, 40, 13, 1, true⟩,
   ⟨1085, 1086, 128, 40, 13, 4, true⟩, ⟨2172, 2173, 256, 46, 13, 4, true⟩,
   ⟨2173, 2174, 256, 46, 15, 4, true⟩, ⟨8696, 8697, 1024, 46, 17, 4, true⟩]
theorem pcp072_od7_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp072_pPos pcp072_pNeg pcp072_pPosCol pcp072_pNegCol
      2585 2592 6700 6750 5000 7 48 1 8697 1024 128 16 pcp072_od7_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp072_od7_s0 :
    OnRect 2585 2592 6700 6750 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp072_alpha 48 1 7
        128 16 8697 1024) :=
  pcp072_oddSeg 7 128 16 (by decide) 8697 1024 (by decide)
    pcp072_od7_s0_boxes rfl pcp072_od7_s0_ok

theorem pcp072_od7_s1_0 :
    pcp072_odBoxOk 7
      ⟨8777, 8779, 1024, 46, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_1 :
    pcp072_odBoxOk 7
      ⟨8779, 8783, 1024, 46, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_2 :
    pcp072_odBoxOk 7
      ⟨8783, 8791, 1024, 40, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_3 :
    pcp072_odBoxOk 7
      ⟨8791, 8799, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_4 :
    pcp072_odBoxOk 7
      ⟨8799, 8815, 1024, 40, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_5 :
    pcp072_odBoxOk 7
      ⟨8815, 8831, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_6 :
    pcp072_odBoxOk 7
      ⟨8831, 8847, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_7 :
    pcp072_odBoxOk 7
      ⟨8847, 8863, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_8 :
    pcp072_odBoxOk 7
      ⟨8863, 8895, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_9 :
    pcp072_odBoxOk 7
      ⟨8895, 8927, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_10 :
    pcp072_odBoxOk 7
      ⟨8927, 8959, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_11 :
    pcp072_odBoxOk 7
      ⟨8959, 8991, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_12 :
    pcp072_odBoxOk 7
      ⟨8991, 9023, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_13 :
    pcp072_odBoxOk 7
      ⟨9023, 9055, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_14 :
    pcp072_odBoxOk 7
      ⟨9055, 9087, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_15 :
    pcp072_odBoxOk 7
      ⟨9087, 9151, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_16 :
    pcp072_odBoxOk 7
      ⟨9151, 9215, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_17 :
    pcp072_odBoxOk 7
      ⟨9215, 9279, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_18 :
    pcp072_odBoxOk 7
      ⟨9279, 9343, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_19 :
    pcp072_odBoxOk 7
      ⟨9343, 9407, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_20 :
    pcp072_odBoxOk 7
      ⟨9407, 9471, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_21 :
    pcp072_odBoxOk 7
      ⟨9471, 9535, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_22 :
    pcp072_odBoxOk 7
      ⟨9535, 9599, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_23 :
    pcp072_odBoxOk 7
      ⟨9599, 9663, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_24 :
    pcp072_odBoxOk 7
      ⟨9663, 9727, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_25 :
    pcp072_odBoxOk 7
      ⟨9727, 9791, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_26 :
    pcp072_odBoxOk 7
      ⟨9791, 9919, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_27 :
    pcp072_odBoxOk 7
      ⟨9919, 10047, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_28 :
    pcp072_odBoxOk 7
      ⟨10047, 10175, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_29 :
    pcp072_odBoxOk 7
      ⟨10175, 10303, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_30 :
    pcp072_odBoxOk 7
      ⟨10303, 10431, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_31 :
    pcp072_odBoxOk 7
      ⟨10431, 10559, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_32 :
    pcp072_odBoxOk 7
      ⟨10559, 10687, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_33 :
    pcp072_odBoxOk 7
      ⟨10687, 10815, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_34 :
    pcp072_odBoxOk 7
      ⟨10815, 10943, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_35 :
    pcp072_odBoxOk 7
      ⟨10943, 11071, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_36 :
    pcp072_odBoxOk 7
      ⟨11071, 11199, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_37 :
    pcp072_odBoxOk 7
      ⟨11199, 11327, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_38 :
    pcp072_odBoxOk 7
      ⟨11327, 11455, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_39 :
    pcp072_odBoxOk 7
      ⟨11455, 11583, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_40 :
    pcp072_odBoxOk 7
      ⟨11583, 11839, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_41 :
    pcp072_odBoxOk 7
      ⟨11839, 12095, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_42 :
    pcp072_odBoxOk 7
      ⟨12095, 12351, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_43 :
    pcp072_odBoxOk 7
      ⟨12351, 12607, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_44 :
    pcp072_odBoxOk 7
      ⟨12607, 12863, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_45 :
    pcp072_odBoxOk 7
      ⟨12863, 13119, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_46 :
    pcp072_odBoxOk 7
      ⟨13119, 13375, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_47 :
    pcp072_odBoxOk 7
      ⟨13375, 13631, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_48 :
    pcp072_odBoxOk 7
      ⟨13631, 13887, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_49 :
    pcp072_odBoxOk 7
      ⟨13887, 14143, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_50 :
    pcp072_odBoxOk 7
      ⟨14143, 14399, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_51 :
    pcp072_odBoxOk 7
      ⟨14399, 14655, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_52 :
    pcp072_odBoxOk 7
      ⟨14655, 15167, 1024, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_53 :
    pcp072_odBoxOk 7
      ⟨15167, 15679, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_54 :
    pcp072_odBoxOk 7
      ⟨15679, 16191, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_55 :
    pcp072_odBoxOk 7
      ⟨16191, 16703, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_56 :
    pcp072_odBoxOk 7
      ⟨16703, 17215, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_57 :
    pcp072_odBoxOk 7
      ⟨17215, 17727, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_58 :
    pcp072_odBoxOk 7
      ⟨17727, 18239, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_59 :
    pcp072_odBoxOk 7
      ⟨18239, 18751, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_60 :
    pcp072_odBoxOk 7
      ⟨18751, 19263, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_61 :
    pcp072_odBoxOk 7
      ⟨19263, 19775, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_62 :
    pcp072_odBoxOk 7
      ⟨19775, 20799, 1024, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_63 :
    pcp072_odBoxOk 7
      ⟨20799, 21823, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_64 :
    pcp072_odBoxOk 7
      ⟨21823, 22847, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_65 :
    pcp072_odBoxOk 7
      ⟨22847, 23871, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_66 :
    pcp072_odBoxOk 7
      ⟨23871, 24895, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_67 :
    pcp072_odBoxOk 7
      ⟨24895, 25919, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_68 :
    pcp072_odBoxOk 7
      ⟨25919, 26943, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_69 :
    pcp072_odBoxOk 7
      ⟨26943, 27967, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_70 :
    pcp072_odBoxOk 7
      ⟨27967, 28991, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_71 :
    pcp072_odBoxOk 7
      ⟨28991, 31039, 1024, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_72 :
    pcp072_odBoxOk 7
      ⟨31039, 33087, 1024, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_73 :
    pcp072_odBoxOk 7
      ⟨33087, 35135, 1024, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_74 :
    pcp072_odBoxOk 7
      ⟨35135, 37183, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_75 :
    pcp072_odBoxOk 7
      ⟨37183, 39231, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_76 :
    pcp072_odBoxOk 7
      ⟨39231, 41279, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_77 :
    pcp072_odBoxOk 7
      ⟨41279, 43327, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_78 :
    pcp072_odBoxOk 7
      ⟨43327, 45375, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od7_s1_79 :
    pcp072_odBoxOk 7
      ⟨45375, 49152, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp072_od7_s1_boxes : List OddFastBox :=
  [⟨8777, 8779, 1024, 46, 15, 2, false⟩, ⟨8779, 8783, 1024, 46, 15, 1, false⟩,
   ⟨8783, 8791, 1024, 40, 14, 1, false⟩, ⟨8791, 8799, 1024, 40, 13, 1, false⟩,
   ⟨8799, 8815, 1024, 40, 14, 1, false⟩, ⟨8815, 8831, 1024, 40, 12, 1, false⟩,
   ⟨8831, 8847, 1024, 40, 12, 1, false⟩, ⟨8847, 8863, 1024, 40, 11, 1, false⟩,
   ⟨8863, 8895, 1024, 40, 13, 1, false⟩, ⟨8895, 8927, 1024, 40, 11, 1, false⟩,
   ⟨8927, 8959, 1024, 40, 10, 1, false⟩, ⟨8959, 8991, 1024, 40, 10, 1, false⟩,
   ⟨8991, 9023, 1024, 40, 10, 1, false⟩, ⟨9023, 9055, 1024, 40, 10, 1, false⟩,
   ⟨9055, 9087, 1024, 40, 9, 1, false⟩, ⟨9087, 9151, 1024, 40, 11, 1, false⟩,
   ⟨9151, 9215, 1024, 40, 10, 1, false⟩, ⟨9215, 9279, 1024, 40, 9, 1, false⟩,
   ⟨9279, 9343, 1024, 39, 9, 1, false⟩, ⟨9343, 9407, 1024, 39, 9, 1, false⟩,
   ⟨9407, 9471, 1024, 39, 8, 1, false⟩, ⟨9471, 9535, 1024, 39, 8, 1, false⟩,
   ⟨9535, 9599, 1024, 39, 8, 1, false⟩, ⟨9599, 9663, 1024, 39, 8, 1, false⟩,
   ⟨9663, 9727, 1024, 39, 8, 1, false⟩, ⟨9727, 9791, 1024, 39, 8, 1, false⟩,
   ⟨9791, 9919, 1024, 39, 10, 1, false⟩, ⟨9919, 10047, 1024, 39, 9, 1, false⟩,
   ⟨10047, 10175, 1024, 39, 8, 1, false⟩, ⟨10175, 10303, 1024, 39, 8, 1, false⟩,
   ⟨10303, 10431, 1024, 38, 8, 1, false⟩, ⟨10431, 10559, 1024, 38, 8, 1, false⟩,
   ⟨10559, 10687, 1024, 38, 7, 1, false⟩, ⟨10687, 10815, 1024, 38, 7, 1, false⟩,
   ⟨10815, 10943, 1024, 38, 7, 1, false⟩, ⟨10943, 11071, 1024, 38, 7, 1, false⟩,
   ⟨11071, 11199, 1024, 38, 7, 1, false⟩, ⟨11199, 11327, 1024, 38, 6, 1, false⟩,
   ⟨11327, 11455, 1024, 37, 6, 1, false⟩, ⟨11455, 11583, 1024, 37, 6, 1, false⟩,
   ⟨11583, 11839, 1024, 37, 9, 1, false⟩, ⟨11839, 12095, 1024, 37, 8, 1, false⟩,
   ⟨12095, 12351, 1024, 37, 7, 1, false⟩, ⟨12351, 12607, 1024, 36, 7, 1, false⟩,
   ⟨12607, 12863, 1024, 36, 7, 1, false⟩, ⟨12863, 13119, 1024, 36, 6, 1, false⟩,
   ⟨13119, 13375, 1024, 36, 6, 1, false⟩, ⟨13375, 13631, 1024, 35, 6, 1, false⟩,
   ⟨13631, 13887, 1024, 35, 6, 1, false⟩, ⟨13887, 14143, 1024, 35, 6, 1, false⟩,
   ⟨14143, 14399, 1024, 35, 6, 1, false⟩, ⟨14399, 14655, 1024, 34, 6, 1, false⟩,
   ⟨14655, 15167, 1024, 34, 8, 1, false⟩, ⟨15167, 15679, 1024, 34, 7, 1, false⟩,
   ⟨15679, 16191, 1024, 33, 6, 1, false⟩, ⟨16191, 16703, 1024, 33, 6, 1, false⟩,
   ⟨16703, 17215, 1024, 32, 6, 1, false⟩, ⟨17215, 17727, 1024, 32, 6, 1, false⟩,
   ⟨17727, 18239, 1024, 31, 5, 1, false⟩, ⟨18239, 18751, 1024, 31, 5, 1, false⟩,
   ⟨18751, 19263, 1024, 30, 5, 1, false⟩, ⟨19263, 19775, 1024, 30, 5, 1, false⟩,
   ⟨19775, 20799, 1024, 29, 8, 1, false⟩, ⟨20799, 21823, 1024, 28, 6, 1, false⟩,
   ⟨21823, 22847, 1024, 27, 6, 1, false⟩, ⟨22847, 23871, 1024, 26, 6, 0, false⟩,
   ⟨23871, 24895, 1024, 25, 6, 0, false⟩, ⟨24895, 25919, 1024, 24, 5, 0, false⟩,
   ⟨25919, 26943, 1024, 23, 5, 0, false⟩, ⟨26943, 27967, 1024, 22, 5, 0, false⟩,
   ⟨27967, 28991, 1024, 21, 4, 0, false⟩, ⟨28991, 31039, 1024, 20, 7, 1, false⟩,
   ⟨31039, 33087, 1024, 18, 6, 0, false⟩, ⟨33087, 35135, 1024, 16, 6, 0, false⟩,
   ⟨35135, 37183, 1024, 14, 5, 0, false⟩, ⟨37183, 39231, 1024, 12, 5, 0, false⟩,
   ⟨39231, 41279, 1024, 10, 5, 0, false⟩, ⟨41279, 43327, 1024, 8, 4, 0, false⟩,
   ⟨43327, 45375, 1024, 6, 4, 0, false⟩, ⟨45375, 49152, 1024, 4, 4, 0, false⟩]
theorem pcp072_od7_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp072_pPos pcp072_pNeg pcp072_pPosCol pcp072_pNegCol
      2585 2592 6700 6750 5000 7 48 1 49152 1024 8777 1024 pcp072_od7_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od7_s1_79 <|
  checkOddSegFast_nil (by decide)

theorem pcp072_od7_s1 :
    OnRect 2585 2592 6700 6750 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp072_alpha 48 1 7
        8777 1024 49152 1024) :=
  pcp072_oddSeg 7 8777 1024 (by decide) 49152 1024 (by decide)
    pcp072_od7_s1_boxes rfl pcp072_od7_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
