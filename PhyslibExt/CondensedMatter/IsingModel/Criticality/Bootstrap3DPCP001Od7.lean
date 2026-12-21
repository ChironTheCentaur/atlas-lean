/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP001Core

/-!
# Parent Odd Continuum Chunk 7 for `[103/200,517/1000]x[32/25,129/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp001_od7_s0_0 :
    pcp001_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od7_s0_1 :
    pcp001_odBoxOk 7
      ⟨129, 130, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od7_s0_2 :
    pcp001_odBoxOk 7
      ⟨130, 131, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od7_s0_3 :
    pcp001_odBoxOk 7
      ⟨131, 132, 16, 40, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od7_s0_4 :
    pcp001_odBoxOk 7
      ⟨264, 265, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od7_s0_5 :
    pcp001_odBoxOk 7
      ⟨265, 266, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od7_s0_6 :
    pcp001_odBoxOk 7
      ⟨266, 267, 32, 40, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od7_s0_7 :
    pcp001_odBoxOk 7
      ⟨534, 535, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od7_s0_8 :
    pcp001_odBoxOk 7
      ⟨535, 536, 64, 40, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od7_s0_9 :
    pcp001_odBoxOk 7
      ⟨2144, 2145, 256, 46, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od7_s0_10 :
    pcp001_odBoxOk 7
      ⟨4290, 4291, 512, 46, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp001_od7_s0_11 :
    pcp001_odBoxOk 7
      ⟨8582, 8583, 1024, 46, 16, 5, true⟩ = true := by
  decide +kernel
def pcp001_od7_s0_boxes : List OddFastBox :=
  [⟨128, 129, 16, 40, 8, 1, true⟩, ⟨129, 130, 16, 40, 9, 1, true⟩,
   ⟨130, 131, 16, 40, 10, 1, true⟩, ⟨131, 132, 16, 40, 12, 1, true⟩,
   ⟨264, 265, 32, 40, 10, 1, true⟩, ⟨265, 266, 32, 40, 10, 1, true⟩,
   ⟨266, 267, 32, 40, 12, 1, true⟩, ⟨534, 535, 64, 40, 11, 1, true⟩,
   ⟨535, 536, 64, 40, 14, 1, true⟩, ⟨2144, 2145, 256, 46, 14, 1, true⟩,
   ⟨4290, 4291, 512, 46, 13, 4, true⟩, ⟨8582, 8583, 1024, 46, 16, 5, true⟩]
theorem pcp001_od7_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp001_pPos pcp001_pNeg pcp001_pPosCol pcp001_pNegCol
      515 517 1280 1290 1000 7 48 1 8583 1024 128 16 pcp001_od7_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp001_od7_s0 :
    OnRect 515 517 1280 1290 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp001_alpha 48 1 7
        128 16 8583 1024) :=
  pcp001_oddSeg 7 128 16 (by decide) 8583 1024 (by decide)
    pcp001_od7_s0_boxes rfl pcp001_od7_s0_ok

theorem pcp001_od7_s1_0 :
    pcp001_odBoxOk 7
      ⟨8903, 8905, 1024, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_1 :
    pcp001_odBoxOk 7
      ⟨8905, 8909, 1024, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_2 :
    pcp001_odBoxOk 7
      ⟨8909, 8917, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_3 :
    pcp001_odBoxOk 7
      ⟨8917, 8933, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_4 :
    pcp001_odBoxOk 7
      ⟨8933, 8965, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_5 :
    pcp001_odBoxOk 7
      ⟨8965, 8997, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_6 :
    pcp001_odBoxOk 7
      ⟨8997, 9029, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_7 :
    pcp001_odBoxOk 7
      ⟨9029, 9061, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_8 :
    pcp001_odBoxOk 7
      ⟨9061, 9093, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_9 :
    pcp001_odBoxOk 7
      ⟨9093, 9157, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_10 :
    pcp001_odBoxOk 7
      ⟨9157, 9221, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_11 :
    pcp001_odBoxOk 7
      ⟨9221, 9285, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_12 :
    pcp001_odBoxOk 7
      ⟨9285, 9349, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_13 :
    pcp001_odBoxOk 7
      ⟨9349, 9413, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_14 :
    pcp001_odBoxOk 7
      ⟨9413, 9477, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_15 :
    pcp001_odBoxOk 7
      ⟨9477, 9541, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_16 :
    pcp001_odBoxOk 7
      ⟨9541, 9605, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_17 :
    pcp001_odBoxOk 7
      ⟨9605, 9669, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_18 :
    pcp001_odBoxOk 7
      ⟨9669, 9733, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_19 :
    pcp001_odBoxOk 7
      ⟨9733, 9861, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_20 :
    pcp001_odBoxOk 7
      ⟨9861, 9989, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_21 :
    pcp001_odBoxOk 7
      ⟨9989, 10117, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_22 :
    pcp001_odBoxOk 7
      ⟨10117, 10245, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_23 :
    pcp001_odBoxOk 7
      ⟨10245, 10373, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_24 :
    pcp001_odBoxOk 7
      ⟨10373, 10501, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_25 :
    pcp001_odBoxOk 7
      ⟨10501, 10629, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_26 :
    pcp001_odBoxOk 7
      ⟨10629, 10757, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_27 :
    pcp001_odBoxOk 7
      ⟨10757, 10885, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_28 :
    pcp001_odBoxOk 7
      ⟨10885, 11013, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_29 :
    pcp001_odBoxOk 7
      ⟨11013, 11141, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_30 :
    pcp001_odBoxOk 7
      ⟨11141, 11269, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_31 :
    pcp001_odBoxOk 7
      ⟨11269, 11397, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_32 :
    pcp001_odBoxOk 7
      ⟨11397, 11525, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_33 :
    pcp001_odBoxOk 7
      ⟨11525, 11781, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_34 :
    pcp001_odBoxOk 7
      ⟨11781, 12037, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_35 :
    pcp001_odBoxOk 7
      ⟨12037, 12293, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_36 :
    pcp001_odBoxOk 7
      ⟨12293, 12549, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_37 :
    pcp001_odBoxOk 7
      ⟨12549, 12805, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_38 :
    pcp001_odBoxOk 7
      ⟨12805, 13061, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_39 :
    pcp001_odBoxOk 7
      ⟨13061, 13317, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_40 :
    pcp001_odBoxOk 7
      ⟨13317, 13573, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_41 :
    pcp001_odBoxOk 7
      ⟨13573, 13829, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_42 :
    pcp001_odBoxOk 7
      ⟨13829, 14085, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_43 :
    pcp001_odBoxOk 7
      ⟨14085, 14341, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_44 :
    pcp001_odBoxOk 7
      ⟨14341, 14597, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_45 :
    pcp001_odBoxOk 7
      ⟨14597, 14853, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_46 :
    pcp001_odBoxOk 7
      ⟨14853, 15365, 1024, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_47 :
    pcp001_odBoxOk 7
      ⟨15365, 15877, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_48 :
    pcp001_odBoxOk 7
      ⟨15877, 16389, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_49 :
    pcp001_odBoxOk 7
      ⟨16389, 16901, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_50 :
    pcp001_odBoxOk 7
      ⟨16901, 17413, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_51 :
    pcp001_odBoxOk 7
      ⟨17413, 17925, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_52 :
    pcp001_odBoxOk 7
      ⟨17925, 18437, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_53 :
    pcp001_odBoxOk 7
      ⟨18437, 18949, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_54 :
    pcp001_odBoxOk 7
      ⟨18949, 19461, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_55 :
    pcp001_odBoxOk 7
      ⟨19461, 19973, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_56 :
    pcp001_odBoxOk 7
      ⟨19973, 20997, 1024, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_57 :
    pcp001_odBoxOk 7
      ⟨20997, 22021, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_58 :
    pcp001_odBoxOk 7
      ⟨22021, 23045, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_59 :
    pcp001_odBoxOk 7
      ⟨23045, 24069, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_60 :
    pcp001_odBoxOk 7
      ⟨24069, 25093, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_61 :
    pcp001_odBoxOk 7
      ⟨25093, 26117, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_62 :
    pcp001_odBoxOk 7
      ⟨26117, 27141, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_63 :
    pcp001_odBoxOk 7
      ⟨27141, 28165, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_64 :
    pcp001_odBoxOk 7
      ⟨28165, 29189, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_65 :
    pcp001_odBoxOk 7
      ⟨29189, 30213, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_66 :
    pcp001_odBoxOk 7
      ⟨30213, 32261, 1024, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_67 :
    pcp001_odBoxOk 7
      ⟨32261, 34309, 1024, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_68 :
    pcp001_odBoxOk 7
      ⟨34309, 36357, 1024, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_69 :
    pcp001_odBoxOk 7
      ⟨36357, 38405, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_70 :
    pcp001_odBoxOk 7
      ⟨38405, 40453, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_71 :
    pcp001_odBoxOk 7
      ⟨40453, 42501, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_72 :
    pcp001_odBoxOk 7
      ⟨42501, 44549, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_73 :
    pcp001_odBoxOk 7
      ⟨44549, 46597, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od7_s1_74 :
    pcp001_odBoxOk 7
      ⟨46597, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp001_od7_s1_boxes : List OddFastBox :=
  [⟨8903, 8905, 1024, 46, 11, 1, false⟩, ⟨8905, 8909, 1024, 46, 11, 1, false⟩,
   ⟨8909, 8917, 1024, 40, 11, 1, false⟩, ⟨8917, 8933, 1024, 40, 11, 1, false⟩,
   ⟨8933, 8965, 1024, 40, 12, 1, false⟩, ⟨8965, 8997, 1024, 40, 10, 1, false⟩,
   ⟨8997, 9029, 1024, 40, 10, 1, false⟩, ⟨9029, 9061, 1024, 40, 10, 1, false⟩,
   ⟨9061, 9093, 1024, 40, 9, 1, false⟩, ⟨9093, 9157, 1024, 40, 11, 1, false⟩,
   ⟨9157, 9221, 1024, 40, 10, 1, false⟩, ⟨9221, 9285, 1024, 39, 9, 1, false⟩,
   ⟨9285, 9349, 1024, 39, 9, 1, false⟩, ⟨9349, 9413, 1024, 39, 8, 1, false⟩,
   ⟨9413, 9477, 1024, 39, 8, 1, false⟩, ⟨9477, 9541, 1024, 39, 8, 1, false⟩,
   ⟨9541, 9605, 1024, 39, 8, 1, false⟩, ⟨9605, 9669, 1024, 39, 8, 1, false⟩,
   ⟨9669, 9733, 1024, 39, 8, 1, false⟩, ⟨9733, 9861, 1024, 39, 10, 1, false⟩,
   ⟨9861, 9989, 1024, 39, 9, 1, false⟩, ⟨9989, 10117, 1024, 39, 8, 1, false⟩,
   ⟨10117, 10245, 1024, 39, 8, 1, false⟩, ⟨10245, 10373, 1024, 38, 8, 1, false⟩,
   ⟨10373, 10501, 1024, 38, 8, 1, false⟩, ⟨10501, 10629, 1024, 38, 7, 1, false⟩,
   ⟨10629, 10757, 1024, 38, 7, 1, false⟩, ⟨10757, 10885, 1024, 38, 7, 1, false⟩,
   ⟨10885, 11013, 1024, 38, 7, 1, false⟩, ⟨11013, 11141, 1024, 38, 6, 1, false⟩,
   ⟨11141, 11269, 1024, 38, 6, 1, false⟩, ⟨11269, 11397, 1024, 37, 6, 1, false⟩,
   ⟨11397, 11525, 1024, 37, 6, 1, false⟩, ⟨11525, 11781, 1024, 37, 9, 1, false⟩,
   ⟨11781, 12037, 1024, 37, 8, 1, false⟩, ⟨12037, 12293, 1024, 37, 7, 1, false⟩,
   ⟨12293, 12549, 1024, 36, 7, 1, false⟩, ⟨12549, 12805, 1024, 36, 6, 1, false⟩,
   ⟨12805, 13061, 1024, 36, 6, 1, false⟩, ⟨13061, 13317, 1024, 36, 6, 1, false⟩,
   ⟨13317, 13573, 1024, 35, 6, 1, false⟩, ⟨13573, 13829, 1024, 35, 6, 1, false⟩,
   ⟨13829, 14085, 1024, 35, 6, 1, false⟩, ⟨14085, 14341, 1024, 35, 6, 1, false⟩,
   ⟨14341, 14597, 1024, 34, 5, 1, false⟩, ⟨14597, 14853, 1024, 34, 5, 1, false⟩,
   ⟨14853, 15365, 1024, 34, 8, 1, false⟩, ⟨15365, 15877, 1024, 33, 6, 1, false⟩,
   ⟨15877, 16389, 1024, 33, 6, 1, false⟩, ⟨16389, 16901, 1024, 32, 6, 1, false⟩,
   ⟨16901, 17413, 1024, 32, 6, 1, false⟩, ⟨17413, 17925, 1024, 31, 5, 1, false⟩,
   ⟨17925, 18437, 1024, 31, 5, 1, false⟩, ⟨18437, 18949, 1024, 30, 5, 1, false⟩,
   ⟨18949, 19461, 1024, 30, 5, 1, false⟩, ⟨19461, 19973, 1024, 29, 5, 1, false⟩,
   ⟨19973, 20997, 1024, 29, 8, 1, false⟩, ⟨20997, 22021, 1024, 28, 6, 1, false⟩,
   ⟨22021, 23045, 1024, 27, 6, 1, false⟩, ⟨23045, 24069, 1024, 26, 6, 0, false⟩,
   ⟨24069, 25093, 1024, 25, 6, 0, false⟩, ⟨25093, 26117, 1024, 24, 5, 0, false⟩,
   ⟨26117, 27141, 1024, 23, 5, 0, false⟩, ⟨27141, 28165, 1024, 22, 5, 0, false⟩,
   ⟨28165, 29189, 1024, 21, 4, 0, false⟩, ⟨29189, 30213, 1024, 20, 4, 0, false⟩,
   ⟨30213, 32261, 1024, 19, 6, 1, false⟩, ⟨32261, 34309, 1024, 17, 6, 0, false⟩,
   ⟨34309, 36357, 1024, 15, 6, 0, false⟩, ⟨36357, 38405, 1024, 13, 5, 0, false⟩,
   ⟨38405, 40453, 1024, 11, 5, 0, false⟩, ⟨40453, 42501, 1024, 9, 5, 0, false⟩,
   ⟨42501, 44549, 1024, 7, 4, 0, false⟩, ⟨44549, 46597, 1024, 5, 4, 0, false⟩,
   ⟨46597, 49152, 1024, 3, 3, 0, false⟩]
theorem pcp001_od7_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp001_pPos pcp001_pNeg pcp001_pPosCol pcp001_pNegCol
      515 517 1280 1290 1000 7 48 1 49152 1024 8903 1024 pcp001_od7_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od7_s1_74 <|
  checkOddSegFast_nil (by decide)

theorem pcp001_od7_s1 :
    OnRect 515 517 1280 1290 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp001_alpha 48 1 7
        8903 1024 49152 1024) :=
  pcp001_oddSeg 7 8903 1024 (by decide) 49152 1024 (by decide)
    pcp001_od7_s1_boxes rfl pcp001_od7_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
