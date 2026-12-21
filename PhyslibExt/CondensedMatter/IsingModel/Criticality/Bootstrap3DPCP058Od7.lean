/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP058Core

/-!
# Parent Odd Continuum Chunk 7 for `[103/200,517/1000]x[131/100,33/25]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp058_od7_s0_0 :
    pcp058_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od7_s0_1 :
    pcp058_odBoxOk 7
      ⟨129, 130, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od7_s0_2 :
    pcp058_odBoxOk 7
      ⟨130, 131, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od7_s0_3 :
    pcp058_odBoxOk 7
      ⟨131, 132, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od7_s0_4 :
    pcp058_odBoxOk 7
      ⟨264, 265, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od7_s0_5 :
    pcp058_odBoxOk 7
      ⟨265, 266, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od7_s0_6 :
    pcp058_odBoxOk 7
      ⟨266, 267, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od7_s0_7 :
    pcp058_odBoxOk 7
      ⟨267, 268, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od7_s0_8 :
    pcp058_odBoxOk 7
      ⟨268, 269, 32, 40, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od7_s0_9 :
    pcp058_odBoxOk 7
      ⟨538, 539, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od7_s0_10 :
    pcp058_odBoxOk 7
      ⟨539, 540, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od7_s0_11 :
    pcp058_odBoxOk 7
      ⟨540, 541, 64, 40, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od7_s0_12 :
    pcp058_odBoxOk 7
      ⟨541, 542, 64, 40, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od7_s0_13 :
    pcp058_odBoxOk 7
      ⟨1084, 1085, 128, 40, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od7_s0_14 :
    pcp058_odBoxOk 7
      ⟨1085, 1086, 128, 40, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp058_od7_s0_15 :
    pcp058_odBoxOk 7
      ⟨2172, 2173, 256, 46, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp058_od7_s0_16 :
    pcp058_odBoxOk 7
      ⟨8692, 8693, 1024, 46, 15, 5, true⟩ = true := by
  decide +kernel
def pcp058_od7_s0_boxes : List OddFastBox :=
  [⟨128, 129, 16, 40, 8, 1, true⟩, ⟨129, 130, 16, 40, 9, 1, true⟩,
   ⟨130, 131, 16, 40, 10, 1, true⟩, ⟨131, 132, 16, 40, 10, 1, true⟩,
   ⟨264, 265, 32, 40, 9, 1, true⟩, ⟨265, 266, 32, 40, 10, 1, true⟩,
   ⟨266, 267, 32, 40, 10, 1, true⟩, ⟨267, 268, 32, 40, 10, 1, true⟩,
   ⟨268, 269, 32, 40, 12, 1, true⟩, ⟨538, 539, 64, 40, 11, 1, true⟩,
   ⟨539, 540, 64, 40, 11, 1, true⟩, ⟨540, 541, 64, 40, 12, 1, true⟩,
   ⟨541, 542, 64, 40, 14, 1, true⟩, ⟨1084, 1085, 128, 40, 13, 1, true⟩,
   ⟨1085, 1086, 128, 40, 13, 4, true⟩, ⟨2172, 2173, 256, 46, 15, 4, true⟩,
   ⟨8692, 8693, 1024, 46, 15, 5, true⟩]
theorem pcp058_od7_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp058_pPos pcp058_pNeg pcp058_pPosCol pcp058_pNegCol
      515 517 1310 1320 1000 7 48 1 8693 1024 128 16 pcp058_od7_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp058_od7_s0 :
    OnRect 515 517 1310 1320 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp058_alpha 48 1 7
        128 16 8693 1024) :=
  pcp058_oddSeg 7 128 16 (by decide) 8693 1024 (by decide)
    pcp058_od7_s0_boxes rfl pcp058_od7_s0_ok

theorem pcp058_od7_s1_0 :
    pcp058_odBoxOk 7
      ⟨8805, 8807, 1024, 46, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_1 :
    pcp058_odBoxOk 7
      ⟨8807, 8811, 1024, 46, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_2 :
    pcp058_odBoxOk 7
      ⟨8811, 8819, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_3 :
    pcp058_odBoxOk 7
      ⟨8819, 8835, 1024, 40, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_4 :
    pcp058_odBoxOk 7
      ⟨8835, 8851, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_5 :
    pcp058_odBoxOk 7
      ⟨8851, 8867, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_6 :
    pcp058_odBoxOk 7
      ⟨8867, 8883, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_7 :
    pcp058_odBoxOk 7
      ⟨8883, 8915, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_8 :
    pcp058_odBoxOk 7
      ⟨8915, 8947, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_9 :
    pcp058_odBoxOk 7
      ⟨8947, 8979, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_10 :
    pcp058_odBoxOk 7
      ⟨8979, 9011, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_11 :
    pcp058_odBoxOk 7
      ⟨9011, 9043, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_12 :
    pcp058_odBoxOk 7
      ⟨9043, 9075, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_13 :
    pcp058_odBoxOk 7
      ⟨9075, 9139, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_14 :
    pcp058_odBoxOk 7
      ⟨9139, 9203, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_15 :
    pcp058_odBoxOk 7
      ⟨9203, 9267, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_16 :
    pcp058_odBoxOk 7
      ⟨9267, 9331, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_17 :
    pcp058_odBoxOk 7
      ⟨9331, 9395, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_18 :
    pcp058_odBoxOk 7
      ⟨9395, 9459, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_19 :
    pcp058_odBoxOk 7
      ⟨9459, 9523, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_20 :
    pcp058_odBoxOk 7
      ⟨9523, 9587, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_21 :
    pcp058_odBoxOk 7
      ⟨9587, 9651, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_22 :
    pcp058_odBoxOk 7
      ⟨9651, 9715, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_23 :
    pcp058_odBoxOk 7
      ⟨9715, 9779, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_24 :
    pcp058_odBoxOk 7
      ⟨9779, 9907, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_25 :
    pcp058_odBoxOk 7
      ⟨9907, 10035, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_26 :
    pcp058_odBoxOk 7
      ⟨10035, 10163, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_27 :
    pcp058_odBoxOk 7
      ⟨10163, 10291, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_28 :
    pcp058_odBoxOk 7
      ⟨10291, 10419, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_29 :
    pcp058_odBoxOk 7
      ⟨10419, 10547, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_30 :
    pcp058_odBoxOk 7
      ⟨10547, 10675, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_31 :
    pcp058_odBoxOk 7
      ⟨10675, 10803, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_32 :
    pcp058_odBoxOk 7
      ⟨10803, 10931, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_33 :
    pcp058_odBoxOk 7
      ⟨10931, 11059, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_34 :
    pcp058_odBoxOk 7
      ⟨11059, 11187, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_35 :
    pcp058_odBoxOk 7
      ⟨11187, 11315, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_36 :
    pcp058_odBoxOk 7
      ⟨11315, 11443, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_37 :
    pcp058_odBoxOk 7
      ⟨11443, 11571, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_38 :
    pcp058_odBoxOk 7
      ⟨11571, 11827, 1024, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_39 :
    pcp058_odBoxOk 7
      ⟨11827, 12083, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_40 :
    pcp058_odBoxOk 7
      ⟨12083, 12339, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_41 :
    pcp058_odBoxOk 7
      ⟨12339, 12595, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_42 :
    pcp058_odBoxOk 7
      ⟨12595, 12851, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_43 :
    pcp058_odBoxOk 7
      ⟨12851, 13107, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_44 :
    pcp058_odBoxOk 7
      ⟨13107, 13363, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_45 :
    pcp058_odBoxOk 7
      ⟨13363, 13619, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_46 :
    pcp058_odBoxOk 7
      ⟨13619, 13875, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_47 :
    pcp058_odBoxOk 7
      ⟨13875, 14131, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_48 :
    pcp058_odBoxOk 7
      ⟨14131, 14387, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_49 :
    pcp058_odBoxOk 7
      ⟨14387, 14643, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_50 :
    pcp058_odBoxOk 7
      ⟨14643, 14899, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_51 :
    pcp058_odBoxOk 7
      ⟨14899, 15411, 1024, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_52 :
    pcp058_odBoxOk 7
      ⟨15411, 15923, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_53 :
    pcp058_odBoxOk 7
      ⟨15923, 16435, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_54 :
    pcp058_odBoxOk 7
      ⟨16435, 16947, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_55 :
    pcp058_odBoxOk 7
      ⟨16947, 17459, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_56 :
    pcp058_odBoxOk 7
      ⟨17459, 17971, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_57 :
    pcp058_odBoxOk 7
      ⟨17971, 18483, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_58 :
    pcp058_odBoxOk 7
      ⟨18483, 18995, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_59 :
    pcp058_odBoxOk 7
      ⟨18995, 19507, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_60 :
    pcp058_odBoxOk 7
      ⟨19507, 20019, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_61 :
    pcp058_odBoxOk 7
      ⟨20019, 21043, 1024, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_62 :
    pcp058_odBoxOk 7
      ⟨21043, 22067, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_63 :
    pcp058_odBoxOk 7
      ⟨22067, 23091, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_64 :
    pcp058_odBoxOk 7
      ⟨23091, 24115, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_65 :
    pcp058_odBoxOk 7
      ⟨24115, 25139, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_66 :
    pcp058_odBoxOk 7
      ⟨25139, 26163, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_67 :
    pcp058_odBoxOk 7
      ⟨26163, 27187, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_68 :
    pcp058_odBoxOk 7
      ⟨27187, 28211, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_69 :
    pcp058_odBoxOk 7
      ⟨28211, 29235, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_70 :
    pcp058_odBoxOk 7
      ⟨29235, 30259, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_71 :
    pcp058_odBoxOk 7
      ⟨30259, 32307, 1024, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_72 :
    pcp058_odBoxOk 7
      ⟨32307, 34355, 1024, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_73 :
    pcp058_odBoxOk 7
      ⟨34355, 36403, 1024, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_74 :
    pcp058_odBoxOk 7
      ⟨36403, 38451, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_75 :
    pcp058_odBoxOk 7
      ⟨38451, 40499, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_76 :
    pcp058_odBoxOk 7
      ⟨40499, 42547, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_77 :
    pcp058_odBoxOk 7
      ⟨42547, 44595, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_78 :
    pcp058_odBoxOk 7
      ⟨44595, 46643, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od7_s1_79 :
    pcp058_odBoxOk 7
      ⟨46643, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp058_od7_s1_boxes : List OddFastBox :=
  [⟨8805, 8807, 1024, 46, 14, 1, false⟩, ⟨8807, 8811, 1024, 46, 13, 1, false⟩,
   ⟨8811, 8819, 1024, 40, 13, 1, false⟩, ⟨8819, 8835, 1024, 40, 14, 1, false⟩,
   ⟨8835, 8851, 1024, 40, 12, 1, false⟩, ⟨8851, 8867, 1024, 40, 11, 1, false⟩,
   ⟨8867, 8883, 1024, 40, 11, 1, false⟩, ⟨8883, 8915, 1024, 40, 12, 1, false⟩,
   ⟨8915, 8947, 1024, 40, 11, 1, false⟩, ⟨8947, 8979, 1024, 40, 10, 1, false⟩,
   ⟨8979, 9011, 1024, 40, 10, 1, false⟩, ⟨9011, 9043, 1024, 40, 10, 1, false⟩,
   ⟨9043, 9075, 1024, 40, 9, 1, false⟩, ⟨9075, 9139, 1024, 40, 13, 1, false⟩,
   ⟨9139, 9203, 1024, 40, 10, 1, false⟩, ⟨9203, 9267, 1024, 40, 9, 1, false⟩,
   ⟨9267, 9331, 1024, 39, 9, 1, false⟩, ⟨9331, 9395, 1024, 39, 8, 1, false⟩,
   ⟨9395, 9459, 1024, 39, 8, 1, false⟩, ⟨9459, 9523, 1024, 39, 8, 1, false⟩,
   ⟨9523, 9587, 1024, 39, 8, 1, false⟩, ⟨9587, 9651, 1024, 39, 8, 1, false⟩,
   ⟨9651, 9715, 1024, 39, 8, 1, false⟩, ⟨9715, 9779, 1024, 39, 8, 1, false⟩,
   ⟨9779, 9907, 1024, 39, 10, 1, false⟩, ⟨9907, 10035, 1024, 39, 9, 1, false⟩,
   ⟨10035, 10163, 1024, 39, 8, 1, false⟩, ⟨10163, 10291, 1024, 39, 8, 1, false⟩,
   ⟨10291, 10419, 1024, 38, 8, 1, false⟩, ⟨10419, 10547, 1024, 38, 8, 1, false⟩,
   ⟨10547, 10675, 1024, 38, 7, 1, false⟩, ⟨10675, 10803, 1024, 38, 7, 1, false⟩,
   ⟨10803, 10931, 1024, 38, 7, 1, false⟩, ⟨10931, 11059, 1024, 38, 7, 1, false⟩,
   ⟨11059, 11187, 1024, 38, 7, 1, false⟩, ⟨11187, 11315, 1024, 38, 6, 1, false⟩,
   ⟨11315, 11443, 1024, 37, 6, 1, false⟩, ⟨11443, 11571, 1024, 37, 6, 1, false⟩,
   ⟨11571, 11827, 1024, 37, 10, 1, false⟩, ⟨11827, 12083, 1024, 37, 8, 1, false⟩,
   ⟨12083, 12339, 1024, 37, 7, 1, false⟩, ⟨12339, 12595, 1024, 36, 7, 1, false⟩,
   ⟨12595, 12851, 1024, 36, 7, 1, false⟩, ⟨12851, 13107, 1024, 36, 6, 1, false⟩,
   ⟨13107, 13363, 1024, 36, 6, 1, false⟩, ⟨13363, 13619, 1024, 35, 6, 1, false⟩,
   ⟨13619, 13875, 1024, 35, 6, 1, false⟩, ⟨13875, 14131, 1024, 35, 6, 1, false⟩,
   ⟨14131, 14387, 1024, 35, 6, 1, false⟩, ⟨14387, 14643, 1024, 34, 6, 1, false⟩,
   ⟨14643, 14899, 1024, 34, 5, 1, false⟩, ⟨14899, 15411, 1024, 34, 8, 1, false⟩,
   ⟨15411, 15923, 1024, 33, 7, 1, false⟩, ⟨15923, 16435, 1024, 33, 6, 1, false⟩,
   ⟨16435, 16947, 1024, 32, 6, 1, false⟩, ⟨16947, 17459, 1024, 32, 6, 1, false⟩,
   ⟨17459, 17971, 1024, 31, 5, 1, false⟩, ⟨17971, 18483, 1024, 31, 5, 1, false⟩,
   ⟨18483, 18995, 1024, 30, 5, 1, false⟩, ⟨18995, 19507, 1024, 30, 5, 1, false⟩,
   ⟨19507, 20019, 1024, 29, 5, 1, false⟩, ⟨20019, 21043, 1024, 29, 8, 1, false⟩,
   ⟨21043, 22067, 1024, 28, 6, 1, false⟩, ⟨22067, 23091, 1024, 27, 6, 1, false⟩,
   ⟨23091, 24115, 1024, 26, 6, 0, false⟩, ⟨24115, 25139, 1024, 25, 6, 0, false⟩,
   ⟨25139, 26163, 1024, 24, 5, 0, false⟩, ⟨26163, 27187, 1024, 23, 5, 0, false⟩,
   ⟨27187, 28211, 1024, 22, 5, 0, false⟩, ⟨28211, 29235, 1024, 21, 4, 0, false⟩,
   ⟨29235, 30259, 1024, 20, 4, 0, false⟩, ⟨30259, 32307, 1024, 19, 7, 1, false⟩,
   ⟨32307, 34355, 1024, 17, 6, 0, false⟩, ⟨34355, 36403, 1024, 15, 6, 0, false⟩,
   ⟨36403, 38451, 1024, 13, 5, 0, false⟩, ⟨38451, 40499, 1024, 11, 5, 0, false⟩,
   ⟨40499, 42547, 1024, 9, 5, 0, false⟩, ⟨42547, 44595, 1024, 7, 4, 0, false⟩,
   ⟨44595, 46643, 1024, 5, 4, 0, false⟩, ⟨46643, 49152, 1024, 3, 3, 0, false⟩]
theorem pcp058_od7_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp058_pPos pcp058_pNeg pcp058_pPosCol pcp058_pNegCol
      515 517 1310 1320 1000 7 48 1 49152 1024 8805 1024 pcp058_od7_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od7_s1_79 <|
  checkOddSegFast_nil (by decide)

theorem pcp058_od7_s1 :
    OnRect 515 517 1310 1320 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp058_alpha 48 1 7
        8805 1024 49152 1024) :=
  pcp058_oddSeg 7 8805 1024 (by decide) 49152 1024 (by decide)
    pcp058_od7_s1_boxes rfl pcp058_od7_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
