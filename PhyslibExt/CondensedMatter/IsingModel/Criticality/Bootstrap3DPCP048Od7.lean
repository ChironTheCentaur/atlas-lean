/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP048Core

/-!
# Parent Odd Continuum Chunk 7 for `[517/1000,324/625]x[133/100,67/50]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp048_od7_s0_0 :
    pcp048_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp048_od7_s0_1 :
    pcp048_odBoxOk 7
      ⟨129, 130, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp048_od7_s0_2 :
    pcp048_odBoxOk 7
      ⟨130, 131, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp048_od7_s0_3 :
    pcp048_odBoxOk 7
      ⟨131, 132, 16, 40, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp048_od7_s0_4 :
    pcp048_odBoxOk 7
      ⟨264, 265, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp048_od7_s0_5 :
    pcp048_odBoxOk 7
      ⟨265, 266, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp048_od7_s0_6 :
    pcp048_odBoxOk 7
      ⟨266, 267, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp048_od7_s0_7 :
    pcp048_odBoxOk 7
      ⟨267, 268, 32, 40, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp048_od7_s0_8 :
    pcp048_odBoxOk 7
      ⟨536, 537, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp048_od7_s0_9 :
    pcp048_odBoxOk 7
      ⟨537, 538, 64, 40, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp048_od7_s0_10 :
    pcp048_odBoxOk 7
      ⟨538, 539, 64, 40, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp048_od7_s0_11 :
    pcp048_odBoxOk 7
      ⟨2156, 2157, 256, 46, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp048_od7_s0_12 :
    pcp048_odBoxOk 7
      ⟨8628, 8629, 1024, 46, 14, 4, true⟩ = true := by
  decide +kernel
def pcp048_od7_s0_boxes : List OddFastBox :=
  [⟨128, 129, 16, 40, 8, 1, true⟩, ⟨129, 130, 16, 40, 9, 1, true⟩,
   ⟨130, 131, 16, 40, 10, 1, true⟩, ⟨131, 132, 16, 40, 11, 1, true⟩,
   ⟨264, 265, 32, 40, 10, 1, true⟩, ⟨265, 266, 32, 40, 10, 1, true⟩,
   ⟨266, 267, 32, 40, 10, 1, true⟩, ⟨267, 268, 32, 40, 12, 1, true⟩,
   ⟨536, 537, 64, 40, 11, 1, true⟩, ⟨537, 538, 64, 40, 12, 1, true⟩,
   ⟨538, 539, 64, 40, 15, 4, true⟩, ⟨2156, 2157, 256, 46, 13, 4, true⟩,
   ⟨8628, 8629, 1024, 46, 14, 4, true⟩]
theorem pcp048_od7_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp048_pPos pcp048_pNeg pcp048_pPosCol pcp048_pNegCol
      2585 2592 6650 6700 5000 7 48 1 8629 1024 128 16 pcp048_od7_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp048_od7_s0 :
    OnRect 2585 2592 6650 6700 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp048_alpha 48 1 7
        128 16 8629 1024) :=
  pcp048_oddSeg 7 128 16 (by decide) 8629 1024 (by decide)
    pcp048_od7_s0_boxes rfl pcp048_od7_s0_ok

theorem pcp048_od7_s1_0 :
    pcp048_odBoxOk 7
      ⟨8853, 8855, 1024, 46, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_1 :
    pcp048_odBoxOk 7
      ⟨8855, 8859, 1024, 46, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_2 :
    pcp048_odBoxOk 7
      ⟨8859, 8867, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_3 :
    pcp048_odBoxOk 7
      ⟨8867, 8883, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_4 :
    pcp048_odBoxOk 7
      ⟨8883, 8899, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_5 :
    pcp048_odBoxOk 7
      ⟨8899, 8931, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_6 :
    pcp048_odBoxOk 7
      ⟨8931, 8963, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_7 :
    pcp048_odBoxOk 7
      ⟨8963, 8995, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_8 :
    pcp048_odBoxOk 7
      ⟨8995, 9027, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_9 :
    pcp048_odBoxOk 7
      ⟨9027, 9059, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_10 :
    pcp048_odBoxOk 7
      ⟨9059, 9091, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_11 :
    pcp048_odBoxOk 7
      ⟨9091, 9155, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_12 :
    pcp048_odBoxOk 7
      ⟨9155, 9219, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_13 :
    pcp048_odBoxOk 7
      ⟨9219, 9283, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_14 :
    pcp048_odBoxOk 7
      ⟨9283, 9347, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_15 :
    pcp048_odBoxOk 7
      ⟨9347, 9411, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_16 :
    pcp048_odBoxOk 7
      ⟨9411, 9475, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_17 :
    pcp048_odBoxOk 7
      ⟨9475, 9539, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_18 :
    pcp048_odBoxOk 7
      ⟨9539, 9603, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_19 :
    pcp048_odBoxOk 7
      ⟨9603, 9667, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_20 :
    pcp048_odBoxOk 7
      ⟨9667, 9731, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_21 :
    pcp048_odBoxOk 7
      ⟨9731, 9795, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_22 :
    pcp048_odBoxOk 7
      ⟨9795, 9923, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_23 :
    pcp048_odBoxOk 7
      ⟨9923, 10051, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_24 :
    pcp048_odBoxOk 7
      ⟨10051, 10179, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_25 :
    pcp048_odBoxOk 7
      ⟨10179, 10307, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_26 :
    pcp048_odBoxOk 7
      ⟨10307, 10435, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_27 :
    pcp048_odBoxOk 7
      ⟨10435, 10563, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_28 :
    pcp048_odBoxOk 7
      ⟨10563, 10691, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_29 :
    pcp048_odBoxOk 7
      ⟨10691, 10819, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_30 :
    pcp048_odBoxOk 7
      ⟨10819, 10947, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_31 :
    pcp048_odBoxOk 7
      ⟨10947, 11075, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_32 :
    pcp048_odBoxOk 7
      ⟨11075, 11203, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_33 :
    pcp048_odBoxOk 7
      ⟨11203, 11331, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_34 :
    pcp048_odBoxOk 7
      ⟨11331, 11459, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_35 :
    pcp048_odBoxOk 7
      ⟨11459, 11587, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_36 :
    pcp048_odBoxOk 7
      ⟨11587, 11843, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_37 :
    pcp048_odBoxOk 7
      ⟨11843, 12099, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_38 :
    pcp048_odBoxOk 7
      ⟨12099, 12355, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_39 :
    pcp048_odBoxOk 7
      ⟨12355, 12611, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_40 :
    pcp048_odBoxOk 7
      ⟨12611, 12867, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_41 :
    pcp048_odBoxOk 7
      ⟨12867, 13123, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_42 :
    pcp048_odBoxOk 7
      ⟨13123, 13379, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_43 :
    pcp048_odBoxOk 7
      ⟨13379, 13635, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_44 :
    pcp048_odBoxOk 7
      ⟨13635, 13891, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_45 :
    pcp048_odBoxOk 7
      ⟨13891, 14147, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_46 :
    pcp048_odBoxOk 7
      ⟨14147, 14403, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_47 :
    pcp048_odBoxOk 7
      ⟨14403, 14659, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_48 :
    pcp048_odBoxOk 7
      ⟨14659, 15171, 1024, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_49 :
    pcp048_odBoxOk 7
      ⟨15171, 15683, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_50 :
    pcp048_odBoxOk 7
      ⟨15683, 16195, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_51 :
    pcp048_odBoxOk 7
      ⟨16195, 16707, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_52 :
    pcp048_odBoxOk 7
      ⟨16707, 17219, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_53 :
    pcp048_odBoxOk 7
      ⟨17219, 17731, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_54 :
    pcp048_odBoxOk 7
      ⟨17731, 18243, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_55 :
    pcp048_odBoxOk 7
      ⟨18243, 18755, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_56 :
    pcp048_odBoxOk 7
      ⟨18755, 19267, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_57 :
    pcp048_odBoxOk 7
      ⟨19267, 19779, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_58 :
    pcp048_odBoxOk 7
      ⟨19779, 20803, 1024, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_59 :
    pcp048_odBoxOk 7
      ⟨20803, 21827, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_60 :
    pcp048_odBoxOk 7
      ⟨21827, 22851, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_61 :
    pcp048_odBoxOk 7
      ⟨22851, 23875, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_62 :
    pcp048_odBoxOk 7
      ⟨23875, 24899, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_63 :
    pcp048_odBoxOk 7
      ⟨24899, 25923, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_64 :
    pcp048_odBoxOk 7
      ⟨25923, 26947, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_65 :
    pcp048_odBoxOk 7
      ⟨26947, 27971, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_66 :
    pcp048_odBoxOk 7
      ⟨27971, 28995, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_67 :
    pcp048_odBoxOk 7
      ⟨28995, 31043, 1024, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_68 :
    pcp048_odBoxOk 7
      ⟨31043, 33091, 1024, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_69 :
    pcp048_odBoxOk 7
      ⟨33091, 35139, 1024, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_70 :
    pcp048_odBoxOk 7
      ⟨35139, 37187, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_71 :
    pcp048_odBoxOk 7
      ⟨37187, 39235, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_72 :
    pcp048_odBoxOk 7
      ⟨39235, 41283, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_73 :
    pcp048_odBoxOk 7
      ⟨41283, 43331, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_74 :
    pcp048_odBoxOk 7
      ⟨43331, 45379, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od7_s1_75 :
    pcp048_odBoxOk 7
      ⟨45379, 49152, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp048_od7_s1_boxes : List OddFastBox :=
  [⟨8853, 8855, 1024, 46, 12, 1, false⟩, ⟨8855, 8859, 1024, 46, 12, 1, false⟩,
   ⟨8859, 8867, 1024, 40, 12, 1, false⟩, ⟨8867, 8883, 1024, 40, 12, 1, false⟩,
   ⟨8883, 8899, 1024, 40, 11, 1, false⟩, ⟨8899, 8931, 1024, 40, 12, 1, false⟩,
   ⟨8931, 8963, 1024, 40, 11, 1, false⟩, ⟨8963, 8995, 1024, 40, 10, 1, false⟩,
   ⟨8995, 9027, 1024, 40, 10, 1, false⟩, ⟨9027, 9059, 1024, 40, 10, 1, false⟩,
   ⟨9059, 9091, 1024, 40, 9, 1, false⟩, ⟨9091, 9155, 1024, 40, 11, 1, false⟩,
   ⟨9155, 9219, 1024, 40, 10, 1, false⟩, ⟨9219, 9283, 1024, 39, 9, 1, false⟩,
   ⟨9283, 9347, 1024, 39, 9, 1, false⟩, ⟨9347, 9411, 1024, 39, 9, 1, false⟩,
   ⟨9411, 9475, 1024, 39, 8, 1, false⟩, ⟨9475, 9539, 1024, 39, 8, 1, false⟩,
   ⟨9539, 9603, 1024, 39, 8, 1, false⟩, ⟨9603, 9667, 1024, 39, 8, 1, false⟩,
   ⟨9667, 9731, 1024, 39, 8, 1, false⟩, ⟨9731, 9795, 1024, 39, 8, 1, false⟩,
   ⟨9795, 9923, 1024, 39, 10, 1, false⟩, ⟨9923, 10051, 1024, 39, 9, 1, false⟩,
   ⟨10051, 10179, 1024, 39, 8, 1, false⟩, ⟨10179, 10307, 1024, 39, 8, 1, false⟩,
   ⟨10307, 10435, 1024, 38, 8, 1, false⟩, ⟨10435, 10563, 1024, 38, 8, 1, false⟩,
   ⟨10563, 10691, 1024, 38, 7, 1, false⟩, ⟨10691, 10819, 1024, 38, 7, 1, false⟩,
   ⟨10819, 10947, 1024, 38, 7, 1, false⟩, ⟨10947, 11075, 1024, 38, 7, 1, false⟩,
   ⟨11075, 11203, 1024, 38, 7, 1, false⟩, ⟨11203, 11331, 1024, 38, 6, 1, false⟩,
   ⟨11331, 11459, 1024, 37, 6, 1, false⟩, ⟨11459, 11587, 1024, 37, 6, 1, false⟩,
   ⟨11587, 11843, 1024, 37, 8, 1, false⟩, ⟨11843, 12099, 1024, 37, 8, 1, false⟩,
   ⟨12099, 12355, 1024, 37, 7, 1, false⟩, ⟨12355, 12611, 1024, 36, 7, 1, false⟩,
   ⟨12611, 12867, 1024, 36, 6, 1, false⟩, ⟨12867, 13123, 1024, 36, 6, 1, false⟩,
   ⟨13123, 13379, 1024, 36, 6, 1, false⟩, ⟨13379, 13635, 1024, 35, 6, 1, false⟩,
   ⟨13635, 13891, 1024, 35, 6, 1, false⟩, ⟨13891, 14147, 1024, 35, 6, 1, false⟩,
   ⟨14147, 14403, 1024, 35, 6, 1, false⟩, ⟨14403, 14659, 1024, 34, 6, 1, false⟩,
   ⟨14659, 15171, 1024, 34, 8, 1, false⟩, ⟨15171, 15683, 1024, 34, 7, 1, false⟩,
   ⟨15683, 16195, 1024, 33, 6, 1, false⟩, ⟨16195, 16707, 1024, 33, 6, 1, false⟩,
   ⟨16707, 17219, 1024, 32, 6, 1, false⟩, ⟨17219, 17731, 1024, 32, 6, 1, false⟩,
   ⟨17731, 18243, 1024, 31, 5, 1, false⟩, ⟨18243, 18755, 1024, 31, 5, 1, false⟩,
   ⟨18755, 19267, 1024, 30, 5, 1, false⟩, ⟨19267, 19779, 1024, 30, 5, 1, false⟩,
   ⟨19779, 20803, 1024, 29, 8, 1, false⟩, ⟨20803, 21827, 1024, 28, 6, 1, false⟩,
   ⟨21827, 22851, 1024, 27, 6, 1, false⟩, ⟨22851, 23875, 1024, 26, 6, 0, false⟩,
   ⟨23875, 24899, 1024, 25, 6, 0, false⟩, ⟨24899, 25923, 1024, 24, 5, 0, false⟩,
   ⟨25923, 26947, 1024, 23, 5, 0, false⟩, ⟨26947, 27971, 1024, 22, 5, 0, false⟩,
   ⟨27971, 28995, 1024, 21, 4, 0, false⟩, ⟨28995, 31043, 1024, 20, 7, 1, false⟩,
   ⟨31043, 33091, 1024, 18, 6, 0, false⟩, ⟨33091, 35139, 1024, 16, 6, 0, false⟩,
   ⟨35139, 37187, 1024, 14, 5, 0, false⟩, ⟨37187, 39235, 1024, 12, 5, 0, false⟩,
   ⟨39235, 41283, 1024, 10, 5, 0, false⟩, ⟨41283, 43331, 1024, 8, 4, 0, false⟩,
   ⟨43331, 45379, 1024, 6, 4, 0, false⟩, ⟨45379, 49152, 1024, 4, 4, 0, false⟩]
theorem pcp048_od7_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp048_pPos pcp048_pNeg pcp048_pPosCol pcp048_pNegCol
      2585 2592 6650 6700 5000 7 48 1 49152 1024 8853 1024 pcp048_od7_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od7_s1_75 <|
  checkOddSegFast_nil (by decide)

theorem pcp048_od7_s1 :
    OnRect 2585 2592 6650 6700 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp048_alpha 48 1 7
        8853 1024 49152 1024) :=
  pcp048_oddSeg 7 8853 1024 (by decide) 49152 1024 (by decide)
    pcp048_od7_s1_boxes rfl pcp048_od7_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
