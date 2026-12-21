/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP029Core

/-!
# Parent Odd Continuum Chunk 7 for `[103/200,517/1000]x[1093/800,549/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp029_od7_s0_0 :
    pcp029_odBoxOk 7
      ⟨128, 129, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od7_s0_1 :
    pcp029_odBoxOk 7
      ⟨129, 130, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od7_s0_2 :
    pcp029_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od7_s0_3 :
    pcp029_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od7_s0_4 :
    pcp029_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od7_s0_5 :
    pcp029_odBoxOk 7
      ⟨133, 134, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od7_s0_6 :
    pcp029_odBoxOk 7
      ⟨134, 135, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od7_s0_7 :
    pcp029_odBoxOk 7
      ⟨135, 136, 16, 40, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od7_s0_8 :
    pcp029_odBoxOk 7
      ⟨272, 273, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s0_9 :
    pcp029_odBoxOk 7
      ⟨273, 274, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s0_10 :
    pcp029_odBoxOk 7
      ⟨274, 275, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s0_11 :
    pcp029_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s0_12 :
    pcp029_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s0_13 :
    pcp029_odBoxOk 7
      ⟨277, 278, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s0_14 :
    pcp029_odBoxOk 7
      ⟨556, 557, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s0_15 :
    pcp029_odBoxOk 7
      ⟨557, 558, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s0_16 :
    pcp029_odBoxOk 7
      ⟨558, 559, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s0_17 :
    pcp029_odBoxOk 7
      ⟨559, 560, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s0_18 :
    pcp029_odBoxOk 7
      ⟨1120, 1121, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s0_19 :
    pcp029_odBoxOk 7
      ⟨1121, 1122, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s0_20 :
    pcp029_odBoxOk 7
      ⟨2244, 2245, 256, 46, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s0_21 :
    pcp029_odBoxOk 7
      ⟨8980, 8981, 1024, 46, 16, 2, false⟩ = true := by
  decide +kernel
def pcp029_od7_s0_boxes : List OddFastBox :=
  [⟨128, 129, 16, 40, 9, 1, true⟩, ⟨129, 130, 16, 40, 9, 1, true⟩, ⟨130, 131, 16, 40, 9, 1, true⟩,
   ⟨131, 132, 16, 40, 9, 1, true⟩, ⟨132, 133, 16, 40, 9, 1, true⟩,
   ⟨133, 134, 16, 40, 10, 1, true⟩, ⟨134, 135, 16, 40, 10, 1, true⟩,
   ⟨135, 136, 16, 40, 11, 1, true⟩, ⟨272, 273, 32, 40, 10, 1, false⟩,
   ⟨273, 274, 32, 40, 10, 1, false⟩, ⟨274, 275, 32, 40, 10, 1, false⟩,
   ⟨275, 276, 32, 40, 10, 1, false⟩, ⟨276, 277, 32, 40, 10, 1, false⟩,
   ⟨277, 278, 32, 40, 11, 1, false⟩, ⟨556, 557, 64, 40, 10, 1, false⟩,
   ⟨557, 558, 64, 40, 11, 1, false⟩, ⟨558, 559, 64, 40, 11, 1, false⟩,
   ⟨559, 560, 64, 40, 12, 1, false⟩, ⟨1120, 1121, 128, 40, 12, 1, false⟩,
   ⟨1121, 1122, 128, 40, 13, 1, false⟩, ⟨2244, 2245, 256, 46, 15, 1, false⟩,
   ⟨8980, 8981, 1024, 46, 16, 2, false⟩]
theorem pcp029_od7_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 7 48 1 8981 1024 128 16 pcp029_od7_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp029_od7_s0 :
    OnRect 2060 2068 5465 5490 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 7
        128 16 8981 1024) :=
  pcp029_oddSeg 7 128 16 (by decide) 8981 1024 (by decide)
    pcp029_od7_s0_boxes rfl pcp029_od7_s0_ok

theorem pcp029_od7_s1_0 :
    pcp029_odBoxOk 7
      ⟨9141, 9143, 1024, 46, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_1 :
    pcp029_odBoxOk 7
      ⟨9143, 9147, 1024, 46, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_2 :
    pcp029_odBoxOk 7
      ⟨9147, 9155, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_3 :
    pcp029_odBoxOk 7
      ⟨9155, 9171, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_4 :
    pcp029_odBoxOk 7
      ⟨9171, 9187, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_5 :
    pcp029_odBoxOk 7
      ⟨9187, 9219, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_6 :
    pcp029_odBoxOk 7
      ⟨9219, 9251, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_7 :
    pcp029_odBoxOk 7
      ⟨9251, 9283, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_8 :
    pcp029_odBoxOk 7
      ⟨9283, 9315, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_9 :
    pcp029_odBoxOk 7
      ⟨9315, 9347, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_10 :
    pcp029_odBoxOk 7
      ⟨9347, 9411, 1024, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_11 :
    pcp029_odBoxOk 7
      ⟨9411, 9475, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_12 :
    pcp029_odBoxOk 7
      ⟨9475, 9539, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_13 :
    pcp029_odBoxOk 7
      ⟨9539, 9603, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_14 :
    pcp029_odBoxOk 7
      ⟨9603, 9667, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_15 :
    pcp029_odBoxOk 7
      ⟨9667, 9731, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_16 :
    pcp029_odBoxOk 7
      ⟨9731, 9795, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_17 :
    pcp029_odBoxOk 7
      ⟨9795, 9923, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_18 :
    pcp029_odBoxOk 7
      ⟨9923, 10051, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_19 :
    pcp029_odBoxOk 7
      ⟨10051, 10179, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_20 :
    pcp029_odBoxOk 7
      ⟨10179, 10307, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_21 :
    pcp029_odBoxOk 7
      ⟨10307, 10435, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_22 :
    pcp029_odBoxOk 7
      ⟨10435, 10563, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_23 :
    pcp029_odBoxOk 7
      ⟨10563, 10691, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_24 :
    pcp029_odBoxOk 7
      ⟨10691, 10819, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_25 :
    pcp029_odBoxOk 7
      ⟨10819, 10947, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_26 :
    pcp029_odBoxOk 7
      ⟨10947, 11203, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_27 :
    pcp029_odBoxOk 7
      ⟨11203, 11459, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_28 :
    pcp029_odBoxOk 7
      ⟨11459, 11715, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_29 :
    pcp029_odBoxOk 7
      ⟨11715, 11971, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_30 :
    pcp029_odBoxOk 7
      ⟨11971, 12227, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_31 :
    pcp029_odBoxOk 7
      ⟨12227, 12483, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_32 :
    pcp029_odBoxOk 7
      ⟨12483, 12739, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_33 :
    pcp029_odBoxOk 7
      ⟨12739, 12995, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_34 :
    pcp029_odBoxOk 7
      ⟨12995, 13251, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_35 :
    pcp029_odBoxOk 7
      ⟨13251, 13507, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_36 :
    pcp029_odBoxOk 7
      ⟨13507, 13763, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_37 :
    pcp029_odBoxOk 7
      ⟨13763, 14019, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_38 :
    pcp029_odBoxOk 7
      ⟨14019, 14275, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_39 :
    pcp029_odBoxOk 7
      ⟨14275, 14787, 1024, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_40 :
    pcp029_odBoxOk 7
      ⟨14787, 15299, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_41 :
    pcp029_odBoxOk 7
      ⟨15299, 15811, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_42 :
    pcp029_odBoxOk 7
      ⟨15811, 16323, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_43 :
    pcp029_odBoxOk 7
      ⟨16323, 16835, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_44 :
    pcp029_odBoxOk 7
      ⟨16835, 17347, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_45 :
    pcp029_odBoxOk 7
      ⟨17347, 17859, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_46 :
    pcp029_odBoxOk 7
      ⟨17859, 18371, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_47 :
    pcp029_odBoxOk 7
      ⟨18371, 18883, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_48 :
    pcp029_odBoxOk 7
      ⟨18883, 19395, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_49 :
    pcp029_odBoxOk 7
      ⟨19395, 19907, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_50 :
    pcp029_odBoxOk 7
      ⟨19907, 20419, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_51 :
    pcp029_odBoxOk 7
      ⟨20419, 20931, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_52 :
    pcp029_odBoxOk 7
      ⟨20931, 21443, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_53 :
    pcp029_odBoxOk 7
      ⟨21443, 22467, 1024, 28, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_54 :
    pcp029_odBoxOk 7
      ⟨22467, 23491, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_55 :
    pcp029_odBoxOk 7
      ⟨23491, 24515, 1024, 26, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_56 :
    pcp029_odBoxOk 7
      ⟨24515, 25539, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_57 :
    pcp029_odBoxOk 7
      ⟨25539, 26563, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_58 :
    pcp029_odBoxOk 7
      ⟨26563, 27587, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_59 :
    pcp029_odBoxOk 7
      ⟨27587, 28611, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_60 :
    pcp029_odBoxOk 7
      ⟨28611, 29635, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_61 :
    pcp029_odBoxOk 7
      ⟨29635, 30659, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_62 :
    pcp029_odBoxOk 7
      ⟨30659, 31683, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_63 :
    pcp029_odBoxOk 7
      ⟨31683, 32707, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_64 :
    pcp029_odBoxOk 7
      ⟨32707, 34755, 1024, 17, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_65 :
    pcp029_odBoxOk 7
      ⟨34755, 36803, 1024, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_66 :
    pcp029_odBoxOk 7
      ⟨36803, 38851, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_67 :
    pcp029_odBoxOk 7
      ⟨38851, 40899, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_68 :
    pcp029_odBoxOk 7
      ⟨40899, 42947, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_69 :
    pcp029_odBoxOk 7
      ⟨42947, 44995, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_70 :
    pcp029_odBoxOk 7
      ⟨44995, 47043, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od7_s1_71 :
    pcp029_odBoxOk 7
      ⟨47043, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp029_od7_s1_boxes : List OddFastBox :=
  [⟨9141, 9143, 1024, 46, 12, 1, false⟩, ⟨9143, 9147, 1024, 46, 12, 1, false⟩,
   ⟨9147, 9155, 1024, 40, 11, 1, false⟩, ⟨9155, 9171, 1024, 40, 12, 1, false⟩,
   ⟨9171, 9187, 1024, 40, 11, 1, false⟩, ⟨9187, 9219, 1024, 40, 12, 1, false⟩,
   ⟨9219, 9251, 1024, 39, 10, 1, false⟩, ⟨9251, 9283, 1024, 39, 10, 1, false⟩,
   ⟨9283, 9315, 1024, 39, 9, 1, false⟩, ⟨9315, 9347, 1024, 39, 9, 1, false⟩,
   ⟨9347, 9411, 1024, 39, 11, 1, false⟩, ⟨9411, 9475, 1024, 39, 9, 1, false⟩,
   ⟨9475, 9539, 1024, 39, 9, 1, false⟩, ⟨9539, 9603, 1024, 39, 8, 1, false⟩,
   ⟨9603, 9667, 1024, 39, 8, 1, false⟩, ⟨9667, 9731, 1024, 39, 8, 1, false⟩,
   ⟨9731, 9795, 1024, 39, 7, 1, false⟩, ⟨9795, 9923, 1024, 39, 9, 1, false⟩,
   ⟨9923, 10051, 1024, 39, 8, 1, false⟩, ⟨10051, 10179, 1024, 39, 8, 1, false⟩,
   ⟨10179, 10307, 1024, 39, 7, 1, false⟩, ⟨10307, 10435, 1024, 38, 7, 1, false⟩,
   ⟨10435, 10563, 1024, 38, 7, 1, false⟩, ⟨10563, 10691, 1024, 38, 6, 1, false⟩,
   ⟨10691, 10819, 1024, 38, 6, 1, false⟩, ⟨10819, 10947, 1024, 38, 6, 1, false⟩,
   ⟨10947, 11203, 1024, 38, 8, 1, false⟩, ⟨11203, 11459, 1024, 38, 7, 1, false⟩,
   ⟨11459, 11715, 1024, 37, 7, 1, false⟩, ⟨11715, 11971, 1024, 37, 6, 1, false⟩,
   ⟨11971, 12227, 1024, 37, 6, 1, false⟩, ⟨12227, 12483, 1024, 37, 6, 1, false⟩,
   ⟨12483, 12739, 1024, 36, 6, 1, false⟩, ⟨12739, 12995, 1024, 36, 6, 1, false⟩,
   ⟨12995, 13251, 1024, 36, 6, 1, false⟩, ⟨13251, 13507, 1024, 36, 6, 1, false⟩,
   ⟨13507, 13763, 1024, 35, 5, 1, false⟩, ⟨13763, 14019, 1024, 35, 5, 1, false⟩,
   ⟨14019, 14275, 1024, 35, 5, 1, false⟩, ⟨14275, 14787, 1024, 35, 8, 1, false⟩,
   ⟨14787, 15299, 1024, 34, 7, 1, false⟩, ⟨15299, 15811, 1024, 34, 6, 1, false⟩,
   ⟨15811, 16323, 1024, 33, 6, 1, false⟩, ⟨16323, 16835, 1024, 33, 6, 1, false⟩,
   ⟨16835, 17347, 1024, 32, 6, 1, false⟩, ⟨17347, 17859, 1024, 32, 6, 1, false⟩,
   ⟨17859, 18371, 1024, 31, 5, 1, false⟩, ⟨18371, 18883, 1024, 31, 5, 1, false⟩,
   ⟨18883, 19395, 1024, 30, 5, 1, false⟩, ⟨19395, 19907, 1024, 30, 5, 1, false⟩,
   ⟨19907, 20419, 1024, 29, 6, 0, false⟩, ⟨20419, 20931, 1024, 29, 6, 0, false⟩,
   ⟨20931, 21443, 1024, 28, 5, 0, false⟩, ⟨21443, 22467, 1024, 28, 8, 1, false⟩,
   ⟨22467, 23491, 1024, 27, 6, 1, false⟩, ⟨23491, 24515, 1024, 26, 7, 0, false⟩,
   ⟨24515, 25539, 1024, 25, 6, 0, false⟩, ⟨25539, 26563, 1024, 24, 5, 0, false⟩,
   ⟨26563, 27587, 1024, 23, 5, 0, false⟩, ⟨27587, 28611, 1024, 22, 5, 0, false⟩,
   ⟨28611, 29635, 1024, 21, 5, 0, false⟩, ⟨29635, 30659, 1024, 20, 4, 0, false⟩,
   ⟨30659, 31683, 1024, 19, 4, 0, false⟩, ⟨31683, 32707, 1024, 18, 4, 0, false⟩,
   ⟨32707, 34755, 1024, 17, 8, 0, false⟩, ⟨34755, 36803, 1024, 15, 6, 0, false⟩,
   ⟨36803, 38851, 1024, 13, 5, 0, false⟩, ⟨38851, 40899, 1024, 11, 5, 0, false⟩,
   ⟨40899, 42947, 1024, 9, 5, 0, false⟩, ⟨42947, 44995, 1024, 7, 4, 0, false⟩,
   ⟨44995, 47043, 1024, 5, 4, 0, false⟩, ⟨47043, 49152, 1024, 3, 3, 0, false⟩]
theorem pcp029_od7_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 7 48 1 49152 1024 9141 1024 pcp029_od7_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od7_s1_71 <|
  checkOddSegFast_nil (by decide)

theorem pcp029_od7_s1 :
    OnRect 2060 2068 5465 5490 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 7
        9141 1024 49152 1024) :=
  pcp029_oddSeg 7 9141 1024 (by decide) 49152 1024 (by decide)
    pcp029_od7_s1_boxes rfl pcp029_od7_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
