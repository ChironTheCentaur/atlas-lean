/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP019Core

/-!
# Parent Odd Continuum Chunk 7 for `[1027/2000,103/200]x[517/400,521/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp019_od7_s0_0 :
    pcp019_odBoxOk 7
      ⟨64, 65, 8, 40, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp019_od7_s0_1 :
    pcp019_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp019_od7_s0_2 :
    pcp019_odBoxOk 7
      ⟨131, 132, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp019_od7_s0_3 :
    pcp019_odBoxOk 7
      ⟨264, 265, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp019_od7_s0_4 :
    pcp019_odBoxOk 7
      ⟨265, 266, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp019_od7_s0_5 :
    pcp019_odBoxOk 7
      ⟨266, 267, 32, 40, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp019_od7_s0_6 :
    pcp019_odBoxOk 7
      ⟨267, 268, 32, 40, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp019_od7_s0_7 :
    pcp019_odBoxOk 7
      ⟨536, 537, 64, 40, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp019_od7_s0_8 :
    pcp019_odBoxOk 7
      ⟨1074, 1075, 128, 40, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp019_od7_s0_9 :
    pcp019_odBoxOk 7
      ⟨2150, 2151, 256, 46, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp019_od7_s0_10 :
    pcp019_odBoxOk 7
      ⟨4302, 4303, 512, 46, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp019_od7_s0_11 :
    pcp019_odBoxOk 7
      ⟨8606, 8607, 1024, 46, 17, 4, true⟩ = true := by
  decide +kernel
def pcp019_od7_s0_boxes : List OddFastBox :=
  [⟨64, 65, 8, 40, 12, 4, true⟩, ⟨130, 131, 16, 40, 9, 1, true⟩, ⟨131, 132, 16, 40, 10, 1, true⟩,
   ⟨264, 265, 32, 40, 9, 1, true⟩, ⟨265, 266, 32, 40, 10, 1, true⟩,
   ⟨266, 267, 32, 40, 11, 1, true⟩, ⟨267, 268, 32, 40, 13, 1, true⟩,
   ⟨536, 537, 64, 40, 12, 1, true⟩, ⟨1074, 1075, 128, 40, 13, 1, true⟩,
   ⟨2150, 2151, 256, 46, 12, 4, true⟩, ⟨4302, 4303, 512, 46, 13, 4, true⟩,
   ⟨8606, 8607, 1024, 46, 17, 4, true⟩]
theorem pcp019_od7_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp019_pPos pcp019_pNeg pcp019_pPosCol pcp019_pNegCol
      1027 1030 2585 2605 2000 7 48 1 8607 1024 64 8 pcp019_od7_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp019_od7_s0 :
    OnRect 1027 1030 2585 2605 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp019_alpha 48 1 7
        64 8 8607 1024) :=
  pcp019_oddSeg 7 64 8 (by decide) 8607 1024 (by decide)
    pcp019_od7_s0_boxes rfl pcp019_od7_s0_ok

theorem pcp019_od7_s1_0 :
    pcp019_odBoxOk 7
      ⟨8751, 8753, 1024, 46, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_1 :
    pcp019_odBoxOk 7
      ⟨8753, 8757, 1024, 46, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_2 :
    pcp019_odBoxOk 7
      ⟨8757, 8765, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_3 :
    pcp019_odBoxOk 7
      ⟨8765, 8781, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_4 :
    pcp019_odBoxOk 7
      ⟨8781, 8797, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_5 :
    pcp019_odBoxOk 7
      ⟨8797, 8829, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_6 :
    pcp019_odBoxOk 7
      ⟨8829, 8861, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_7 :
    pcp019_odBoxOk 7
      ⟨8861, 8893, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_8 :
    pcp019_odBoxOk 7
      ⟨8893, 8925, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_9 :
    pcp019_odBoxOk 7
      ⟨8925, 8957, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_10 :
    pcp019_odBoxOk 7
      ⟨8957, 9021, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_11 :
    pcp019_odBoxOk 7
      ⟨9021, 9085, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_12 :
    pcp019_odBoxOk 7
      ⟨9085, 9149, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_13 :
    pcp019_odBoxOk 7
      ⟨9149, 9213, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_14 :
    pcp019_odBoxOk 7
      ⟨9213, 9277, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_15 :
    pcp019_odBoxOk 7
      ⟨9277, 9341, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_16 :
    pcp019_odBoxOk 7
      ⟨9341, 9405, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_17 :
    pcp019_odBoxOk 7
      ⟨9405, 9469, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_18 :
    pcp019_odBoxOk 7
      ⟨9469, 9533, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_19 :
    pcp019_odBoxOk 7
      ⟨9533, 9597, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_20 :
    pcp019_odBoxOk 7
      ⟨9597, 9661, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_21 :
    pcp019_odBoxOk 7
      ⟨9661, 9789, 1024, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_22 :
    pcp019_odBoxOk 7
      ⟨9789, 9917, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_23 :
    pcp019_odBoxOk 7
      ⟨9917, 10045, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_24 :
    pcp019_odBoxOk 7
      ⟨10045, 10173, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_25 :
    pcp019_odBoxOk 7
      ⟨10173, 10301, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_26 :
    pcp019_odBoxOk 7
      ⟨10301, 10429, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_27 :
    pcp019_odBoxOk 7
      ⟨10429, 10557, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_28 :
    pcp019_odBoxOk 7
      ⟨10557, 10685, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_29 :
    pcp019_odBoxOk 7
      ⟨10685, 10813, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_30 :
    pcp019_odBoxOk 7
      ⟨10813, 10941, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_31 :
    pcp019_odBoxOk 7
      ⟨10941, 11069, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_32 :
    pcp019_odBoxOk 7
      ⟨11069, 11197, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_33 :
    pcp019_odBoxOk 7
      ⟨11197, 11325, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_34 :
    pcp019_odBoxOk 7
      ⟨11325, 11581, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_35 :
    pcp019_odBoxOk 7
      ⟨11581, 11837, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_36 :
    pcp019_odBoxOk 7
      ⟨11837, 12093, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_37 :
    pcp019_odBoxOk 7
      ⟨12093, 12349, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_38 :
    pcp019_odBoxOk 7
      ⟨12349, 12605, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_39 :
    pcp019_odBoxOk 7
      ⟨12605, 12861, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_40 :
    pcp019_odBoxOk 7
      ⟨12861, 13117, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_41 :
    pcp019_odBoxOk 7
      ⟨13117, 13373, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_42 :
    pcp019_odBoxOk 7
      ⟨13373, 13629, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_43 :
    pcp019_odBoxOk 7
      ⟨13629, 13885, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_44 :
    pcp019_odBoxOk 7
      ⟨13885, 14141, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_45 :
    pcp019_odBoxOk 7
      ⟨14141, 14397, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_46 :
    pcp019_odBoxOk 7
      ⟨14397, 14909, 1024, 34, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_47 :
    pcp019_odBoxOk 7
      ⟨14909, 15421, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_48 :
    pcp019_odBoxOk 7
      ⟨15421, 15933, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_49 :
    pcp019_odBoxOk 7
      ⟨15933, 16445, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_50 :
    pcp019_odBoxOk 7
      ⟨16445, 16957, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_51 :
    pcp019_odBoxOk 7
      ⟨16957, 17469, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_52 :
    pcp019_odBoxOk 7
      ⟨17469, 17981, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_53 :
    pcp019_odBoxOk 7
      ⟨17981, 18493, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_54 :
    pcp019_odBoxOk 7
      ⟨18493, 19005, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_55 :
    pcp019_odBoxOk 7
      ⟨19005, 19517, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_56 :
    pcp019_odBoxOk 7
      ⟨19517, 20029, 1024, 29, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_57 :
    pcp019_odBoxOk 7
      ⟨20029, 20541, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_58 :
    pcp019_odBoxOk 7
      ⟨20541, 21053, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_59 :
    pcp019_odBoxOk 7
      ⟨21053, 22077, 1024, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_60 :
    pcp019_odBoxOk 7
      ⟨22077, 23101, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_61 :
    pcp019_odBoxOk 7
      ⟨23101, 24125, 1024, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_62 :
    pcp019_odBoxOk 7
      ⟨24125, 25149, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_63 :
    pcp019_odBoxOk 7
      ⟨25149, 26173, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_64 :
    pcp019_odBoxOk 7
      ⟨26173, 27197, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_65 :
    pcp019_odBoxOk 7
      ⟨27197, 28221, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_66 :
    pcp019_odBoxOk 7
      ⟨28221, 29245, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_67 :
    pcp019_odBoxOk 7
      ⟨29245, 30269, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_68 :
    pcp019_odBoxOk 7
      ⟨30269, 31293, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_69 :
    pcp019_odBoxOk 7
      ⟨31293, 32317, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_70 :
    pcp019_odBoxOk 7
      ⟨32317, 33341, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_71 :
    pcp019_odBoxOk 7
      ⟨33341, 35389, 1024, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_72 :
    pcp019_odBoxOk 7
      ⟨35389, 37437, 1024, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_73 :
    pcp019_odBoxOk 7
      ⟨37437, 39485, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_74 :
    pcp019_odBoxOk 7
      ⟨39485, 41533, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_75 :
    pcp019_odBoxOk 7
      ⟨41533, 43581, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_76 :
    pcp019_odBoxOk 7
      ⟨43581, 45629, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_77 :
    pcp019_odBoxOk 7
      ⟨91258, 94781, 2048, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od7_s1_78 :
    pcp019_odBoxOk 7
      ⟨94781, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp019_od7_s1_boxes : List OddFastBox :=
  [⟨8751, 8753, 1024, 46, 12, 1, false⟩, ⟨8753, 8757, 1024, 46, 12, 1, false⟩,
   ⟨8757, 8765, 1024, 40, 12, 1, false⟩, ⟨8765, 8781, 1024, 40, 12, 1, false⟩,
   ⟨8781, 8797, 1024, 40, 11, 1, false⟩, ⟨8797, 8829, 1024, 40, 12, 1, false⟩,
   ⟨8829, 8861, 1024, 40, 11, 1, false⟩, ⟨8861, 8893, 1024, 40, 10, 1, false⟩,
   ⟨8893, 8925, 1024, 40, 10, 1, false⟩, ⟨8925, 8957, 1024, 40, 9, 1, false⟩,
   ⟨8957, 9021, 1024, 40, 13, 1, false⟩, ⟨9021, 9085, 1024, 40, 10, 1, false⟩,
   ⟨9085, 9149, 1024, 40, 9, 1, false⟩, ⟨9149, 9213, 1024, 40, 9, 1, false⟩,
   ⟨9213, 9277, 1024, 40, 9, 1, false⟩, ⟨9277, 9341, 1024, 39, 8, 1, false⟩,
   ⟨9341, 9405, 1024, 39, 8, 1, false⟩, ⟨9405, 9469, 1024, 39, 8, 1, false⟩,
   ⟨9469, 9533, 1024, 39, 8, 1, false⟩, ⟨9533, 9597, 1024, 39, 8, 1, false⟩,
   ⟨9597, 9661, 1024, 39, 7, 1, false⟩, ⟨9661, 9789, 1024, 39, 11, 1, false⟩,
   ⟨9789, 9917, 1024, 39, 9, 1, false⟩, ⟨9917, 10045, 1024, 39, 8, 1, false⟩,
   ⟨10045, 10173, 1024, 39, 8, 1, false⟩, ⟨10173, 10301, 1024, 39, 7, 1, false⟩,
   ⟨10301, 10429, 1024, 38, 7, 1, false⟩, ⟨10429, 10557, 1024, 38, 7, 1, false⟩,
   ⟨10557, 10685, 1024, 38, 7, 1, false⟩, ⟨10685, 10813, 1024, 38, 7, 1, false⟩,
   ⟨10813, 10941, 1024, 38, 6, 1, false⟩, ⟨10941, 11069, 1024, 38, 6, 1, false⟩,
   ⟨11069, 11197, 1024, 38, 6, 1, false⟩, ⟨11197, 11325, 1024, 38, 6, 1, false⟩,
   ⟨11325, 11581, 1024, 37, 8, 1, false⟩, ⟨11581, 11837, 1024, 37, 7, 1, false⟩,
   ⟨11837, 12093, 1024, 37, 7, 1, false⟩, ⟨12093, 12349, 1024, 37, 6, 1, false⟩,
   ⟨12349, 12605, 1024, 36, 6, 1, false⟩, ⟨12605, 12861, 1024, 36, 6, 1, false⟩,
   ⟨12861, 13117, 1024, 36, 6, 1, false⟩, ⟨13117, 13373, 1024, 36, 6, 1, false⟩,
   ⟨13373, 13629, 1024, 35, 5, 1, false⟩, ⟨13629, 13885, 1024, 35, 5, 1, false⟩,
   ⟨13885, 14141, 1024, 35, 5, 1, false⟩, ⟨14141, 14397, 1024, 35, 5, 1, false⟩,
   ⟨14397, 14909, 1024, 34, 9, 1, false⟩, ⟨14909, 15421, 1024, 34, 7, 1, false⟩,
   ⟨15421, 15933, 1024, 33, 6, 1, false⟩, ⟨15933, 16445, 1024, 33, 6, 1, false⟩,
   ⟨16445, 16957, 1024, 32, 5, 1, false⟩, ⟨16957, 17469, 1024, 32, 5, 1, false⟩,
   ⟨17469, 17981, 1024, 31, 5, 1, false⟩, ⟨17981, 18493, 1024, 31, 5, 1, false⟩,
   ⟨18493, 19005, 1024, 30, 5, 1, false⟩, ⟨19005, 19517, 1024, 30, 5, 1, false⟩,
   ⟨19517, 20029, 1024, 29, 4, 1, false⟩, ⟨20029, 20541, 1024, 29, 6, 0, false⟩,
   ⟨20541, 21053, 1024, 28, 5, 0, false⟩, ⟨21053, 22077, 1024, 28, 7, 1, false⟩,
   ⟨22077, 23101, 1024, 27, 6, 1, false⟩, ⟨23101, 24125, 1024, 26, 5, 1, false⟩,
   ⟨24125, 25149, 1024, 25, 6, 0, false⟩, ⟨25149, 26173, 1024, 24, 5, 0, false⟩,
   ⟨26173, 27197, 1024, 23, 5, 0, false⟩, ⟨27197, 28221, 1024, 22, 5, 0, false⟩,
   ⟨28221, 29245, 1024, 21, 5, 0, false⟩, ⟨29245, 30269, 1024, 20, 4, 0, false⟩,
   ⟨30269, 31293, 1024, 19, 4, 0, false⟩, ⟨31293, 32317, 1024, 18, 4, 0, false⟩,
   ⟨32317, 33341, 1024, 17, 4, 0, false⟩, ⟨33341, 35389, 1024, 16, 6, 1, false⟩,
   ⟨35389, 37437, 1024, 14, 6, 0, false⟩, ⟨37437, 39485, 1024, 12, 5, 0, false⟩,
   ⟨39485, 41533, 1024, 10, 5, 0, false⟩, ⟨41533, 43581, 1024, 8, 5, 0, false⟩,
   ⟨43581, 45629, 1024, 6, 4, 0, false⟩, ⟨91258, 94781, 2048, 4, 4, 0, false⟩,
   ⟨94781, 98304, 2048, 2, 2, 0, false⟩]
theorem pcp019_od7_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp019_pPos pcp019_pNeg pcp019_pPosCol pcp019_pNegCol
      1027 1030 2585 2605 2000 7 48 1 98304 2048 8751 1024 pcp019_od7_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od7_s1_78 <|
  checkOddSegFast_nil (by decide)

theorem pcp019_od7_s1 :
    OnRect 1027 1030 2585 2605 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp019_alpha 48 1 7
        8751 1024 98304 2048) :=
  pcp019_oddSeg 7 8751 1024 (by decide) 98304 2048 (by decide)
    pcp019_od7_s1_boxes rfl pcp019_od7_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
