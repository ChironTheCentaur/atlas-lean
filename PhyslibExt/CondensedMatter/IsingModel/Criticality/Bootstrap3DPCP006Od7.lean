/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP006Core

/-!
# Parent Odd Continuum Chunk 7 for `[103/200,517/1000]x[139/100,557/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp006_od7_s0_0 :
    pcp006_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od7_s0_1 :
    pcp006_odBoxOk 7
      ⟨65, 66, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od7_s0_2 :
    pcp006_odBoxOk 7
      ⟨66, 67, 8, 40, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od7_s0_3 :
    pcp006_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od7_s0_4 :
    pcp006_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od7_s0_5 :
    pcp006_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s0_6 :
    pcp006_odBoxOk 7
      ⟨137, 138, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s0_7 :
    pcp006_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s0_8 :
    pcp006_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s0_9 :
    pcp006_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s0_10 :
    pcp006_odBoxOk 7
      ⟨279, 280, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s0_11 :
    pcp006_odBoxOk 7
      ⟨280, 281, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s0_12 :
    pcp006_odBoxOk 7
      ⟨562, 563, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s0_13 :
    pcp006_odBoxOk 7
      ⟨563, 564, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s0_14 :
    pcp006_odBoxOk 7
      ⟨1128, 1129, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s0_15 :
    pcp006_odBoxOk 7
      ⟨1129, 1130, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s0_16 :
    pcp006_odBoxOk 7
      ⟨2260, 2261, 256, 46, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s0_17 :
    pcp006_odBoxOk 7
      ⟨2261, 2262, 256, 46, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s0_18 :
    pcp006_odBoxOk 7
      ⟨9048, 9049, 1024, 46, 16, 1, false⟩ = true := by
  decide +kernel
def pcp006_od7_s0_boxes : List OddFastBox :=
  [⟨64, 65, 8, 40, 10, 1, true⟩, ⟨65, 66, 8, 40, 10, 1, true⟩, ⟨66, 67, 8, 40, 12, 1, true⟩,
   ⟨134, 135, 16, 40, 9, 1, true⟩, ⟨135, 136, 16, 40, 9, 1, true⟩,
   ⟨136, 137, 16, 40, 10, 1, false⟩, ⟨137, 138, 16, 40, 11, 1, false⟩,
   ⟨276, 277, 32, 40, 9, 1, false⟩, ⟨277, 278, 32, 40, 10, 1, false⟩,
   ⟨278, 279, 32, 40, 10, 1, false⟩, ⟨279, 280, 32, 40, 11, 1, false⟩,
   ⟨280, 281, 32, 40, 12, 1, false⟩, ⟨562, 563, 64, 40, 11, 1, false⟩,
   ⟨563, 564, 64, 40, 12, 1, false⟩, ⟨1128, 1129, 128, 40, 12, 1, false⟩,
   ⟨1129, 1130, 128, 40, 12, 1, false⟩, ⟨2260, 2261, 256, 46, 13, 1, false⟩,
   ⟨2261, 2262, 256, 46, 14, 1, false⟩, ⟨9048, 9049, 1024, 46, 16, 1, false⟩]
theorem pcp006_od7_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 7 48 1 9049 1024 64 8 pcp006_od7_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp006_od7_s0 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 7
        64 8 9049 1024) :=
  pcp006_oddSeg 7 64 8 (by decide) 9049 1024 (by decide)
    pcp006_od7_s0_boxes rfl pcp006_od7_s0_ok

theorem pcp006_od7_s1_0 :
    pcp006_odBoxOk 7
      ⟨9081, 9083, 1024, 46, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_1 :
    pcp006_odBoxOk 7
      ⟨9083, 9087, 1024, 46, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_2 :
    pcp006_odBoxOk 7
      ⟨9087, 9095, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_3 :
    pcp006_odBoxOk 7
      ⟨9095, 9111, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_4 :
    pcp006_odBoxOk 7
      ⟨9111, 9127, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_5 :
    pcp006_odBoxOk 7
      ⟨9127, 9159, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_6 :
    pcp006_odBoxOk 7
      ⟨9159, 9191, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_7 :
    pcp006_odBoxOk 7
      ⟨9191, 9223, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_8 :
    pcp006_odBoxOk 7
      ⟨9223, 9255, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_9 :
    pcp006_odBoxOk 7
      ⟨9255, 9319, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_10 :
    pcp006_odBoxOk 7
      ⟨9319, 9383, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_11 :
    pcp006_odBoxOk 7
      ⟨9383, 9447, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_12 :
    pcp006_odBoxOk 7
      ⟨9447, 9511, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_13 :
    pcp006_odBoxOk 7
      ⟨9511, 9639, 1024, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_14 :
    pcp006_odBoxOk 7
      ⟨9639, 9767, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_15 :
    pcp006_odBoxOk 7
      ⟨9767, 9895, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_16 :
    pcp006_odBoxOk 7
      ⟨9895, 10023, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_17 :
    pcp006_odBoxOk 7
      ⟨10023, 10151, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_18 :
    pcp006_odBoxOk 7
      ⟨10151, 10279, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_19 :
    pcp006_odBoxOk 7
      ⟨10279, 10535, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_20 :
    pcp006_odBoxOk 7
      ⟨10535, 10791, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_21 :
    pcp006_odBoxOk 7
      ⟨10791, 11047, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_22 :
    pcp006_odBoxOk 7
      ⟨11047, 11303, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_23 :
    pcp006_odBoxOk 7
      ⟨11303, 11559, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_24 :
    pcp006_odBoxOk 7
      ⟨11559, 11815, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_25 :
    pcp006_odBoxOk 7
      ⟨11815, 12071, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_26 :
    pcp006_odBoxOk 7
      ⟨12071, 12327, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_27 :
    pcp006_odBoxOk 7
      ⟨12327, 12583, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_28 :
    pcp006_odBoxOk 7
      ⟨12583, 13095, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_29 :
    pcp006_odBoxOk 7
      ⟨13095, 13607, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_30 :
    pcp006_odBoxOk 7
      ⟨13607, 14119, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_31 :
    pcp006_odBoxOk 7
      ⟨14119, 14631, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_32 :
    pcp006_odBoxOk 7
      ⟨14631, 15143, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_33 :
    pcp006_odBoxOk 7
      ⟨15143, 15655, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_34 :
    pcp006_odBoxOk 7
      ⟨15655, 16167, 1024, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_35 :
    pcp006_odBoxOk 7
      ⟨16167, 16679, 1024, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_36 :
    pcp006_odBoxOk 7
      ⟨16679, 17191, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_37 :
    pcp006_odBoxOk 7
      ⟨17191, 17703, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_38 :
    pcp006_odBoxOk 7
      ⟨17703, 18215, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_39 :
    pcp006_odBoxOk 7
      ⟨18215, 18727, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_40 :
    pcp006_odBoxOk 7
      ⟨18727, 19239, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_41 :
    pcp006_odBoxOk 7
      ⟨19239, 19751, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_42 :
    pcp006_odBoxOk 7
      ⟨19751, 20775, 1024, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_43 :
    pcp006_odBoxOk 7
      ⟨20775, 21799, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_44 :
    pcp006_odBoxOk 7
      ⟨21799, 22823, 1024, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_45 :
    pcp006_odBoxOk 7
      ⟨22823, 23847, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_46 :
    pcp006_odBoxOk 7
      ⟨23847, 24871, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_47 :
    pcp006_odBoxOk 7
      ⟨24871, 25895, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_48 :
    pcp006_odBoxOk 7
      ⟨25895, 26919, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_49 :
    pcp006_odBoxOk 7
      ⟨26919, 27943, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_50 :
    pcp006_odBoxOk 7
      ⟨27943, 28967, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_51 :
    pcp006_odBoxOk 7
      ⟨28967, 29991, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_52 :
    pcp006_odBoxOk 7
      ⟨29991, 31015, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_53 :
    pcp006_odBoxOk 7
      ⟨31015, 32039, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_54 :
    pcp006_odBoxOk 7
      ⟨32039, 33063, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_55 :
    pcp006_odBoxOk 7
      ⟨33063, 34087, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_56 :
    pcp006_odBoxOk 7
      ⟨34087, 36135, 1024, 15, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_57 :
    pcp006_odBoxOk 7
      ⟨36135, 38183, 1024, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_58 :
    pcp006_odBoxOk 7
      ⟨38183, 40231, 1024, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_59 :
    pcp006_odBoxOk 7
      ⟨40231, 42279, 1024, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_60 :
    pcp006_odBoxOk 7
      ⟨42279, 44327, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_61 :
    pcp006_odBoxOk 7
      ⟨44327, 46375, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od7_s1_62 :
    pcp006_odBoxOk 7
      ⟨46375, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp006_od7_s1_boxes : List OddFastBox :=
  [⟨9081, 9083, 1024, 46, 13, 1, false⟩, ⟨9083, 9087, 1024, 46, 13, 1, false⟩,
   ⟨9087, 9095, 1024, 40, 12, 1, false⟩, ⟨9095, 9111, 1024, 40, 12, 1, false⟩,
   ⟨9111, 9127, 1024, 40, 11, 1, false⟩, ⟨9127, 9159, 1024, 40, 13, 1, false⟩,
   ⟨9159, 9191, 1024, 40, 10, 1, false⟩, ⟨9191, 9223, 1024, 40, 10, 1, false⟩,
   ⟨9223, 9255, 1024, 39, 9, 1, false⟩, ⟨9255, 9319, 1024, 39, 10, 1, false⟩,
   ⟨9319, 9383, 1024, 39, 9, 1, false⟩, ⟨9383, 9447, 1024, 39, 8, 1, false⟩,
   ⟨9447, 9511, 1024, 39, 8, 1, false⟩, ⟨9511, 9639, 1024, 39, 11, 1, false⟩,
   ⟨9639, 9767, 1024, 39, 8, 1, false⟩, ⟨9767, 9895, 1024, 39, 7, 1, false⟩,
   ⟨9895, 10023, 1024, 39, 7, 1, false⟩, ⟨10023, 10151, 1024, 39, 7, 1, false⟩,
   ⟨10151, 10279, 1024, 39, 7, 1, false⟩, ⟨10279, 10535, 1024, 38, 9, 1, false⟩,
   ⟨10535, 10791, 1024, 38, 7, 1, false⟩, ⟨10791, 11047, 1024, 38, 7, 1, false⟩,
   ⟨11047, 11303, 1024, 38, 6, 1, false⟩, ⟨11303, 11559, 1024, 37, 6, 1, false⟩,
   ⟨11559, 11815, 1024, 37, 6, 1, false⟩, ⟨11815, 12071, 1024, 37, 6, 1, false⟩,
   ⟨12071, 12327, 1024, 37, 5, 1, false⟩, ⟨12327, 12583, 1024, 36, 5, 1, false⟩,
   ⟨12583, 13095, 1024, 36, 8, 1, false⟩, ⟨13095, 13607, 1024, 36, 7, 1, false⟩,
   ⟨13607, 14119, 1024, 35, 6, 1, false⟩, ⟨14119, 14631, 1024, 35, 6, 1, false⟩,
   ⟨14631, 15143, 1024, 34, 6, 1, false⟩, ⟨15143, 15655, 1024, 34, 5, 1, false⟩,
   ⟨15655, 16167, 1024, 33, 6, 0, false⟩, ⟨16167, 16679, 1024, 33, 6, 0, false⟩,
   ⟨16679, 17191, 1024, 32, 5, 0, false⟩, ⟨17191, 17703, 1024, 32, 5, 0, false⟩,
   ⟨17703, 18215, 1024, 31, 5, 0, false⟩, ⟨18215, 18727, 1024, 31, 5, 0, false⟩,
   ⟨18727, 19239, 1024, 30, 5, 0, false⟩, ⟨19239, 19751, 1024, 30, 5, 0, false⟩,
   ⟨19751, 20775, 1024, 29, 7, 1, false⟩, ⟨20775, 21799, 1024, 28, 6, 1, false⟩,
   ⟨21799, 22823, 1024, 27, 6, 0, false⟩, ⟨22823, 23847, 1024, 26, 6, 0, false⟩,
   ⟨23847, 24871, 1024, 25, 6, 0, false⟩, ⟨24871, 25895, 1024, 24, 5, 0, false⟩,
   ⟨25895, 26919, 1024, 23, 5, 0, false⟩, ⟨26919, 27943, 1024, 22, 5, 0, false⟩,
   ⟨27943, 28967, 1024, 21, 5, 0, false⟩, ⟨28967, 29991, 1024, 20, 5, 0, false⟩,
   ⟨29991, 31015, 1024, 19, 5, 0, false⟩, ⟨31015, 32039, 1024, 18, 5, 0, false⟩,
   ⟨32039, 33063, 1024, 17, 4, 0, false⟩, ⟨33063, 34087, 1024, 16, 4, 0, false⟩,
   ⟨34087, 36135, 1024, 15, 8, 1, false⟩, ⟨36135, 38183, 1024, 13, 6, 0, false⟩,
   ⟨38183, 40231, 1024, 11, 6, 0, false⟩, ⟨40231, 42279, 1024, 9, 6, 0, false⟩,
   ⟨42279, 44327, 1024, 7, 5, 0, false⟩, ⟨44327, 46375, 1024, 5, 4, 0, false⟩,
   ⟨46375, 49152, 1024, 3, 3, 0, false⟩]
theorem pcp006_od7_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 7 48 1 49152 1024 9081 1024 pcp006_od7_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od7_s1_62 <|
  checkOddSegFast_nil (by decide)

theorem pcp006_od7_s1 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 7
        9081 1024 49152 1024) :=
  pcp006_oddSeg 7 9081 1024 (by decide) 49152 1024 (by decide)
    pcp006_od7_s1_boxes rfl pcp006_od7_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
