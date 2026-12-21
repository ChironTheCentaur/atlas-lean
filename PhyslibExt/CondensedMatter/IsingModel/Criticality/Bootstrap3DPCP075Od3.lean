/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP075Core

/-!
# Parent Odd Continuum Chunk 3 for `[509/1000,1021/2000]x[509/400,513/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp075_od3_s0_0 :
    pcp075_odBoxOk 3
      ⟨128, 129, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp075_od3_s0_1 :
    pcp075_odBoxOk 3
      ⟨129, 130, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp075_od3_s0_2 :
    pcp075_odBoxOk 3
      ⟨130, 131, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp075_od3_s0_3 :
    pcp075_odBoxOk 3
      ⟨262, 263, 64, 44, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp075_od3_s0_4 :
    pcp075_odBoxOk 3
      ⟨526, 527, 128, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp075_od3_s0_5 :
    pcp075_odBoxOk 3
      ⟨1054, 1055, 256, 50, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp075_od3_s0_6 :
    pcp075_odBoxOk 3
      ⟨2110, 2111, 512, 50, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp075_od3_s0_7 :
    pcp075_odBoxOk 3
      ⟨4222, 4223, 1024, 50, 17, 4, true⟩ = true := by
  decide +kernel
def pcp075_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 13, 1, true⟩, ⟨129, 130, 32, 44, 14, 1, true⟩,
   ⟨130, 131, 32, 44, 14, 4, true⟩, ⟨262, 263, 64, 44, 13, 4, true⟩,
   ⟨526, 527, 128, 44, 14, 4, true⟩, ⟨1054, 1055, 256, 50, 14, 4, true⟩,
   ⟨2110, 2111, 512, 50, 15, 4, true⟩, ⟨4222, 4223, 1024, 50, 17, 4, true⟩]
theorem pcp075_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp075_pPos pcp075_pNeg pcp075_pPosCol pcp075_pNegCol
      1018 1021 2545 2565 2000 3 48 1 4223 1024 128 32 pcp075_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp075_od3_s0 :
    OnRect 1018 1021 2545 2565 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp075_alpha 48 1 3
        128 32 4223 1024) :=
  pcp075_oddSeg 3 128 32 (by decide) 4223 1024 (by decide)
    pcp075_od3_s0_boxes rfl pcp075_od3_s0_ok

theorem pcp075_od3_s1_0 :
    pcp075_odBoxOk 3
      ⟨4943, 4945, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_1 :
    pcp075_odBoxOk 3
      ⟨4945, 4949, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_2 :
    pcp075_odBoxOk 3
      ⟨4949, 4957, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_3 :
    pcp075_odBoxOk 3
      ⟨4957, 4973, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_4 :
    pcp075_odBoxOk 3
      ⟨4973, 5005, 1024, 44, 18, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_5 :
    pcp075_odBoxOk 3
      ⟨5005, 5037, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_6 :
    pcp075_odBoxOk 3
      ⟨5037, 5069, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_7 :
    pcp075_odBoxOk 3
      ⟨5069, 5101, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_8 :
    pcp075_odBoxOk 3
      ⟨5101, 5133, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_9 :
    pcp075_odBoxOk 3
      ⟨5133, 5197, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_10 :
    pcp075_odBoxOk 3
      ⟨5197, 5261, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_11 :
    pcp075_odBoxOk 3
      ⟨5261, 5325, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_12 :
    pcp075_odBoxOk 3
      ⟨5325, 5389, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_13 :
    pcp075_odBoxOk 3
      ⟨5389, 5453, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_14 :
    pcp075_odBoxOk 3
      ⟨5453, 5517, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_15 :
    pcp075_odBoxOk 3
      ⟨5517, 5581, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_16 :
    pcp075_odBoxOk 3
      ⟨5581, 5645, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_17 :
    pcp075_odBoxOk 3
      ⟨5645, 5709, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_18 :
    pcp075_odBoxOk 3
      ⟨5709, 5837, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_19 :
    pcp075_odBoxOk 3
      ⟨5837, 5965, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_20 :
    pcp075_odBoxOk 3
      ⟨5965, 6093, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_21 :
    pcp075_odBoxOk 3
      ⟨6093, 6221, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_22 :
    pcp075_odBoxOk 3
      ⟨6221, 6349, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_23 :
    pcp075_odBoxOk 3
      ⟨6349, 6477, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_24 :
    pcp075_odBoxOk 3
      ⟨6477, 6605, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_25 :
    pcp075_odBoxOk 3
      ⟨6605, 6733, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_26 :
    pcp075_odBoxOk 3
      ⟨6733, 6861, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_27 :
    pcp075_odBoxOk 3
      ⟨6861, 6989, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_28 :
    pcp075_odBoxOk 3
      ⟨6989, 7117, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_29 :
    pcp075_odBoxOk 3
      ⟨7117, 7245, 1024, 42, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_30 :
    pcp075_odBoxOk 3
      ⟨7245, 7501, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_31 :
    pcp075_odBoxOk 3
      ⟨7501, 7757, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_32 :
    pcp075_odBoxOk 3
      ⟨7757, 8013, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_33 :
    pcp075_odBoxOk 3
      ⟨8013, 8269, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_34 :
    pcp075_odBoxOk 3
      ⟨8269, 8525, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_35 :
    pcp075_odBoxOk 3
      ⟨8525, 8781, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_36 :
    pcp075_odBoxOk 3
      ⟨8781, 9037, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_37 :
    pcp075_odBoxOk 3
      ⟨9037, 9293, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_38 :
    pcp075_odBoxOk 3
      ⟨9293, 9549, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_39 :
    pcp075_odBoxOk 3
      ⟨9549, 9805, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_40 :
    pcp075_odBoxOk 3
      ⟨9805, 10061, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_41 :
    pcp075_odBoxOk 3
      ⟨10061, 10317, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_42 :
    pcp075_odBoxOk 3
      ⟨10317, 10829, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_43 :
    pcp075_odBoxOk 3
      ⟨10829, 11341, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_44 :
    pcp075_odBoxOk 3
      ⟨11341, 11853, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_45 :
    pcp075_odBoxOk 3
      ⟨11853, 12365, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_46 :
    pcp075_odBoxOk 3
      ⟨12365, 12877, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_47 :
    pcp075_odBoxOk 3
      ⟨12877, 13389, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_48 :
    pcp075_odBoxOk 3
      ⟨13389, 13901, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_49 :
    pcp075_odBoxOk 3
      ⟨13901, 14413, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_50 :
    pcp075_odBoxOk 3
      ⟨14413, 14925, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_51 :
    pcp075_odBoxOk 3
      ⟨14925, 15437, 1024, 34, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_52 :
    pcp075_odBoxOk 3
      ⟨15437, 15949, 1024, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_53 :
    pcp075_odBoxOk 3
      ⟨15949, 16461, 1024, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_54 :
    pcp075_odBoxOk 3
      ⟨16461, 17485, 1024, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_55 :
    pcp075_odBoxOk 3
      ⟨17485, 18509, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_56 :
    pcp075_odBoxOk 3
      ⟨18509, 19533, 1024, 30, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_57 :
    pcp075_odBoxOk 3
      ⟨19533, 20557, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_58 :
    pcp075_odBoxOk 3
      ⟨20557, 21581, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_59 :
    pcp075_odBoxOk 3
      ⟨21581, 22605, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_60 :
    pcp075_odBoxOk 3
      ⟨22605, 23629, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_61 :
    pcp075_odBoxOk 3
      ⟨23629, 24653, 1024, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_62 :
    pcp075_odBoxOk 3
      ⟨24653, 25677, 1024, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_63 :
    pcp075_odBoxOk 3
      ⟨25677, 26701, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_64 :
    pcp075_odBoxOk 3
      ⟨26701, 27725, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_65 :
    pcp075_odBoxOk 3
      ⟨27725, 28749, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_66 :
    pcp075_odBoxOk 3
      ⟨28749, 30797, 1024, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_67 :
    pcp075_odBoxOk 3
      ⟨30797, 32845, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_68 :
    pcp075_odBoxOk 3
      ⟨32845, 34893, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_69 :
    pcp075_odBoxOk 3
      ⟨34893, 36941, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_70 :
    pcp075_odBoxOk 3
      ⟨36941, 38989, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_71 :
    pcp075_odBoxOk 3
      ⟨38989, 41037, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_72 :
    pcp075_odBoxOk 3
      ⟨41037, 43085, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_73 :
    pcp075_odBoxOk 3
      ⟨43085, 45133, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_74 :
    pcp075_odBoxOk 3
      ⟨90266, 94285, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od3_s1_75 :
    pcp075_odBoxOk 3
      ⟨94285, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp075_od3_s1_boxes : List OddFastBox :=
  [⟨4943, 4945, 1024, 50, 14, 1, false⟩, ⟨4945, 4949, 1024, 50, 13, 1, false⟩,
   ⟨4949, 4957, 1024, 44, 13, 1, false⟩, ⟨4957, 4973, 1024, 44, 13, 1, false⟩,
   ⟨4973, 5005, 1024, 44, 18, 1, false⟩, ⟨5005, 5037, 1024, 44, 12, 1, false⟩,
   ⟨5037, 5069, 1024, 44, 11, 1, false⟩, ⟨5069, 5101, 1024, 44, 11, 1, false⟩,
   ⟨5101, 5133, 1024, 44, 10, 1, false⟩, ⟨5133, 5197, 1024, 43, 13, 1, false⟩,
   ⟨5197, 5261, 1024, 43, 11, 1, false⟩, ⟨5261, 5325, 1024, 43, 10, 1, false⟩,
   ⟨5325, 5389, 1024, 43, 10, 1, false⟩, ⟨5389, 5453, 1024, 43, 9, 1, false⟩,
   ⟨5453, 5517, 1024, 43, 9, 1, false⟩, ⟨5517, 5581, 1024, 43, 9, 1, false⟩,
   ⟨5581, 5645, 1024, 43, 9, 1, false⟩, ⟨5645, 5709, 1024, 43, 8, 1, false⟩,
   ⟨5709, 5837, 1024, 43, 11, 1, false⟩, ⟨5837, 5965, 1024, 43, 9, 1, false⟩,
   ⟨5965, 6093, 1024, 43, 9, 1, false⟩, ⟨6093, 6221, 1024, 43, 8, 1, false⟩,
   ⟨6221, 6349, 1024, 42, 8, 1, false⟩, ⟨6349, 6477, 1024, 42, 8, 1, false⟩,
   ⟨6477, 6605, 1024, 42, 7, 1, false⟩, ⟨6605, 6733, 1024, 42, 7, 1, false⟩,
   ⟨6733, 6861, 1024, 42, 7, 1, false⟩, ⟨6861, 6989, 1024, 42, 7, 1, false⟩,
   ⟨6989, 7117, 1024, 42, 7, 1, false⟩, ⟨7117, 7245, 1024, 42, 6, 1, false⟩,
   ⟨7245, 7501, 1024, 41, 9, 1, false⟩, ⟨7501, 7757, 1024, 41, 8, 1, false⟩,
   ⟨7757, 8013, 1024, 41, 7, 1, false⟩, ⟨8013, 8269, 1024, 41, 7, 1, false⟩,
   ⟨8269, 8525, 1024, 40, 6, 1, false⟩, ⟨8525, 8781, 1024, 40, 6, 1, false⟩,
   ⟨8781, 9037, 1024, 40, 6, 1, false⟩, ⟨9037, 9293, 1024, 40, 6, 1, false⟩,
   ⟨9293, 9549, 1024, 39, 5, 1, false⟩, ⟨9549, 9805, 1024, 39, 5, 1, false⟩,
   ⟨9805, 10061, 1024, 39, 5, 1, false⟩, ⟨10061, 10317, 1024, 39, 5, 1, false⟩,
   ⟨10317, 10829, 1024, 38, 8, 1, false⟩, ⟨10829, 11341, 1024, 38, 7, 1, false⟩,
   ⟨11341, 11853, 1024, 37, 6, 1, false⟩, ⟨11853, 12365, 1024, 37, 6, 1, false⟩,
   ⟨12365, 12877, 1024, 36, 5, 1, false⟩, ⟨12877, 13389, 1024, 36, 5, 1, false⟩,
   ⟨13389, 13901, 1024, 35, 5, 1, false⟩, ⟨13901, 14413, 1024, 35, 5, 1, false⟩,
   ⟨14413, 14925, 1024, 34, 5, 1, false⟩, ⟨14925, 15437, 1024, 34, 4, 1, false⟩,
   ⟨15437, 15949, 1024, 33, 6, 0, false⟩, ⟨15949, 16461, 1024, 33, 5, 0, false⟩,
   ⟨16461, 17485, 1024, 32, 7, 1, false⟩, ⟨17485, 18509, 1024, 31, 6, 1, false⟩,
   ⟨18509, 19533, 1024, 30, 8, 0, false⟩, ⟨19533, 20557, 1024, 29, 6, 0, false⟩,
   ⟨20557, 21581, 1024, 28, 5, 0, false⟩, ⟨21581, 22605, 1024, 27, 5, 0, false⟩,
   ⟨22605, 23629, 1024, 26, 5, 0, false⟩, ⟨23629, 24653, 1024, 25, 4, 0, false⟩,
   ⟨24653, 25677, 1024, 24, 4, 0, false⟩, ⟨25677, 26701, 1024, 23, 4, 0, false⟩,
   ⟨26701, 27725, 1024, 22, 4, 0, false⟩, ⟨27725, 28749, 1024, 21, 4, 0, false⟩,
   ⟨28749, 30797, 1024, 20, 7, 0, false⟩, ⟨30797, 32845, 1024, 18, 5, 0, false⟩,
   ⟨32845, 34893, 1024, 16, 5, 0, false⟩, ⟨34893, 36941, 1024, 14, 5, 0, false⟩,
   ⟨36941, 38989, 1024, 12, 5, 0, false⟩, ⟨38989, 41037, 1024, 10, 4, 0, false⟩,
   ⟨41037, 43085, 1024, 8, 4, 0, false⟩, ⟨43085, 45133, 1024, 6, 4, 0, false⟩,
   ⟨90266, 94285, 2048, 4, 3, 0, false⟩, ⟨94285, 98304, 2048, 2, 2, 0, false⟩]
theorem pcp075_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp075_pPos pcp075_pNeg pcp075_pPosCol pcp075_pNegCol
      1018 1021 2545 2565 2000 3 48 1 98304 2048 4943 1024 pcp075_od3_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od3_s1_75 <|
  checkOddSegFast_nil (by decide)

theorem pcp075_od3_s1 :
    OnRect 1018 1021 2545 2565 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp075_alpha 48 1 3
        4943 1024 98304 2048) :=
  pcp075_oddSeg 3 4943 1024 (by decide) 98304 2048 (by decide)
    pcp075_od3_s1_boxes rfl pcp075_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
