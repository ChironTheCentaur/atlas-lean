/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP096Core

/-!
# Parent Odd Continuum Chunk 4 for `[509/1000,1021/2000]x[523/400,527/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp096_od4_s0_0 :
    pcp096_odBoxOk 4
      ⟨40, 41, 8, 43, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp096_od4_s0_1 :
    pcp096_odBoxOk 4
      ⟨41, 42, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp096_od4_s0_2 :
    pcp096_odBoxOk 4
      ⟨42, 43, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp096_od4_s0_3 :
    pcp096_odBoxOk 4
      ⟨43, 44, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp096_od4_s0_4 :
    pcp096_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s0_5 :
    pcp096_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s0_6 :
    pcp096_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s0_7 :
    pcp096_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s0_8 :
    pcp096_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s0_9 :
    pcp096_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s0_10 :
    pcp096_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s0_11 :
    pcp096_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s0_12 :
    pcp096_odBoxOk 4
      ⟨378, 379, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s0_13 :
    pcp096_odBoxOk 4
      ⟨379, 380, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s0_14 :
    pcp096_odBoxOk 4
      ⟨760, 761, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s0_15 :
    pcp096_odBoxOk 4
      ⟨761, 762, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s0_16 :
    pcp096_odBoxOk 4
      ⟨6096, 6097, 1024, 49, 15, 1, false⟩ = true := by
  decide +kernel
def pcp096_od4_s0_boxes : List OddFastBox :=
  [⟨40, 41, 8, 43, 12, 1, true⟩, ⟨41, 42, 8, 43, 10, 1, true⟩, ⟨42, 43, 8, 43, 10, 1, true⟩,
   ⟨43, 44, 8, 43, 10, 1, true⟩, ⟨88, 89, 16, 43, 9, 1, false⟩, ⟨89, 90, 16, 43, 9, 1, false⟩,
   ⟨90, 91, 16, 43, 10, 1, false⟩, ⟨91, 92, 16, 43, 10, 1, false⟩, ⟨92, 93, 16, 43, 11, 1, false⟩,
   ⟨186, 187, 32, 43, 10, 1, false⟩, ⟨187, 188, 32, 43, 10, 1, false⟩,
   ⟨188, 189, 32, 43, 11, 1, false⟩, ⟨378, 379, 64, 43, 11, 1, false⟩,
   ⟨379, 380, 64, 43, 12, 1, false⟩, ⟨760, 761, 128, 43, 12, 1, false⟩,
   ⟨761, 762, 128, 43, 14, 1, false⟩, ⟨6096, 6097, 1024, 49, 15, 1, false⟩]
theorem pcp096_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp096_pPos pcp096_pNeg pcp096_pPosCol pcp096_pNegCol
      1018 1021 2615 2635 2000 4 48 1 6097 1024 40 8 pcp096_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp096_od4_s0 :
    OnRect 1018 1021 2615 2635 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp096_alpha 48 1 4
        40 8 6097 1024) :=
  pcp096_oddSeg 4 40 8 (by decide) 6097 1024 (by decide)
    pcp096_od4_s0_boxes rfl pcp096_od4_s0_ok

theorem pcp096_od4_s1_0 :
    pcp096_odBoxOk 4
      ⟨6321, 6323, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_1 :
    pcp096_odBoxOk 4
      ⟨6323, 6327, 1024, 48, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_2 :
    pcp096_odBoxOk 4
      ⟨6327, 6335, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_3 :
    pcp096_odBoxOk 4
      ⟨6335, 6351, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_4 :
    pcp096_odBoxOk 4
      ⟨6351, 6383, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_5 :
    pcp096_odBoxOk 4
      ⟨6383, 6415, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_6 :
    pcp096_odBoxOk 4
      ⟨6415, 6447, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_7 :
    pcp096_odBoxOk 4
      ⟨6447, 6511, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_8 :
    pcp096_odBoxOk 4
      ⟨6511, 6575, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_9 :
    pcp096_odBoxOk 4
      ⟨6575, 6639, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_10 :
    pcp096_odBoxOk 4
      ⟨6639, 6703, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_11 :
    pcp096_odBoxOk 4
      ⟨6703, 6767, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_12 :
    pcp096_odBoxOk 4
      ⟨6767, 6895, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_13 :
    pcp096_odBoxOk 4
      ⟨6895, 7023, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_14 :
    pcp096_odBoxOk 4
      ⟨7023, 7151, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_15 :
    pcp096_odBoxOk 4
      ⟨7151, 7279, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_16 :
    pcp096_odBoxOk 4
      ⟨7279, 7407, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_17 :
    pcp096_odBoxOk 4
      ⟨7407, 7535, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_18 :
    pcp096_odBoxOk 4
      ⟨7535, 7663, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_19 :
    pcp096_odBoxOk 4
      ⟨7663, 7791, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_20 :
    pcp096_odBoxOk 4
      ⟨7791, 7919, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_21 :
    pcp096_odBoxOk 4
      ⟨7919, 8047, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_22 :
    pcp096_odBoxOk 4
      ⟨8047, 8175, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_23 :
    pcp096_odBoxOk 4
      ⟨8175, 8303, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_24 :
    pcp096_odBoxOk 4
      ⟨8303, 8559, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_25 :
    pcp096_odBoxOk 4
      ⟨8559, 8815, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_26 :
    pcp096_odBoxOk 4
      ⟨8815, 9071, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_27 :
    pcp096_odBoxOk 4
      ⟨9071, 9327, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_28 :
    pcp096_odBoxOk 4
      ⟨9327, 9583, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_29 :
    pcp096_odBoxOk 4
      ⟨9583, 9839, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_30 :
    pcp096_odBoxOk 4
      ⟨9839, 10095, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_31 :
    pcp096_odBoxOk 4
      ⟨10095, 10351, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_32 :
    pcp096_odBoxOk 4
      ⟨10351, 10607, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_33 :
    pcp096_odBoxOk 4
      ⟨10607, 10863, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_34 :
    pcp096_odBoxOk 4
      ⟨10863, 11119, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_35 :
    pcp096_odBoxOk 4
      ⟨11119, 11375, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_36 :
    pcp096_odBoxOk 4
      ⟨11375, 11631, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_37 :
    pcp096_odBoxOk 4
      ⟨11631, 11887, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_38 :
    pcp096_odBoxOk 4
      ⟨11887, 12143, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_39 :
    pcp096_odBoxOk 4
      ⟨12143, 12399, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_40 :
    pcp096_odBoxOk 4
      ⟨12399, 12655, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_41 :
    pcp096_odBoxOk 4
      ⟨12655, 12911, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_42 :
    pcp096_odBoxOk 4
      ⟨12911, 13167, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_43 :
    pcp096_odBoxOk 4
      ⟨13167, 13423, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_44 :
    pcp096_odBoxOk 4
      ⟨13423, 13679, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_45 :
    pcp096_odBoxOk 4
      ⟨13679, 14191, 1024, 35, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_46 :
    pcp096_odBoxOk 4
      ⟨14191, 14703, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_47 :
    pcp096_odBoxOk 4
      ⟨14703, 15215, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_48 :
    pcp096_odBoxOk 4
      ⟨15215, 15727, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_49 :
    pcp096_odBoxOk 4
      ⟨15727, 16239, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_50 :
    pcp096_odBoxOk 4
      ⟨16239, 16751, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_51 :
    pcp096_odBoxOk 4
      ⟨16751, 17263, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_52 :
    pcp096_odBoxOk 4
      ⟨17263, 17775, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_53 :
    pcp096_odBoxOk 4
      ⟨17775, 18287, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_54 :
    pcp096_odBoxOk 4
      ⟨18287, 18799, 1024, 31, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_55 :
    pcp096_odBoxOk 4
      ⟨18799, 19823, 1024, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_56 :
    pcp096_odBoxOk 4
      ⟨19823, 20847, 1024, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_57 :
    pcp096_odBoxOk 4
      ⟨20847, 21871, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_58 :
    pcp096_odBoxOk 4
      ⟨21871, 22895, 1024, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_59 :
    pcp096_odBoxOk 4
      ⟨22895, 23919, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_60 :
    pcp096_odBoxOk 4
      ⟨23919, 24943, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_61 :
    pcp096_odBoxOk 4
      ⟨24943, 25967, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_62 :
    pcp096_odBoxOk 4
      ⟨25967, 26991, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_63 :
    pcp096_odBoxOk 4
      ⟨26991, 28015, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_64 :
    pcp096_odBoxOk 4
      ⟨28015, 30063, 1024, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_65 :
    pcp096_odBoxOk 4
      ⟨30063, 32111, 1024, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_66 :
    pcp096_odBoxOk 4
      ⟨32111, 34159, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_67 :
    pcp096_odBoxOk 4
      ⟨34159, 36207, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_68 :
    pcp096_odBoxOk 4
      ⟨36207, 38255, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_69 :
    pcp096_odBoxOk 4
      ⟨38255, 40303, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_70 :
    pcp096_odBoxOk 4
      ⟨40303, 42351, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_71 :
    pcp096_odBoxOk 4
      ⟨42351, 44399, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_72 :
    pcp096_odBoxOk 4
      ⟨44399, 46447, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od4_s1_73 :
    pcp096_odBoxOk 4
      ⟨46447, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp096_od4_s1_boxes : List OddFastBox :=
  [⟨6321, 6323, 1024, 48, 13, 1, false⟩, ⟨6323, 6327, 1024, 48, 12, 1, false⟩,
   ⟨6327, 6335, 1024, 42, 12, 1, false⟩, ⟨6335, 6351, 1024, 42, 12, 1, false⟩,
   ⟨6351, 6383, 1024, 42, 12, 1, false⟩, ⟨6383, 6415, 1024, 42, 11, 1, false⟩,
   ⟨6415, 6447, 1024, 42, 10, 1, false⟩, ⟨6447, 6511, 1024, 42, 11, 1, false⟩,
   ⟨6511, 6575, 1024, 42, 10, 1, false⟩, ⟨6575, 6639, 1024, 42, 9, 1, false⟩,
   ⟨6639, 6703, 1024, 42, 9, 1, false⟩, ⟨6703, 6767, 1024, 42, 8, 1, false⟩,
   ⟨6767, 6895, 1024, 42, 11, 1, false⟩, ⟨6895, 7023, 1024, 42, 9, 1, false⟩,
   ⟨7023, 7151, 1024, 42, 8, 1, false⟩, ⟨7151, 7279, 1024, 42, 8, 1, false⟩,
   ⟨7279, 7407, 1024, 41, 8, 1, false⟩, ⟨7407, 7535, 1024, 41, 7, 1, false⟩,
   ⟨7535, 7663, 1024, 41, 7, 1, false⟩, ⟨7663, 7791, 1024, 41, 7, 1, false⟩,
   ⟨7791, 7919, 1024, 41, 7, 1, false⟩, ⟨7919, 8047, 1024, 41, 7, 1, false⟩,
   ⟨8047, 8175, 1024, 41, 7, 1, false⟩, ⟨8175, 8303, 1024, 41, 7, 1, false⟩,
   ⟨8303, 8559, 1024, 40, 9, 1, false⟩, ⟨8559, 8815, 1024, 40, 8, 1, false⟩,
   ⟨8815, 9071, 1024, 40, 8, 1, false⟩, ⟨9071, 9327, 1024, 40, 7, 1, false⟩,
   ⟨9327, 9583, 1024, 39, 7, 1, false⟩, ⟨9583, 9839, 1024, 39, 7, 1, false⟩,
   ⟨9839, 10095, 1024, 39, 7, 1, false⟩, ⟨10095, 10351, 1024, 39, 7, 1, false⟩,
   ⟨10351, 10607, 1024, 38, 7, 1, false⟩, ⟨10607, 10863, 1024, 38, 7, 1, false⟩,
   ⟨10863, 11119, 1024, 38, 7, 1, false⟩, ⟨11119, 11375, 1024, 38, 7, 1, false⟩,
   ⟨11375, 11631, 1024, 37, 6, 1, false⟩, ⟨11631, 11887, 1024, 37, 6, 1, false⟩,
   ⟨11887, 12143, 1024, 37, 6, 1, false⟩, ⟨12143, 12399, 1024, 37, 6, 1, false⟩,
   ⟨12399, 12655, 1024, 36, 6, 1, false⟩, ⟨12655, 12911, 1024, 36, 5, 1, false⟩,
   ⟨12911, 13167, 1024, 36, 5, 1, false⟩, ⟨13167, 13423, 1024, 36, 5, 1, false⟩,
   ⟨13423, 13679, 1024, 35, 5, 1, false⟩, ⟨13679, 14191, 1024, 35, 9, 1, false⟩,
   ⟨14191, 14703, 1024, 35, 7, 1, false⟩, ⟨14703, 15215, 1024, 34, 6, 1, false⟩,
   ⟨15215, 15727, 1024, 34, 6, 1, false⟩, ⟨15727, 16239, 1024, 33, 5, 1, false⟩,
   ⟨16239, 16751, 1024, 33, 5, 1, false⟩, ⟨16751, 17263, 1024, 32, 5, 1, false⟩,
   ⟨17263, 17775, 1024, 32, 5, 1, false⟩, ⟨17775, 18287, 1024, 31, 5, 1, false⟩,
   ⟨18287, 18799, 1024, 31, 4, 1, false⟩, ⟨18799, 19823, 1024, 30, 7, 1, false⟩,
   ⟨19823, 20847, 1024, 29, 6, 1, false⟩, ⟨20847, 21871, 1024, 28, 5, 1, false⟩,
   ⟨21871, 22895, 1024, 27, 6, 0, false⟩, ⟨22895, 23919, 1024, 26, 5, 0, false⟩,
   ⟨23919, 24943, 1024, 25, 5, 0, false⟩, ⟨24943, 25967, 1024, 24, 5, 0, false⟩,
   ⟨25967, 26991, 1024, 23, 4, 0, false⟩, ⟨26991, 28015, 1024, 22, 4, 0, false⟩,
   ⟨28015, 30063, 1024, 21, 6, 1, false⟩, ⟨30063, 32111, 1024, 19, 6, 0, false⟩,
   ⟨32111, 34159, 1024, 17, 5, 0, false⟩, ⟨34159, 36207, 1024, 15, 5, 0, false⟩,
   ⟨36207, 38255, 1024, 13, 5, 0, false⟩, ⟨38255, 40303, 1024, 11, 4, 0, false⟩,
   ⟨40303, 42351, 1024, 9, 4, 0, false⟩, ⟨42351, 44399, 1024, 7, 4, 0, false⟩,
   ⟨44399, 46447, 1024, 5, 4, 0, false⟩, ⟨46447, 49152, 1024, 3, 3, 0, false⟩]
theorem pcp096_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp096_pPos pcp096_pNeg pcp096_pPosCol pcp096_pNegCol
      1018 1021 2615 2635 2000 4 48 1 49152 1024 6321 1024 pcp096_od4_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od4_s1_73 <|
  checkOddSegFast_nil (by decide)

theorem pcp096_od4_s1 :
    OnRect 1018 1021 2615 2635 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp096_alpha 48 1 4
        6321 1024 49152 1024) :=
  pcp096_oddSeg 4 6321 1024 (by decide) 49152 1024 (by decide)
    pcp096_od4_s1_boxes rfl pcp096_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
