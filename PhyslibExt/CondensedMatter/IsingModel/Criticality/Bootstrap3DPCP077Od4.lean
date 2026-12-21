/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP077Core

/-!
# Parent Odd Continuum Chunk 4 for `[509/1000,1021/2000]x[513/400,517/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp077_od4_s0_0 :
    pcp077_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp077_od4_s0_1 :
    pcp077_odBoxOk 4
      ⟨41, 42, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp077_od4_s0_2 :
    pcp077_odBoxOk 4
      ⟨42, 43, 8, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp077_od4_s0_3 :
    pcp077_odBoxOk 4
      ⟨43, 44, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp077_od4_s0_4 :
    pcp077_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s0_5 :
    pcp077_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s0_6 :
    pcp077_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s0_7 :
    pcp077_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s0_8 :
    pcp077_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s0_9 :
    pcp077_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s0_10 :
    pcp077_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s0_11 :
    pcp077_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s0_12 :
    pcp077_odBoxOk 4
      ⟨378, 379, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s0_13 :
    pcp077_odBoxOk 4
      ⟨379, 380, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s0_14 :
    pcp077_odBoxOk 4
      ⟨760, 761, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s0_15 :
    pcp077_odBoxOk 4
      ⟨1522, 1523, 256, 49, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s0_16 :
    pcp077_odBoxOk 4
      ⟨3046, 3047, 512, 49, 15, 1, false⟩ = true := by
  decide +kernel
def pcp077_od4_s0_boxes : List OddFastBox :=
  [⟨40, 41, 8, 43, 11, 1, true⟩, ⟨41, 42, 8, 43, 10, 1, true⟩, ⟨42, 43, 8, 43, 9, 1, true⟩,
   ⟨43, 44, 8, 43, 10, 1, true⟩, ⟨88, 89, 16, 43, 9, 1, false⟩, ⟨89, 90, 16, 43, 9, 1, false⟩,
   ⟨90, 91, 16, 43, 10, 1, false⟩, ⟨91, 92, 16, 43, 10, 1, false⟩, ⟨92, 93, 16, 43, 11, 1, false⟩,
   ⟨186, 187, 32, 43, 10, 1, false⟩, ⟨187, 188, 32, 43, 10, 1, false⟩,
   ⟨188, 189, 32, 43, 11, 1, false⟩, ⟨378, 379, 64, 43, 11, 1, false⟩,
   ⟨379, 380, 64, 43, 12, 1, false⟩, ⟨760, 761, 128, 43, 13, 1, false⟩,
   ⟨1522, 1523, 256, 49, 14, 1, false⟩, ⟨3046, 3047, 512, 49, 15, 1, false⟩]
theorem pcp077_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp077_pPos pcp077_pNeg pcp077_pPosCol pcp077_pNegCol
      1018 1021 2565 2585 2000 4 48 1 3047 512 40 8 pcp077_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp077_od4_s0 :
    OnRect 1018 1021 2565 2585 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp077_alpha 48 1 4
        40 8 3047 512) :=
  pcp077_oddSeg 4 40 8 (by decide) 3047 512 (by decide)
    pcp077_od4_s0_boxes rfl pcp077_od4_s0_ok

theorem pcp077_od4_s1_0 :
    pcp077_odBoxOk 4
      ⟨3151, 3153, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_1 :
    pcp077_odBoxOk 4
      ⟨3153, 3157, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_2 :
    pcp077_odBoxOk 4
      ⟨3157, 3165, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_3 :
    pcp077_odBoxOk 4
      ⟨3165, 3181, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_4 :
    pcp077_odBoxOk 4
      ⟨3181, 3197, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_5 :
    pcp077_odBoxOk 4
      ⟨3197, 3213, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_6 :
    pcp077_odBoxOk 4
      ⟨3213, 3245, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_7 :
    pcp077_odBoxOk 4
      ⟨3245, 3277, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_8 :
    pcp077_odBoxOk 4
      ⟨3277, 3309, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_9 :
    pcp077_odBoxOk 4
      ⟨3309, 3341, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_10 :
    pcp077_odBoxOk 4
      ⟨3341, 3373, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_11 :
    pcp077_odBoxOk 4
      ⟨3373, 3437, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_12 :
    pcp077_odBoxOk 4
      ⟨3437, 3501, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_13 :
    pcp077_odBoxOk 4
      ⟨3501, 3565, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_14 :
    pcp077_odBoxOk 4
      ⟨3565, 3629, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_15 :
    pcp077_odBoxOk 4
      ⟨3629, 3693, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_16 :
    pcp077_odBoxOk 4
      ⟨3693, 3757, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_17 :
    pcp077_odBoxOk 4
      ⟨3757, 3821, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_18 :
    pcp077_odBoxOk 4
      ⟨3821, 3885, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_19 :
    pcp077_odBoxOk 4
      ⟨3885, 3949, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_20 :
    pcp077_odBoxOk 4
      ⟨3949, 4013, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_21 :
    pcp077_odBoxOk 4
      ⟨4013, 4077, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_22 :
    pcp077_odBoxOk 4
      ⟨4077, 4141, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_23 :
    pcp077_odBoxOk 4
      ⟨4141, 4269, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_24 :
    pcp077_odBoxOk 4
      ⟨4269, 4397, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_25 :
    pcp077_odBoxOk 4
      ⟨4397, 4525, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_26 :
    pcp077_odBoxOk 4
      ⟨4525, 4653, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_27 :
    pcp077_odBoxOk 4
      ⟨4653, 4781, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_28 :
    pcp077_odBoxOk 4
      ⟨4781, 4909, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_29 :
    pcp077_odBoxOk 4
      ⟨4909, 5037, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_30 :
    pcp077_odBoxOk 4
      ⟨5037, 5165, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_31 :
    pcp077_odBoxOk 4
      ⟨5165, 5293, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_32 :
    pcp077_odBoxOk 4
      ⟨5293, 5421, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_33 :
    pcp077_odBoxOk 4
      ⟨5421, 5549, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_34 :
    pcp077_odBoxOk 4
      ⟨5549, 5677, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_35 :
    pcp077_odBoxOk 4
      ⟨5677, 5805, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_36 :
    pcp077_odBoxOk 4
      ⟨5805, 5933, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_37 :
    pcp077_odBoxOk 4
      ⟨5933, 6061, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_38 :
    pcp077_odBoxOk 4
      ⟨6061, 6189, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_39 :
    pcp077_odBoxOk 4
      ⟨6189, 6317, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_40 :
    pcp077_odBoxOk 4
      ⟨6317, 6445, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_41 :
    pcp077_odBoxOk 4
      ⟨6445, 6573, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_42 :
    pcp077_odBoxOk 4
      ⟨6573, 6701, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_43 :
    pcp077_odBoxOk 4
      ⟨6701, 6829, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_44 :
    pcp077_odBoxOk 4
      ⟨6829, 7085, 512, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_45 :
    pcp077_odBoxOk 4
      ⟨7085, 7341, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_46 :
    pcp077_odBoxOk 4
      ⟨7341, 7597, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_47 :
    pcp077_odBoxOk 4
      ⟨7597, 7853, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_48 :
    pcp077_odBoxOk 4
      ⟨7853, 8109, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_49 :
    pcp077_odBoxOk 4
      ⟨8109, 8365, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_50 :
    pcp077_odBoxOk 4
      ⟨8365, 8621, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_51 :
    pcp077_odBoxOk 4
      ⟨8621, 8877, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_52 :
    pcp077_odBoxOk 4
      ⟨8877, 9133, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_53 :
    pcp077_odBoxOk 4
      ⟨9133, 9389, 512, 31, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_54 :
    pcp077_odBoxOk 4
      ⟨9389, 9901, 512, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_55 :
    pcp077_odBoxOk 4
      ⟨9901, 10413, 512, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_56 :
    pcp077_odBoxOk 4
      ⟨10413, 10925, 512, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_57 :
    pcp077_odBoxOk 4
      ⟨10925, 11437, 512, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_58 :
    pcp077_odBoxOk 4
      ⟨11437, 11949, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_59 :
    pcp077_odBoxOk 4
      ⟨11949, 12461, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_60 :
    pcp077_odBoxOk 4
      ⟨12461, 12973, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_61 :
    pcp077_odBoxOk 4
      ⟨12973, 13485, 512, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_62 :
    pcp077_odBoxOk 4
      ⟨13485, 13997, 512, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_63 :
    pcp077_odBoxOk 4
      ⟨13997, 15021, 512, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_64 :
    pcp077_odBoxOk 4
      ⟨15021, 16045, 512, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_65 :
    pcp077_odBoxOk 4
      ⟨16045, 17069, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_66 :
    pcp077_odBoxOk 4
      ⟨17069, 18093, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_67 :
    pcp077_odBoxOk 4
      ⟨18093, 19117, 512, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_68 :
    pcp077_odBoxOk 4
      ⟨19117, 20141, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_69 :
    pcp077_odBoxOk 4
      ⟨20141, 21165, 512, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_70 :
    pcp077_odBoxOk 4
      ⟨21165, 22189, 512, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_71 :
    pcp077_odBoxOk 4
      ⟨22189, 23213, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od4_s1_72 :
    pcp077_odBoxOk 4
      ⟨23213, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp077_od4_s1_boxes : List OddFastBox :=
  [⟨3151, 3153, 512, 48, 14, 1, false⟩, ⟨3153, 3157, 512, 42, 13, 1, false⟩,
   ⟨3157, 3165, 512, 42, 12, 1, false⟩, ⟨3165, 3181, 512, 42, 12, 1, false⟩,
   ⟨3181, 3197, 512, 42, 11, 1, false⟩, ⟨3197, 3213, 512, 42, 10, 1, false⟩,
   ⟨3213, 3245, 512, 42, 11, 1, false⟩, ⟨3245, 3277, 512, 42, 10, 1, false⟩,
   ⟨3277, 3309, 512, 42, 9, 1, false⟩, ⟨3309, 3341, 512, 42, 9, 1, false⟩,
   ⟨3341, 3373, 512, 42, 8, 1, false⟩, ⟨3373, 3437, 512, 42, 11, 1, false⟩,
   ⟨3437, 3501, 512, 42, 9, 1, false⟩, ⟨3501, 3565, 512, 42, 8, 1, false⟩,
   ⟨3565, 3629, 512, 42, 8, 1, false⟩, ⟨3629, 3693, 512, 41, 8, 1, false⟩,
   ⟨3693, 3757, 512, 41, 7, 1, false⟩, ⟨3757, 3821, 512, 41, 7, 1, false⟩,
   ⟨3821, 3885, 512, 41, 7, 1, false⟩, ⟨3885, 3949, 512, 41, 7, 1, false⟩,
   ⟨3949, 4013, 512, 41, 7, 1, false⟩, ⟨4013, 4077, 512, 41, 7, 1, false⟩,
   ⟨4077, 4141, 512, 41, 7, 1, false⟩, ⟨4141, 4269, 512, 40, 9, 1, false⟩,
   ⟨4269, 4397, 512, 40, 8, 1, false⟩, ⟨4397, 4525, 512, 40, 8, 1, false⟩,
   ⟨4525, 4653, 512, 40, 7, 1, false⟩, ⟨4653, 4781, 512, 39, 7, 1, false⟩,
   ⟨4781, 4909, 512, 39, 7, 1, false⟩, ⟨4909, 5037, 512, 39, 7, 1, false⟩,
   ⟨5037, 5165, 512, 39, 7, 1, false⟩, ⟨5165, 5293, 512, 38, 7, 1, false⟩,
   ⟨5293, 5421, 512, 38, 7, 1, false⟩, ⟨5421, 5549, 512, 38, 7, 1, false⟩,
   ⟨5549, 5677, 512, 38, 7, 1, false⟩, ⟨5677, 5805, 512, 37, 6, 1, false⟩,
   ⟨5805, 5933, 512, 37, 6, 1, false⟩, ⟨5933, 6061, 512, 37, 6, 1, false⟩,
   ⟨6061, 6189, 512, 37, 6, 1, false⟩, ⟨6189, 6317, 512, 36, 6, 1, false⟩,
   ⟨6317, 6445, 512, 36, 5, 1, false⟩, ⟨6445, 6573, 512, 36, 5, 1, false⟩,
   ⟨6573, 6701, 512, 36, 5, 1, false⟩, ⟨6701, 6829, 512, 35, 5, 1, false⟩,
   ⟨6829, 7085, 512, 35, 8, 1, false⟩, ⟨7085, 7341, 512, 35, 7, 1, false⟩,
   ⟨7341, 7597, 512, 34, 6, 1, false⟩, ⟨7597, 7853, 512, 34, 6, 1, false⟩,
   ⟨7853, 8109, 512, 33, 5, 1, false⟩, ⟨8109, 8365, 512, 33, 5, 1, false⟩,
   ⟨8365, 8621, 512, 32, 5, 1, false⟩, ⟨8621, 8877, 512, 32, 5, 1, false⟩,
   ⟨8877, 9133, 512, 31, 5, 1, false⟩, ⟨9133, 9389, 512, 31, 4, 1, false⟩,
   ⟨9389, 9901, 512, 30, 7, 1, false⟩, ⟨9901, 10413, 512, 29, 6, 1, false⟩,
   ⟨10413, 10925, 512, 28, 5, 1, false⟩, ⟨10925, 11437, 512, 27, 6, 0, false⟩,
   ⟨11437, 11949, 512, 26, 5, 0, false⟩, ⟨11949, 12461, 512, 25, 5, 0, false⟩,
   ⟨12461, 12973, 512, 24, 5, 0, false⟩, ⟨12973, 13485, 512, 23, 4, 0, false⟩,
   ⟨13485, 13997, 512, 22, 4, 0, false⟩, ⟨13997, 15021, 512, 21, 6, 1, false⟩,
   ⟨15021, 16045, 512, 19, 6, 0, false⟩, ⟨16045, 17069, 512, 17, 5, 0, false⟩,
   ⟨17069, 18093, 512, 15, 5, 0, false⟩, ⟨18093, 19117, 512, 13, 5, 0, false⟩,
   ⟨19117, 20141, 512, 11, 4, 0, false⟩, ⟨20141, 21165, 512, 9, 4, 0, false⟩,
   ⟨21165, 22189, 512, 7, 4, 0, false⟩, ⟨22189, 23213, 512, 5, 4, 0, false⟩,
   ⟨23213, 24576, 512, 3, 3, 0, false⟩]
theorem pcp077_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp077_pPos pcp077_pNeg pcp077_pPosCol pcp077_pNegCol
      1018 1021 2565 2585 2000 4 48 1 24576 512 3151 512 pcp077_od4_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od4_s1_72 <|
  checkOddSegFast_nil (by decide)

theorem pcp077_od4_s1 :
    OnRect 1018 1021 2565 2585 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp077_alpha 48 1 4
        3151 512 24576 512) :=
  pcp077_oddSeg 4 3151 512 (by decide) 24576 512 (by decide)
    pcp077_od4_s1_boxes rfl pcp077_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
