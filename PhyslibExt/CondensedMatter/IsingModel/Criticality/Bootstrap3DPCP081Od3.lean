/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP081Core

/-!
# Parent Odd Continuum Chunk 3 for `[1021/2000,64/125]x[527/400,531/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp081_od3_s0_0 :
    pcp081_odBoxOk 3
      ⟨128, 129, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp081_od3_s0_1 :
    pcp081_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp081_od3_s0_2 :
    pcp081_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp081_od3_s0_3 :
    pcp081_odBoxOk 3
      ⟨131, 132, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp081_od3_s0_4 :
    pcp081_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp081_od3_s0_5 :
    pcp081_odBoxOk 3
      ⟨266, 267, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp081_od3_s0_6 :
    pcp081_odBoxOk 3
      ⟨267, 268, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp081_od3_s0_7 :
    pcp081_odBoxOk 3
      ⟨268, 269, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp081_od3_s0_8 :
    pcp081_odBoxOk 3
      ⟨1076, 1077, 256, 50, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp081_od3_s0_9 :
    pcp081_odBoxOk 3
      ⟨2154, 2155, 512, 50, 16, 5, true⟩ = true := by
  decide +kernel
def pcp081_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 13, 1, true⟩, ⟨129, 130, 32, 44, 13, 1, true⟩,
   ⟨130, 131, 32, 44, 13, 1, true⟩, ⟨131, 132, 32, 44, 14, 1, true⟩,
   ⟨132, 133, 32, 44, 13, 4, true⟩, ⟨266, 267, 64, 44, 13, 1, true⟩,
   ⟨267, 268, 64, 44, 15, 1, true⟩, ⟨268, 269, 64, 44, 15, 4, true⟩,
   ⟨1076, 1077, 256, 50, 15, 4, true⟩, ⟨2154, 2155, 512, 50, 16, 5, true⟩]
theorem pcp081_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp081_pPos pcp081_pNeg pcp081_pPosCol pcp081_pNegCol
      1021 1024 2635 2655 2000 3 48 1 2155 512 128 32 pcp081_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp081_od3_s0 :
    OnRect 1021 1024 2635 2655 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp081_alpha 48 1 3
        128 32 2155 512) :=
  pcp081_oddSeg 3 128 32 (by decide) 2155 512 (by decide)
    pcp081_od3_s0_boxes rfl pcp081_od3_s0_ok

theorem pcp081_od3_s1_0 :
    pcp081_odBoxOk 3
      ⟨2555, 2557, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_1 :
    pcp081_odBoxOk 3
      ⟨2557, 2561, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_2 :
    pcp081_odBoxOk 3
      ⟨2561, 2569, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_3 :
    pcp081_odBoxOk 3
      ⟨2569, 2585, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_4 :
    pcp081_odBoxOk 3
      ⟨2585, 2601, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_5 :
    pcp081_odBoxOk 3
      ⟨2601, 2617, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_6 :
    pcp081_odBoxOk 3
      ⟨2617, 2633, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_7 :
    pcp081_odBoxOk 3
      ⟨2633, 2649, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_8 :
    pcp081_odBoxOk 3
      ⟨2649, 2681, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_9 :
    pcp081_odBoxOk 3
      ⟨2681, 2713, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_10 :
    pcp081_odBoxOk 3
      ⟨2713, 2745, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_11 :
    pcp081_odBoxOk 3
      ⟨2745, 2777, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_12 :
    pcp081_odBoxOk 3
      ⟨2777, 2809, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_13 :
    pcp081_odBoxOk 3
      ⟨2809, 2841, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_14 :
    pcp081_odBoxOk 3
      ⟨2841, 2873, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_15 :
    pcp081_odBoxOk 3
      ⟨2873, 2905, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_16 :
    pcp081_odBoxOk 3
      ⟨2905, 2937, 512, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_17 :
    pcp081_odBoxOk 3
      ⟨2937, 3001, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_18 :
    pcp081_odBoxOk 3
      ⟨3001, 3065, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_19 :
    pcp081_odBoxOk 3
      ⟨3065, 3129, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_20 :
    pcp081_odBoxOk 3
      ⟨3129, 3193, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_21 :
    pcp081_odBoxOk 3
      ⟨3193, 3257, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_22 :
    pcp081_odBoxOk 3
      ⟨3257, 3321, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_23 :
    pcp081_odBoxOk 3
      ⟨3321, 3385, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_24 :
    pcp081_odBoxOk 3
      ⟨3385, 3449, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_25 :
    pcp081_odBoxOk 3
      ⟨3449, 3513, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_26 :
    pcp081_odBoxOk 3
      ⟨3513, 3577, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_27 :
    pcp081_odBoxOk 3
      ⟨3577, 3641, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_28 :
    pcp081_odBoxOk 3
      ⟨3641, 3705, 512, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_29 :
    pcp081_odBoxOk 3
      ⟨3705, 3833, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_30 :
    pcp081_odBoxOk 3
      ⟨3833, 3961, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_31 :
    pcp081_odBoxOk 3
      ⟨3961, 4089, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_32 :
    pcp081_odBoxOk 3
      ⟨4089, 4217, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_33 :
    pcp081_odBoxOk 3
      ⟨4217, 4345, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_34 :
    pcp081_odBoxOk 3
      ⟨4345, 4473, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_35 :
    pcp081_odBoxOk 3
      ⟨4473, 4601, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_36 :
    pcp081_odBoxOk 3
      ⟨4601, 4729, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_37 :
    pcp081_odBoxOk 3
      ⟨4729, 4857, 512, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_38 :
    pcp081_odBoxOk 3
      ⟨4857, 4985, 512, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_39 :
    pcp081_odBoxOk 3
      ⟨4985, 5113, 512, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_40 :
    pcp081_odBoxOk 3
      ⟨5113, 5241, 512, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_41 :
    pcp081_odBoxOk 3
      ⟨5241, 5497, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_42 :
    pcp081_odBoxOk 3
      ⟨5497, 5753, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_43 :
    pcp081_odBoxOk 3
      ⟨5753, 6009, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_44 :
    pcp081_odBoxOk 3
      ⟨6009, 6265, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_45 :
    pcp081_odBoxOk 3
      ⟨6265, 6521, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_46 :
    pcp081_odBoxOk 3
      ⟨6521, 6777, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_47 :
    pcp081_odBoxOk 3
      ⟨6777, 7033, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_48 :
    pcp081_odBoxOk 3
      ⟨7033, 7289, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_49 :
    pcp081_odBoxOk 3
      ⟨7289, 7545, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_50 :
    pcp081_odBoxOk 3
      ⟨7545, 7801, 512, 34, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_51 :
    pcp081_odBoxOk 3
      ⟨7801, 8057, 512, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_52 :
    pcp081_odBoxOk 3
      ⟨8057, 8313, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_53 :
    pcp081_odBoxOk 3
      ⟨8313, 8825, 512, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_54 :
    pcp081_odBoxOk 3
      ⟨8825, 9337, 512, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_55 :
    pcp081_odBoxOk 3
      ⟨9337, 9849, 512, 30, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_56 :
    pcp081_odBoxOk 3
      ⟨9849, 10361, 512, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_57 :
    pcp081_odBoxOk 3
      ⟨10361, 10873, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_58 :
    pcp081_odBoxOk 3
      ⟨10873, 11385, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_59 :
    pcp081_odBoxOk 3
      ⟨11385, 11897, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_60 :
    pcp081_odBoxOk 3
      ⟨11897, 12409, 512, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_61 :
    pcp081_odBoxOk 3
      ⟨12409, 12921, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_62 :
    pcp081_odBoxOk 3
      ⟨12921, 13433, 512, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_63 :
    pcp081_odBoxOk 3
      ⟨13433, 13945, 512, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_64 :
    pcp081_odBoxOk 3
      ⟨13945, 14457, 512, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_65 :
    pcp081_odBoxOk 3
      ⟨14457, 15481, 512, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_66 :
    pcp081_odBoxOk 3
      ⟨15481, 16505, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_67 :
    pcp081_odBoxOk 3
      ⟨16505, 17529, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_68 :
    pcp081_odBoxOk 3
      ⟨17529, 18553, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_69 :
    pcp081_odBoxOk 3
      ⟨18553, 19577, 512, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_70 :
    pcp081_odBoxOk 3
      ⟨19577, 20601, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_71 :
    pcp081_odBoxOk 3
      ⟨20601, 21625, 512, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_72 :
    pcp081_odBoxOk 3
      ⟨21625, 22649, 512, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_73 :
    pcp081_odBoxOk 3
      ⟨45298, 47225, 1024, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od3_s1_74 :
    pcp081_odBoxOk 3
      ⟨47225, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp081_od3_s1_boxes : List OddFastBox :=
  [⟨2555, 2557, 512, 50, 14, 1, false⟩, ⟨2557, 2561, 512, 44, 13, 1, false⟩,
   ⟨2561, 2569, 512, 43, 13, 1, false⟩, ⟨2569, 2585, 512, 43, 14, 1, false⟩,
   ⟨2585, 2601, 512, 43, 12, 1, false⟩, ⟨2601, 2617, 512, 43, 11, 1, false⟩,
   ⟨2617, 2633, 512, 43, 11, 1, false⟩, ⟨2633, 2649, 512, 43, 10, 1, false⟩,
   ⟨2649, 2681, 512, 43, 12, 1, false⟩, ⟨2681, 2713, 512, 43, 11, 1, false⟩,
   ⟨2713, 2745, 512, 43, 10, 1, false⟩, ⟨2745, 2777, 512, 43, 10, 1, false⟩,
   ⟨2777, 2809, 512, 43, 9, 1, false⟩, ⟨2809, 2841, 512, 43, 9, 1, false⟩,
   ⟨2841, 2873, 512, 43, 9, 1, false⟩, ⟨2873, 2905, 512, 43, 9, 1, false⟩,
   ⟨2905, 2937, 512, 43, 8, 1, false⟩, ⟨2937, 3001, 512, 43, 11, 1, false⟩,
   ⟨3001, 3065, 512, 43, 9, 1, false⟩, ⟨3065, 3129, 512, 43, 9, 1, false⟩,
   ⟨3129, 3193, 512, 42, 8, 1, false⟩, ⟨3193, 3257, 512, 42, 8, 1, false⟩,
   ⟨3257, 3321, 512, 42, 8, 1, false⟩, ⟨3321, 3385, 512, 42, 7, 1, false⟩,
   ⟨3385, 3449, 512, 42, 7, 1, false⟩, ⟨3449, 3513, 512, 42, 7, 1, false⟩,
   ⟨3513, 3577, 512, 42, 7, 1, false⟩, ⟨3577, 3641, 512, 42, 7, 1, false⟩,
   ⟨3641, 3705, 512, 41, 6, 1, false⟩, ⟨3705, 3833, 512, 41, 9, 1, false⟩,
   ⟨3833, 3961, 512, 41, 8, 1, false⟩, ⟨3961, 4089, 512, 41, 7, 1, false⟩,
   ⟨4089, 4217, 512, 41, 7, 1, false⟩, ⟨4217, 4345, 512, 40, 6, 1, false⟩,
   ⟨4345, 4473, 512, 40, 6, 1, false⟩, ⟨4473, 4601, 512, 40, 6, 1, false⟩,
   ⟨4601, 4729, 512, 40, 6, 1, false⟩, ⟨4729, 4857, 512, 39, 5, 1, false⟩,
   ⟨4857, 4985, 512, 39, 5, 1, false⟩, ⟨4985, 5113, 512, 39, 5, 1, false⟩,
   ⟨5113, 5241, 512, 39, 5, 1, false⟩, ⟨5241, 5497, 512, 38, 8, 1, false⟩,
   ⟨5497, 5753, 512, 38, 7, 1, false⟩, ⟨5753, 6009, 512, 37, 6, 1, false⟩,
   ⟨6009, 6265, 512, 37, 6, 1, false⟩, ⟨6265, 6521, 512, 36, 5, 1, false⟩,
   ⟨6521, 6777, 512, 36, 5, 1, false⟩, ⟨6777, 7033, 512, 35, 5, 1, false⟩,
   ⟨7033, 7289, 512, 35, 5, 1, false⟩, ⟨7289, 7545, 512, 34, 5, 1, false⟩,
   ⟨7545, 7801, 512, 34, 4, 1, false⟩, ⟨7801, 8057, 512, 33, 6, 0, false⟩,
   ⟨8057, 8313, 512, 33, 5, 0, false⟩, ⟨8313, 8825, 512, 32, 7, 1, false⟩,
   ⟨8825, 9337, 512, 31, 6, 1, false⟩, ⟨9337, 9849, 512, 30, 8, 0, false⟩,
   ⟨9849, 10361, 512, 29, 6, 0, false⟩, ⟨10361, 10873, 512, 28, 5, 0, false⟩,
   ⟨10873, 11385, 512, 27, 5, 0, false⟩, ⟨11385, 11897, 512, 26, 5, 0, false⟩,
   ⟨11897, 12409, 512, 25, 4, 0, false⟩, ⟨12409, 12921, 512, 24, 4, 0, false⟩,
   ⟨12921, 13433, 512, 23, 4, 0, false⟩, ⟨13433, 13945, 512, 22, 4, 0, false⟩,
   ⟨13945, 14457, 512, 21, 4, 0, false⟩, ⟨14457, 15481, 512, 20, 7, 0, false⟩,
   ⟨15481, 16505, 512, 18, 5, 0, false⟩, ⟨16505, 17529, 512, 16, 5, 0, false⟩,
   ⟨17529, 18553, 512, 14, 5, 0, false⟩, ⟨18553, 19577, 512, 12, 5, 0, false⟩,
   ⟨19577, 20601, 512, 10, 4, 0, false⟩, ⟨20601, 21625, 512, 8, 4, 0, false⟩,
   ⟨21625, 22649, 512, 6, 4, 0, false⟩, ⟨45298, 47225, 1024, 4, 3, 0, false⟩,
   ⟨47225, 49152, 1024, 2, 2, 0, false⟩]
theorem pcp081_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp081_pPos pcp081_pNeg pcp081_pPosCol pcp081_pNegCol
      1021 1024 2635 2655 2000 3 48 1 49152 1024 2555 512 pcp081_od3_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od3_s1_74 <|
  checkOddSegFast_nil (by decide)

theorem pcp081_od3_s1 :
    OnRect 1021 1024 2635 2655 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp081_alpha 48 1 3
        2555 512 49152 1024) :=
  pcp081_oddSeg 3 2555 512 (by decide) 49152 1024 (by decide)
    pcp081_od3_s1_boxes rfl pcp081_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
