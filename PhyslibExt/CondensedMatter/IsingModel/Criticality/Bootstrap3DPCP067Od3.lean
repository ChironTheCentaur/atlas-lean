/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP067Core

/-!
# Parent Odd Continuum Chunk 3 for `[517/1000,324/625]x[2481/2000,2499/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp067_od3_s0_0 :
    pcp067_odBoxOk 3
      ⟨128, 129, 32, 44, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp067_od3_s0_1 :
    pcp067_odBoxOk 3
      ⟨129, 130, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp067_od3_s0_2 :
    pcp067_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp067_od3_s0_3 :
    pcp067_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp067_od3_s0_4 :
    pcp067_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp067_od3_s0_5 :
    pcp067_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp067_od3_s0_6 :
    pcp067_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp067_od3_s0_7 :
    pcp067_odBoxOk 3
      ⟨135, 136, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp067_od3_s0_8 :
    pcp067_odBoxOk 3
      ⟨136, 137, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp067_od3_s0_9 :
    pcp067_odBoxOk 3
      ⟨137, 138, 32, 44, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp067_od3_s0_10 :
    pcp067_odBoxOk 3
      ⟨276, 277, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp067_od3_s0_11 :
    pcp067_odBoxOk 3
      ⟨277, 278, 64, 44, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp067_od3_s0_12 :
    pcp067_odBoxOk 3
      ⟨278, 279, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp067_od3_s0_13 :
    pcp067_odBoxOk 3
      ⟨1116, 1117, 256, 50, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp067_od3_s0_14 :
    pcp067_odBoxOk 3
      ⟨2234, 2235, 512, 50, 16, 5, true⟩ = true := by
  decide +kernel
def pcp067_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 13, 4, true⟩, ⟨129, 130, 32, 44, 14, 1, true⟩,
   ⟨130, 131, 32, 44, 13, 1, true⟩, ⟨131, 132, 32, 44, 13, 1, true⟩,
   ⟨132, 133, 32, 44, 12, 1, true⟩, ⟨133, 134, 32, 44, 12, 1, true⟩,
   ⟨134, 135, 32, 44, 13, 1, true⟩, ⟨135, 136, 32, 44, 13, 1, true⟩,
   ⟨136, 137, 32, 44, 14, 1, true⟩, ⟨137, 138, 32, 44, 16, 1, true⟩,
   ⟨276, 277, 64, 44, 14, 1, true⟩, ⟨277, 278, 64, 44, 13, 4, true⟩,
   ⟨278, 279, 64, 44, 15, 4, true⟩, ⟨1116, 1117, 256, 50, 15, 4, true⟩,
   ⟨2234, 2235, 512, 50, 16, 5, true⟩]
theorem pcp067_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp067_pPos pcp067_pNeg pcp067_pPosCol pcp067_pNegCol
      5170 5184 12405 12495 10000 3 48 1 2235 512 128 32 pcp067_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp067_od3_s0 :
    OnRect 5170 5184 12405 12495 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp067_alpha 48 1 3
        128 32 2235 512) :=
  pcp067_oddSeg 3 128 32 (by decide) 2235 512 (by decide)
    pcp067_od3_s0_boxes rfl pcp067_od3_s0_ok

theorem pcp067_od3_s1_0 :
    pcp067_odBoxOk 3
      ⟨2427, 2429, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_1 :
    pcp067_odBoxOk 3
      ⟨2429, 2433, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_2 :
    pcp067_odBoxOk 3
      ⟨2433, 2441, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_3 :
    pcp067_odBoxOk 3
      ⟨2441, 2457, 512, 44, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_4 :
    pcp067_odBoxOk 3
      ⟨2457, 2473, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_5 :
    pcp067_odBoxOk 3
      ⟨2473, 2489, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_6 :
    pcp067_odBoxOk 3
      ⟨2489, 2505, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_7 :
    pcp067_odBoxOk 3
      ⟨2505, 2521, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_8 :
    pcp067_odBoxOk 3
      ⟨2521, 2553, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_9 :
    pcp067_odBoxOk 3
      ⟨2553, 2585, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_10 :
    pcp067_odBoxOk 3
      ⟨2585, 2617, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_11 :
    pcp067_odBoxOk 3
      ⟨2617, 2649, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_12 :
    pcp067_odBoxOk 3
      ⟨2649, 2681, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_13 :
    pcp067_odBoxOk 3
      ⟨2681, 2713, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_14 :
    pcp067_odBoxOk 3
      ⟨2713, 2745, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_15 :
    pcp067_odBoxOk 3
      ⟨2745, 2777, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_16 :
    pcp067_odBoxOk 3
      ⟨2777, 2809, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_17 :
    pcp067_odBoxOk 3
      ⟨2809, 2873, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_18 :
    pcp067_odBoxOk 3
      ⟨2873, 2937, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_19 :
    pcp067_odBoxOk 3
      ⟨2937, 3001, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_20 :
    pcp067_odBoxOk 3
      ⟨3001, 3065, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_21 :
    pcp067_odBoxOk 3
      ⟨3065, 3129, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_22 :
    pcp067_odBoxOk 3
      ⟨3129, 3193, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_23 :
    pcp067_odBoxOk 3
      ⟨3193, 3257, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_24 :
    pcp067_odBoxOk 3
      ⟨3257, 3321, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_25 :
    pcp067_odBoxOk 3
      ⟨3321, 3385, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_26 :
    pcp067_odBoxOk 3
      ⟨3385, 3449, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_27 :
    pcp067_odBoxOk 3
      ⟨3449, 3513, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_28 :
    pcp067_odBoxOk 3
      ⟨3513, 3577, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_29 :
    pcp067_odBoxOk 3
      ⟨3577, 3641, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_30 :
    pcp067_odBoxOk 3
      ⟨3641, 3705, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_31 :
    pcp067_odBoxOk 3
      ⟨3705, 3769, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_32 :
    pcp067_odBoxOk 3
      ⟨3769, 3833, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_33 :
    pcp067_odBoxOk 3
      ⟨3833, 3897, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_34 :
    pcp067_odBoxOk 3
      ⟨3897, 3961, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_35 :
    pcp067_odBoxOk 3
      ⟨3961, 4025, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_36 :
    pcp067_odBoxOk 3
      ⟨4025, 4089, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_37 :
    pcp067_odBoxOk 3
      ⟨4089, 4153, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_38 :
    pcp067_odBoxOk 3
      ⟨4153, 4217, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_39 :
    pcp067_odBoxOk 3
      ⟨4217, 4281, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_40 :
    pcp067_odBoxOk 3
      ⟨4281, 4345, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_41 :
    pcp067_odBoxOk 3
      ⟨4345, 4409, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_42 :
    pcp067_odBoxOk 3
      ⟨4409, 4473, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_43 :
    pcp067_odBoxOk 3
      ⟨4473, 4537, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_44 :
    pcp067_odBoxOk 3
      ⟨4537, 4601, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_45 :
    pcp067_odBoxOk 3
      ⟨4601, 4665, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_46 :
    pcp067_odBoxOk 3
      ⟨4665, 4729, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_47 :
    pcp067_odBoxOk 3
      ⟨4729, 4793, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_48 :
    pcp067_odBoxOk 3
      ⟨4793, 4857, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_49 :
    pcp067_odBoxOk 3
      ⟨4857, 4921, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_50 :
    pcp067_odBoxOk 3
      ⟨4921, 4985, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_51 :
    pcp067_odBoxOk 3
      ⟨4985, 5049, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_52 :
    pcp067_odBoxOk 3
      ⟨5049, 5113, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_53 :
    pcp067_odBoxOk 3
      ⟨5113, 5177, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_54 :
    pcp067_odBoxOk 3
      ⟨5177, 5305, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_55 :
    pcp067_odBoxOk 3
      ⟨5305, 5433, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_56 :
    pcp067_odBoxOk 3
      ⟨5433, 5561, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_57 :
    pcp067_odBoxOk 3
      ⟨5561, 5689, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_58 :
    pcp067_odBoxOk 3
      ⟨5689, 5817, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_59 :
    pcp067_odBoxOk 3
      ⟨5817, 5945, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_60 :
    pcp067_odBoxOk 3
      ⟨5945, 6073, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_61 :
    pcp067_odBoxOk 3
      ⟨6073, 6201, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_62 :
    pcp067_odBoxOk 3
      ⟨6201, 6329, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_63 :
    pcp067_odBoxOk 3
      ⟨6329, 6457, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_64 :
    pcp067_odBoxOk 3
      ⟨6457, 6585, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_65 :
    pcp067_odBoxOk 3
      ⟨6585, 6841, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_66 :
    pcp067_odBoxOk 3
      ⟨6841, 7097, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_67 :
    pcp067_odBoxOk 3
      ⟨7097, 7353, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_68 :
    pcp067_odBoxOk 3
      ⟨7353, 7609, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_69 :
    pcp067_odBoxOk 3
      ⟨7609, 7865, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_70 :
    pcp067_odBoxOk 3
      ⟨7865, 8121, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_71 :
    pcp067_odBoxOk 3
      ⟨8121, 8377, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_72 :
    pcp067_odBoxOk 3
      ⟨8377, 8633, 512, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_73 :
    pcp067_odBoxOk 3
      ⟨8633, 8889, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_74 :
    pcp067_odBoxOk 3
      ⟨8889, 9145, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_75 :
    pcp067_odBoxOk 3
      ⟨9145, 9401, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_76 :
    pcp067_odBoxOk 3
      ⟨9401, 9913, 512, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_77 :
    pcp067_odBoxOk 3
      ⟨9913, 10425, 512, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_78 :
    pcp067_odBoxOk 3
      ⟨10425, 10937, 512, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_79 :
    pcp067_odBoxOk 3
      ⟨10937, 11449, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_80 :
    pcp067_odBoxOk 3
      ⟨11449, 11961, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_81 :
    pcp067_odBoxOk 3
      ⟨11961, 12473, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_82 :
    pcp067_odBoxOk 3
      ⟨12473, 12985, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_83 :
    pcp067_odBoxOk 3
      ⟨12985, 13497, 512, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_84 :
    pcp067_odBoxOk 3
      ⟨13497, 14009, 512, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_85 :
    pcp067_odBoxOk 3
      ⟨14009, 14521, 512, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_86 :
    pcp067_odBoxOk 3
      ⟨14521, 15033, 512, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_87 :
    pcp067_odBoxOk 3
      ⟨15033, 16057, 512, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_88 :
    pcp067_odBoxOk 3
      ⟨16057, 17081, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_89 :
    pcp067_odBoxOk 3
      ⟨17081, 18105, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_90 :
    pcp067_odBoxOk 3
      ⟨18105, 19129, 512, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_91 :
    pcp067_odBoxOk 3
      ⟨19129, 20153, 512, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_92 :
    pcp067_odBoxOk 3
      ⟨20153, 21177, 512, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_93 :
    pcp067_odBoxOk 3
      ⟨21177, 22201, 512, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_94 :
    pcp067_odBoxOk 3
      ⟨22201, 23225, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od3_s1_95 :
    pcp067_odBoxOk 3
      ⟨23225, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp067_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨2427, 2429, 512, 50, 14, 1, false⟩, ⟨2429, 2433, 512, 44, 13, 1, false⟩,
   ⟨2433, 2441, 512, 44, 13, 1, false⟩, ⟨2441, 2457, 512, 44, 15, 2, false⟩,
   ⟨2457, 2473, 512, 44, 12, 1, false⟩, ⟨2473, 2489, 512, 44, 12, 1, false⟩,
   ⟨2489, 2505, 512, 44, 11, 1, false⟩, ⟨2505, 2521, 512, 44, 11, 1, false⟩,
   ⟨2521, 2553, 512, 44, 13, 1, false⟩, ⟨2553, 2585, 512, 44, 11, 1, false⟩,
   ⟨2585, 2617, 512, 43, 10, 1, false⟩, ⟨2617, 2649, 512, 43, 10, 1, false⟩,
   ⟨2649, 2681, 512, 43, 10, 1, false⟩, ⟨2681, 2713, 512, 43, 9, 1, false⟩,
   ⟨2713, 2745, 512, 43, 9, 1, false⟩, ⟨2745, 2777, 512, 43, 9, 1, false⟩,
   ⟨2777, 2809, 512, 43, 9, 1, false⟩, ⟨2809, 2873, 512, 43, 11, 1, false⟩,
   ⟨2873, 2937, 512, 43, 10, 1, false⟩, ⟨2937, 3001, 512, 43, 9, 1, false⟩,
   ⟨3001, 3065, 512, 43, 9, 1, false⟩, ⟨3065, 3129, 512, 43, 9, 1, false⟩,
   ⟨3129, 3193, 512, 42, 9, 1, false⟩, ⟨3193, 3257, 512, 42, 8, 1, false⟩,
   ⟨3257, 3321, 512, 42, 8, 1, false⟩, ⟨3321, 3385, 512, 42, 8, 1, false⟩,
   ⟨3385, 3449, 512, 42, 8, 1, false⟩, ⟨3449, 3513, 512, 42, 8, 1, false⟩,
   ⟨3513, 3577, 512, 42, 8, 1, false⟩, ⟨3577, 3641, 512, 42, 8, 1, false⟩,
   ⟨3641, 3705, 512, 41, 8, 1, false⟩, ⟨3705, 3769, 512, 41, 7, 1, false⟩,
   ⟨3769, 3833, 512, 41, 7, 1, false⟩, ⟨3833, 3897, 512, 41, 7, 1, false⟩,
   ⟨3897, 3961, 512, 41, 7, 1, false⟩, ⟨3961, 4025, 512, 41, 7, 1, false⟩,
   ⟨4025, 4089, 512, 41, 7, 1, false⟩, ⟨4089, 4153, 512, 41, 7, 1, false⟩,
   ⟨4153, 4217, 512, 40, 7, 1, false⟩, ⟨4217, 4281, 512, 40, 7, 1, false⟩,
   ⟨4281, 4345, 512, 40, 7, 1, false⟩, ⟨4345, 4409, 512, 40, 7, 1, false⟩,
   ⟨4409, 4473, 512, 40, 7, 1, false⟩, ⟨4473, 4537, 512, 40, 7, 1, false⟩,
   ⟨4537, 4601, 512, 40, 7, 1, false⟩, ⟨4601, 4665, 512, 40, 7, 1, false⟩,
   ⟨4665, 4729, 512, 39, 7, 1, false⟩, ⟨4729, 4793, 512, 39, 7, 1, false⟩,
   ⟨4793, 4857, 512, 39, 7, 1, false⟩, ⟨4857, 4921, 512, 39, 7, 1, false⟩,
   ⟨4921, 4985, 512, 39, 7, 1, false⟩, ⟨4985, 5049, 512, 39, 7, 1, false⟩,
   ⟨5049, 5113, 512, 39, 6, 1, false⟩, ⟨5113, 5177, 512, 39, 6, 1, false⟩,
   ⟨5177, 5305, 512, 38, 9, 1, false⟩, ⟨5305, 5433, 512, 38, 7, 1, false⟩,
   ⟨5433, 5561, 512, 38, 7, 1, false⟩, ⟨5561, 5689, 512, 38, 7, 1, false⟩,
   ⟨5689, 5817, 512, 37, 6, 1, false⟩, ⟨5817, 5945, 512, 37, 6, 1, false⟩]
def pcp067_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨5945, 6073, 512, 37, 6, 1, false⟩, ⟨6073, 6201, 512, 37, 5, 1, false⟩,
   ⟨6201, 6329, 512, 36, 5, 1, false⟩, ⟨6329, 6457, 512, 36, 5, 1, false⟩,
   ⟨6457, 6585, 512, 36, 5, 1, false⟩, ⟨6585, 6841, 512, 36, 8, 1, false⟩,
   ⟨6841, 7097, 512, 35, 6, 1, false⟩, ⟨7097, 7353, 512, 35, 6, 1, false⟩,
   ⟨7353, 7609, 512, 34, 5, 1, false⟩, ⟨7609, 7865, 512, 34, 5, 1, false⟩,
   ⟨7865, 8121, 512, 33, 5, 1, false⟩, ⟨8121, 8377, 512, 33, 5, 1, false⟩,
   ⟨8377, 8633, 512, 32, 6, 0, false⟩, ⟨8633, 8889, 512, 32, 5, 0, false⟩,
   ⟨8889, 9145, 512, 31, 5, 0, false⟩, ⟨9145, 9401, 512, 31, 5, 0, false⟩,
   ⟨9401, 9913, 512, 30, 6, 1, false⟩, ⟨9913, 10425, 512, 29, 6, 1, false⟩,
   ⟨10425, 10937, 512, 28, 6, 0, false⟩, ⟨10937, 11449, 512, 27, 5, 0, false⟩,
   ⟨11449, 11961, 512, 26, 5, 0, false⟩, ⟨11961, 12473, 512, 25, 5, 0, false⟩,
   ⟨12473, 12985, 512, 24, 4, 0, false⟩, ⟨12985, 13497, 512, 23, 4, 0, false⟩,
   ⟨13497, 14009, 512, 22, 4, 0, false⟩, ⟨14009, 14521, 512, 21, 4, 0, false⟩,
   ⟨14521, 15033, 512, 20, 4, 0, false⟩, ⟨15033, 16057, 512, 19, 7, 0, false⟩,
   ⟨16057, 17081, 512, 17, 5, 0, false⟩, ⟨17081, 18105, 512, 15, 5, 0, false⟩,
   ⟨18105, 19129, 512, 13, 5, 0, false⟩, ⟨19129, 20153, 512, 11, 5, 0, false⟩,
   ⟨20153, 21177, 512, 9, 4, 0, false⟩, ⟨21177, 22201, 512, 7, 4, 0, false⟩,
   ⟨22201, 23225, 512, 5, 4, 0, false⟩, ⟨23225, 24576, 512, 3, 3, 0, false⟩]
def pcp067_od3_s1_boxes : List OddFastBox :=
  pcp067_od3_s1_boxes_c0 ++ pcp067_od3_s1_boxes_c1
private theorem pcp067_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp067_pPos pcp067_pNeg pcp067_pPosCol pcp067_pNegCol
      5170 5184 12405 12495 10000 3 48 1 24576 512
      5945 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp067_pPos pcp067_pNeg pcp067_pPosCol pcp067_pNegCol
      5170 5184 12405 12495 10000 3 48 1 24576 512
      2427 512 (pcp067_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_59 <|
  hr
private theorem pcp067_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp067_pPos pcp067_pNeg pcp067_pPosCol pcp067_pNegCol
      5170 5184 12405 12495 10000 3 48 1 24576 512
      5945 512 pcp067_od3_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od3_s1_95 <|
  checkOddSegFast_nil (by decide)
theorem pcp067_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp067_pPos pcp067_pNeg pcp067_pPosCol pcp067_pNegCol
      5170 5184 12405 12495 10000 3 48 1 24576 512
      2427 512 pcp067_od3_s1_boxes = true :=
  pcp067_od3_s1_ok_s0 <|
  pcp067_od3_s1_ok_last

theorem pcp067_od3_s1 :
    OnRect 5170 5184 12405 12495 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp067_alpha 48 1 3
        2427 512 24576 512) :=
  pcp067_oddSeg 3 2427 512 (by decide) 24576 512 (by decide)
    pcp067_od3_s1_boxes rfl pcp067_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
