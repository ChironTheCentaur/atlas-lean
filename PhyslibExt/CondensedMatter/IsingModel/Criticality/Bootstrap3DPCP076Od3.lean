/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP076Core

/-!
# Parent Odd Continuum Chunk 3 for `[1021/2000,64/125]x[511/400,103/80]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp076_od3_s0_0 :
    pcp076_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp076_od3_s0_1 :
    pcp076_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp076_od3_s0_2 :
    pcp076_odBoxOk 3
      ⟨130, 131, 32, 44, 15, 5, true⟩ = true := by
  decide +kernel
theorem pcp076_od3_s0_3 :
    pcp076_odBoxOk 3
      ⟨262, 263, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp076_od3_s0_4 :
    pcp076_odBoxOk 3
      ⟨1052, 1053, 256, 50, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp076_od3_s0_5 :
    pcp076_odBoxOk 3
      ⟨2106, 2107, 512, 50, 16, 5, true⟩ = true := by
  decide +kernel
def pcp076_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 14, 1, true⟩, ⟨129, 130, 32, 44, 13, 4, true⟩,
   ⟨130, 131, 32, 44, 15, 5, true⟩, ⟨262, 263, 64, 44, 15, 4, true⟩,
   ⟨1052, 1053, 256, 50, 15, 4, true⟩, ⟨2106, 2107, 512, 50, 16, 5, true⟩]
theorem pcp076_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp076_pPos pcp076_pNeg pcp076_pPosCol pcp076_pNegCol
      1021 1024 2555 2575 2000 3 48 1 2107 512 128 32 pcp076_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp076_od3_s0 :
    OnRect 1021 1024 2555 2575 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp076_alpha 48 1 3
        128 32 2107 512) :=
  pcp076_oddSeg 3 128 32 (by decide) 2107 512 (by decide)
    pcp076_od3_s0_boxes rfl pcp076_od3_s0_ok

theorem pcp076_od3_s1_0 :
    pcp076_odBoxOk 3
      ⟨2491, 2493, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_1 :
    pcp076_odBoxOk 3
      ⟨2493, 2497, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_2 :
    pcp076_odBoxOk 3
      ⟨2497, 2505, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_3 :
    pcp076_odBoxOk 3
      ⟨2505, 2521, 512, 44, 13, 2, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_4 :
    pcp076_odBoxOk 3
      ⟨2521, 2537, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_5 :
    pcp076_odBoxOk 3
      ⟨2537, 2553, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_6 :
    pcp076_odBoxOk 3
      ⟨2553, 2569, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_7 :
    pcp076_odBoxOk 3
      ⟨2569, 2585, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_8 :
    pcp076_odBoxOk 3
      ⟨2585, 2617, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_9 :
    pcp076_odBoxOk 3
      ⟨2617, 2649, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_10 :
    pcp076_odBoxOk 3
      ⟨2649, 2681, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_11 :
    pcp076_odBoxOk 3
      ⟨2681, 2713, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_12 :
    pcp076_odBoxOk 3
      ⟨2713, 2745, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_13 :
    pcp076_odBoxOk 3
      ⟨2745, 2777, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_14 :
    pcp076_odBoxOk 3
      ⟨2777, 2809, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_15 :
    pcp076_odBoxOk 3
      ⟨2809, 2841, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_16 :
    pcp076_odBoxOk 3
      ⟨2841, 2873, 512, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_17 :
    pcp076_odBoxOk 3
      ⟨2873, 2937, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_18 :
    pcp076_odBoxOk 3
      ⟨2937, 3001, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_19 :
    pcp076_odBoxOk 3
      ⟨3001, 3065, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_20 :
    pcp076_odBoxOk 3
      ⟨3065, 3129, 512, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_21 :
    pcp076_odBoxOk 3
      ⟨3129, 3193, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_22 :
    pcp076_odBoxOk 3
      ⟨3193, 3257, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_23 :
    pcp076_odBoxOk 3
      ⟨3257, 3321, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_24 :
    pcp076_odBoxOk 3
      ⟨3321, 3385, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_25 :
    pcp076_odBoxOk 3
      ⟨3385, 3449, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_26 :
    pcp076_odBoxOk 3
      ⟨3449, 3513, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_27 :
    pcp076_odBoxOk 3
      ⟨3513, 3577, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_28 :
    pcp076_odBoxOk 3
      ⟨3577, 3641, 512, 42, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_29 :
    pcp076_odBoxOk 3
      ⟨3641, 3769, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_30 :
    pcp076_odBoxOk 3
      ⟨3769, 3897, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_31 :
    pcp076_odBoxOk 3
      ⟨3897, 4025, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_32 :
    pcp076_odBoxOk 3
      ⟨4025, 4153, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_33 :
    pcp076_odBoxOk 3
      ⟨4153, 4281, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_34 :
    pcp076_odBoxOk 3
      ⟨4281, 4409, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_35 :
    pcp076_odBoxOk 3
      ⟨4409, 4537, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_36 :
    pcp076_odBoxOk 3
      ⟨4537, 4665, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_37 :
    pcp076_odBoxOk 3
      ⟨4665, 4793, 512, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_38 :
    pcp076_odBoxOk 3
      ⟨4793, 4921, 512, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_39 :
    pcp076_odBoxOk 3
      ⟨4921, 5049, 512, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_40 :
    pcp076_odBoxOk 3
      ⟨5049, 5177, 512, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_41 :
    pcp076_odBoxOk 3
      ⟨5177, 5433, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_42 :
    pcp076_odBoxOk 3
      ⟨5433, 5689, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_43 :
    pcp076_odBoxOk 3
      ⟨5689, 5945, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_44 :
    pcp076_odBoxOk 3
      ⟨5945, 6201, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_45 :
    pcp076_odBoxOk 3
      ⟨6201, 6457, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_46 :
    pcp076_odBoxOk 3
      ⟨6457, 6713, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_47 :
    pcp076_odBoxOk 3
      ⟨6713, 6969, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_48 :
    pcp076_odBoxOk 3
      ⟨6969, 7225, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_49 :
    pcp076_odBoxOk 3
      ⟨7225, 7481, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_50 :
    pcp076_odBoxOk 3
      ⟨7481, 7737, 512, 34, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_51 :
    pcp076_odBoxOk 3
      ⟨7737, 7993, 512, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_52 :
    pcp076_odBoxOk 3
      ⟨7993, 8249, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_53 :
    pcp076_odBoxOk 3
      ⟨8249, 8761, 512, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_54 :
    pcp076_odBoxOk 3
      ⟨8761, 9273, 512, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_55 :
    pcp076_odBoxOk 3
      ⟨9273, 9785, 512, 30, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_56 :
    pcp076_odBoxOk 3
      ⟨9785, 10297, 512, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_57 :
    pcp076_odBoxOk 3
      ⟨10297, 10809, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_58 :
    pcp076_odBoxOk 3
      ⟨10809, 11321, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_59 :
    pcp076_odBoxOk 3
      ⟨11321, 11833, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_60 :
    pcp076_odBoxOk 3
      ⟨11833, 12345, 512, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_61 :
    pcp076_odBoxOk 3
      ⟨12345, 12857, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_62 :
    pcp076_odBoxOk 3
      ⟨12857, 13369, 512, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_63 :
    pcp076_odBoxOk 3
      ⟨13369, 13881, 512, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_64 :
    pcp076_odBoxOk 3
      ⟨13881, 14393, 512, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_65 :
    pcp076_odBoxOk 3
      ⟨14393, 15417, 512, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_66 :
    pcp076_odBoxOk 3
      ⟨15417, 16441, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_67 :
    pcp076_odBoxOk 3
      ⟨16441, 17465, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_68 :
    pcp076_odBoxOk 3
      ⟨17465, 18489, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_69 :
    pcp076_odBoxOk 3
      ⟨18489, 19513, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_70 :
    pcp076_odBoxOk 3
      ⟨19513, 20537, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_71 :
    pcp076_odBoxOk 3
      ⟨20537, 21561, 512, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_72 :
    pcp076_odBoxOk 3
      ⟨21561, 22585, 512, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_73 :
    pcp076_odBoxOk 3
      ⟨45170, 47161, 1024, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od3_s1_74 :
    pcp076_odBoxOk 3
      ⟨47161, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp076_od3_s1_boxes : List OddFastBox :=
  [⟨2491, 2493, 512, 50, 14, 1, false⟩, ⟨2493, 2497, 512, 44, 13, 1, false⟩,
   ⟨2497, 2505, 512, 44, 13, 1, false⟩, ⟨2505, 2521, 512, 44, 13, 2, false⟩,
   ⟨2521, 2537, 512, 44, 12, 1, false⟩, ⟨2537, 2553, 512, 44, 11, 1, false⟩,
   ⟨2553, 2569, 512, 44, 11, 1, false⟩, ⟨2569, 2585, 512, 43, 10, 1, false⟩,
   ⟨2585, 2617, 512, 43, 12, 1, false⟩, ⟨2617, 2649, 512, 43, 11, 1, false⟩,
   ⟨2649, 2681, 512, 43, 10, 1, false⟩, ⟨2681, 2713, 512, 43, 10, 1, false⟩,
   ⟨2713, 2745, 512, 43, 9, 1, false⟩, ⟨2745, 2777, 512, 43, 9, 1, false⟩,
   ⟨2777, 2809, 512, 43, 9, 1, false⟩, ⟨2809, 2841, 512, 43, 9, 1, false⟩,
   ⟨2841, 2873, 512, 43, 8, 1, false⟩, ⟨2873, 2937, 512, 43, 11, 1, false⟩,
   ⟨2937, 3001, 512, 43, 9, 1, false⟩, ⟨3001, 3065, 512, 43, 9, 1, false⟩,
   ⟨3065, 3129, 512, 43, 8, 1, false⟩, ⟨3129, 3193, 512, 42, 8, 1, false⟩,
   ⟨3193, 3257, 512, 42, 8, 1, false⟩, ⟨3257, 3321, 512, 42, 7, 1, false⟩,
   ⟨3321, 3385, 512, 42, 7, 1, false⟩, ⟨3385, 3449, 512, 42, 7, 1, false⟩,
   ⟨3449, 3513, 512, 42, 7, 1, false⟩, ⟨3513, 3577, 512, 42, 7, 1, false⟩,
   ⟨3577, 3641, 512, 42, 6, 1, false⟩, ⟨3641, 3769, 512, 41, 9, 1, false⟩,
   ⟨3769, 3897, 512, 41, 8, 1, false⟩, ⟨3897, 4025, 512, 41, 7, 1, false⟩,
   ⟨4025, 4153, 512, 41, 7, 1, false⟩, ⟨4153, 4281, 512, 40, 6, 1, false⟩,
   ⟨4281, 4409, 512, 40, 6, 1, false⟩, ⟨4409, 4537, 512, 40, 6, 1, false⟩,
   ⟨4537, 4665, 512, 40, 6, 1, false⟩, ⟨4665, 4793, 512, 39, 5, 1, false⟩,
   ⟨4793, 4921, 512, 39, 5, 1, false⟩, ⟨4921, 5049, 512, 39, 5, 1, false⟩,
   ⟨5049, 5177, 512, 39, 5, 1, false⟩, ⟨5177, 5433, 512, 38, 8, 1, false⟩,
   ⟨5433, 5689, 512, 38, 7, 1, false⟩, ⟨5689, 5945, 512, 37, 6, 1, false⟩,
   ⟨5945, 6201, 512, 37, 5, 1, false⟩, ⟨6201, 6457, 512, 36, 5, 1, false⟩,
   ⟨6457, 6713, 512, 36, 5, 1, false⟩, ⟨6713, 6969, 512, 35, 5, 1, false⟩,
   ⟨6969, 7225, 512, 35, 5, 1, false⟩, ⟨7225, 7481, 512, 34, 5, 1, false⟩,
   ⟨7481, 7737, 512, 34, 4, 1, false⟩, ⟨7737, 7993, 512, 33, 6, 0, false⟩,
   ⟨7993, 8249, 512, 33, 5, 0, false⟩, ⟨8249, 8761, 512, 32, 7, 1, false⟩,
   ⟨8761, 9273, 512, 31, 6, 1, false⟩, ⟨9273, 9785, 512, 30, 8, 0, false⟩,
   ⟨9785, 10297, 512, 29, 6, 0, false⟩, ⟨10297, 10809, 512, 28, 5, 0, false⟩,
   ⟨10809, 11321, 512, 27, 5, 0, false⟩, ⟨11321, 11833, 512, 26, 5, 0, false⟩,
   ⟨11833, 12345, 512, 25, 4, 0, false⟩, ⟨12345, 12857, 512, 24, 4, 0, false⟩,
   ⟨12857, 13369, 512, 23, 4, 0, false⟩, ⟨13369, 13881, 512, 22, 4, 0, false⟩,
   ⟨13881, 14393, 512, 21, 4, 0, false⟩, ⟨14393, 15417, 512, 20, 7, 0, false⟩,
   ⟨15417, 16441, 512, 18, 5, 0, false⟩, ⟨16441, 17465, 512, 16, 5, 0, false⟩,
   ⟨17465, 18489, 512, 14, 5, 0, false⟩, ⟨18489, 19513, 512, 12, 4, 0, false⟩,
   ⟨19513, 20537, 512, 10, 4, 0, false⟩, ⟨20537, 21561, 512, 8, 4, 0, false⟩,
   ⟨21561, 22585, 512, 6, 4, 0, false⟩, ⟨45170, 47161, 1024, 4, 3, 0, false⟩,
   ⟨47161, 49152, 1024, 2, 2, 0, false⟩]
theorem pcp076_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp076_pPos pcp076_pNeg pcp076_pPosCol pcp076_pNegCol
      1021 1024 2555 2575 2000 3 48 1 49152 1024 2491 512 pcp076_od3_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od3_s1_74 <|
  checkOddSegFast_nil (by decide)

theorem pcp076_od3_s1 :
    OnRect 1021 1024 2555 2575 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp076_alpha 48 1 3
        2491 512 49152 1024) :=
  pcp076_oddSeg 3 2491 512 (by decide) 49152 1024 (by decide)
    pcp076_od3_s1_boxes rfl pcp076_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
