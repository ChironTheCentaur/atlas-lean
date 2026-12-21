/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP078Core

/-!
# Parent Odd Continuum Chunk 2 for `[1021/2000,64/125]x[103/80,519/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp078_od2_s0_0 :
    pcp078_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 4, true⟩ = true := by
  decide +kernel
theorem pcp078_od2_s0_1 :
    pcp078_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp078_od2_s0_2 :
    pcp078_odBoxOk 2
      ⟨51, 52, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp078_od2_s0_3 :
    pcp078_odBoxOk 2
      ⟨104, 105, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp078_od2_s0_4 :
    pcp078_odBoxOk 2
      ⟨105, 106, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp078_od2_s0_5 :
    pcp078_odBoxOk 2
      ⟨106, 107, 32, 45, 17, 4, true⟩ = true := by
  decide +kernel
theorem pcp078_od2_s0_6 :
    pcp078_odBoxOk 2
      ⟨856, 857, 256, 51, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp078_od2_s0_7 :
    pcp078_odBoxOk 2
      ⟨1714, 1715, 512, 51, 15, 4, true⟩ = true := by
  decide +kernel
def pcp078_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 11, 4, true⟩, ⟨50, 51, 16, 45, 11, 1, true⟩, ⟨51, 52, 16, 45, 12, 1, true⟩,
   ⟨104, 105, 32, 45, 11, 1, true⟩, ⟨105, 106, 32, 45, 12, 1, true⟩,
   ⟨106, 107, 32, 45, 17, 4, true⟩, ⟨856, 857, 256, 51, 14, 4, true⟩,
   ⟨1714, 1715, 512, 51, 15, 4, true⟩]
theorem pcp078_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp078_pPos pcp078_pNeg pcp078_pPosCol pcp078_pNegCol
      1021 1024 2575 2595 2000 2 48 1 1715 512 24 8 pcp078_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp078_od2_s0 :
    OnRect 1021 1024 2575 2595 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp078_alpha 48 1 2
        24 8 1715 512) :=
  pcp078_oddSeg 2 24 8 (by decide) 1715 512 (by decide)
    pcp078_od2_s0_boxes rfl pcp078_od2_s0_ok

theorem pcp078_od2_s1_0 :
    pcp078_odBoxOk 2
      ⟨2507, 2509, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_1 :
    pcp078_odBoxOk 2
      ⟨2509, 2513, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_2 :
    pcp078_odBoxOk 2
      ⟨2513, 2521, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_3 :
    pcp078_odBoxOk 2
      ⟨2521, 2537, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_4 :
    pcp078_odBoxOk 2
      ⟨2537, 2553, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_5 :
    pcp078_odBoxOk 2
      ⟨2553, 2569, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_6 :
    pcp078_odBoxOk 2
      ⟨2569, 2601, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_7 :
    pcp078_odBoxOk 2
      ⟨2601, 2633, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_8 :
    pcp078_odBoxOk 2
      ⟨2633, 2665, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_9 :
    pcp078_odBoxOk 2
      ⟨2665, 2697, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_10 :
    pcp078_odBoxOk 2
      ⟨2697, 2729, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_11 :
    pcp078_odBoxOk 2
      ⟨2729, 2761, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_12 :
    pcp078_odBoxOk 2
      ⟨2761, 2793, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_13 :
    pcp078_odBoxOk 2
      ⟨2793, 2825, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_14 :
    pcp078_odBoxOk 2
      ⟨2825, 2857, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_15 :
    pcp078_odBoxOk 2
      ⟨2857, 2921, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_16 :
    pcp078_odBoxOk 2
      ⟨2921, 2985, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_17 :
    pcp078_odBoxOk 2
      ⟨2985, 3049, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_18 :
    pcp078_odBoxOk 2
      ⟨3049, 3113, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_19 :
    pcp078_odBoxOk 2
      ⟨3113, 3177, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_20 :
    pcp078_odBoxOk 2
      ⟨3177, 3241, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_21 :
    pcp078_odBoxOk 2
      ⟨3241, 3305, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_22 :
    pcp078_odBoxOk 2
      ⟨3305, 3369, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_23 :
    pcp078_odBoxOk 2
      ⟨3369, 3433, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_24 :
    pcp078_odBoxOk 2
      ⟨3433, 3497, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_25 :
    pcp078_odBoxOk 2
      ⟨3497, 3561, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_26 :
    pcp078_odBoxOk 2
      ⟨3561, 3625, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_27 :
    pcp078_odBoxOk 2
      ⟨3625, 3689, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_28 :
    pcp078_odBoxOk 2
      ⟨3689, 3753, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_29 :
    pcp078_odBoxOk 2
      ⟨3753, 3817, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_30 :
    pcp078_odBoxOk 2
      ⟨3817, 3881, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_31 :
    pcp078_odBoxOk 2
      ⟨3881, 3945, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_32 :
    pcp078_odBoxOk 2
      ⟨3945, 4009, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_33 :
    pcp078_odBoxOk 2
      ⟨4009, 4073, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_34 :
    pcp078_odBoxOk 2
      ⟨4073, 4137, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_35 :
    pcp078_odBoxOk 2
      ⟨4137, 4201, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_36 :
    pcp078_odBoxOk 2
      ⟨4201, 4265, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_37 :
    pcp078_odBoxOk 2
      ⟨4265, 4329, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_38 :
    pcp078_odBoxOk 2
      ⟨4329, 4393, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_39 :
    pcp078_odBoxOk 2
      ⟨4393, 4457, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_40 :
    pcp078_odBoxOk 2
      ⟨4457, 4521, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_41 :
    pcp078_odBoxOk 2
      ⟨4521, 4649, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_42 :
    pcp078_odBoxOk 2
      ⟨4649, 4777, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_43 :
    pcp078_odBoxOk 2
      ⟨4777, 4905, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_44 :
    pcp078_odBoxOk 2
      ⟨4905, 5033, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_45 :
    pcp078_odBoxOk 2
      ⟨5033, 5161, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_46 :
    pcp078_odBoxOk 2
      ⟨5161, 5289, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_47 :
    pcp078_odBoxOk 2
      ⟨5289, 5417, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_48 :
    pcp078_odBoxOk 2
      ⟨5417, 5545, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_49 :
    pcp078_odBoxOk 2
      ⟨5545, 5673, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_50 :
    pcp078_odBoxOk 2
      ⟨5673, 5801, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_51 :
    pcp078_odBoxOk 2
      ⟨5801, 5929, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_52 :
    pcp078_odBoxOk 2
      ⟨5929, 6057, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_53 :
    pcp078_odBoxOk 2
      ⟨6057, 6185, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_54 :
    pcp078_odBoxOk 2
      ⟨6185, 6313, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_55 :
    pcp078_odBoxOk 2
      ⟨6313, 6441, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_56 :
    pcp078_odBoxOk 2
      ⟨6441, 6569, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_57 :
    pcp078_odBoxOk 2
      ⟨6569, 6825, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_58 :
    pcp078_odBoxOk 2
      ⟨6825, 7081, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_59 :
    pcp078_odBoxOk 2
      ⟨7081, 7337, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_60 :
    pcp078_odBoxOk 2
      ⟨7337, 7593, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_61 :
    pcp078_odBoxOk 2
      ⟨7593, 7849, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_62 :
    pcp078_odBoxOk 2
      ⟨7849, 8105, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_63 :
    pcp078_odBoxOk 2
      ⟨8105, 8361, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_64 :
    pcp078_odBoxOk 2
      ⟨8361, 8617, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_65 :
    pcp078_odBoxOk 2
      ⟨8617, 8873, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_66 :
    pcp078_odBoxOk 2
      ⟨8873, 9129, 512, 31, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_67 :
    pcp078_odBoxOk 2
      ⟨9129, 9641, 512, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_68 :
    pcp078_odBoxOk 2
      ⟨9641, 10153, 512, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_69 :
    pcp078_odBoxOk 2
      ⟨10153, 10665, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_70 :
    pcp078_odBoxOk 2
      ⟨10665, 11177, 512, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_71 :
    pcp078_odBoxOk 2
      ⟨11177, 11689, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_72 :
    pcp078_odBoxOk 2
      ⟨11689, 12201, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_73 :
    pcp078_odBoxOk 2
      ⟨12201, 12713, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_74 :
    pcp078_odBoxOk 2
      ⟨12713, 13225, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_75 :
    pcp078_odBoxOk 2
      ⟨13225, 13737, 512, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_76 :
    pcp078_odBoxOk 2
      ⟨13737, 14761, 512, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_77 :
    pcp078_odBoxOk 2
      ⟨14761, 15785, 512, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_78 :
    pcp078_odBoxOk 2
      ⟨15785, 16809, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_79 :
    pcp078_odBoxOk 2
      ⟨16809, 17833, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_80 :
    pcp078_odBoxOk 2
      ⟨17833, 18857, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_81 :
    pcp078_odBoxOk 2
      ⟨18857, 19881, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_82 :
    pcp078_odBoxOk 2
      ⟨19881, 20905, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_83 :
    pcp078_odBoxOk 2
      ⟨20905, 21929, 512, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_84 :
    pcp078_odBoxOk 2
      ⟨21929, 22953, 512, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od2_s1_85 :
    pcp078_odBoxOk 2
      ⟨22953, 24576, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp078_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨2507, 2509, 512, 50, 14, 1, false⟩, ⟨2509, 2513, 512, 44, 13, 1, false⟩,
   ⟨2513, 2521, 512, 44, 13, 1, false⟩, ⟨2521, 2537, 512, 44, 13, 1, false⟩,
   ⟨2537, 2553, 512, 44, 11, 1, false⟩, ⟨2553, 2569, 512, 44, 11, 1, false⟩,
   ⟨2569, 2601, 512, 43, 14, 1, false⟩, ⟨2601, 2633, 512, 43, 11, 1, false⟩,
   ⟨2633, 2665, 512, 43, 10, 1, false⟩, ⟨2665, 2697, 512, 43, 10, 1, false⟩,
   ⟨2697, 2729, 512, 43, 9, 1, false⟩, ⟨2729, 2761, 512, 43, 9, 1, false⟩,
   ⟨2761, 2793, 512, 43, 9, 1, false⟩, ⟨2793, 2825, 512, 43, 9, 1, false⟩,
   ⟨2825, 2857, 512, 43, 9, 1, false⟩, ⟨2857, 2921, 512, 43, 11, 1, false⟩,
   ⟨2921, 2985, 512, 43, 10, 1, false⟩, ⟨2985, 3049, 512, 43, 9, 1, false⟩,
   ⟨3049, 3113, 512, 43, 9, 1, false⟩, ⟨3113, 3177, 512, 42, 9, 1, false⟩,
   ⟨3177, 3241, 512, 42, 8, 1, false⟩, ⟨3241, 3305, 512, 42, 8, 1, false⟩,
   ⟨3305, 3369, 512, 42, 8, 1, false⟩, ⟨3369, 3433, 512, 42, 8, 1, false⟩,
   ⟨3433, 3497, 512, 42, 7, 1, false⟩, ⟨3497, 3561, 512, 42, 7, 1, false⟩,
   ⟨3561, 3625, 512, 42, 7, 1, false⟩, ⟨3625, 3689, 512, 41, 7, 1, false⟩,
   ⟨3689, 3753, 512, 41, 7, 1, false⟩, ⟨3753, 3817, 512, 41, 7, 1, false⟩,
   ⟨3817, 3881, 512, 41, 7, 1, false⟩, ⟨3881, 3945, 512, 41, 7, 1, false⟩,
   ⟨3945, 4009, 512, 41, 7, 1, false⟩, ⟨4009, 4073, 512, 41, 7, 1, false⟩,
   ⟨4073, 4137, 512, 41, 7, 1, false⟩, ⟨4137, 4201, 512, 40, 7, 1, false⟩,
   ⟨4201, 4265, 512, 40, 7, 1, false⟩, ⟨4265, 4329, 512, 40, 7, 1, false⟩,
   ⟨4329, 4393, 512, 40, 7, 1, false⟩, ⟨4393, 4457, 512, 40, 7, 1, false⟩,
   ⟨4457, 4521, 512, 40, 6, 1, false⟩, ⟨4521, 4649, 512, 40, 10, 1, false⟩,
   ⟨4649, 4777, 512, 39, 9, 1, false⟩, ⟨4777, 4905, 512, 39, 8, 1, false⟩,
   ⟨4905, 5033, 512, 39, 8, 1, false⟩, ⟨5033, 5161, 512, 39, 7, 1, false⟩,
   ⟨5161, 5289, 512, 38, 7, 1, false⟩, ⟨5289, 5417, 512, 38, 7, 1, false⟩,
   ⟨5417, 5545, 512, 38, 7, 1, false⟩, ⟨5545, 5673, 512, 38, 6, 1, false⟩,
   ⟨5673, 5801, 512, 37, 6, 1, false⟩, ⟨5801, 5929, 512, 37, 6, 1, false⟩,
   ⟨5929, 6057, 512, 37, 6, 1, false⟩, ⟨6057, 6185, 512, 37, 5, 1, false⟩,
   ⟨6185, 6313, 512, 36, 5, 1, false⟩, ⟨6313, 6441, 512, 36, 5, 1, false⟩,
   ⟨6441, 6569, 512, 36, 5, 1, false⟩, ⟨6569, 6825, 512, 36, 8, 1, false⟩,
   ⟨6825, 7081, 512, 35, 7, 1, false⟩, ⟨7081, 7337, 512, 35, 6, 1, false⟩]
def pcp078_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨7337, 7593, 512, 34, 5, 1, false⟩, ⟨7593, 7849, 512, 34, 5, 1, false⟩,
   ⟨7849, 8105, 512, 33, 5, 1, false⟩, ⟨8105, 8361, 512, 33, 5, 1, false⟩,
   ⟨8361, 8617, 512, 32, 5, 1, false⟩, ⟨8617, 8873, 512, 32, 5, 1, false⟩,
   ⟨8873, 9129, 512, 31, 4, 1, false⟩, ⟨9129, 9641, 512, 31, 7, 1, false⟩,
   ⟨9641, 10153, 512, 30, 6, 1, false⟩, ⟨10153, 10665, 512, 29, 5, 1, false⟩,
   ⟨10665, 11177, 512, 28, 6, 0, false⟩, ⟨11177, 11689, 512, 27, 5, 0, false⟩,
   ⟨11689, 12201, 512, 26, 5, 0, false⟩, ⟨12201, 12713, 512, 25, 5, 0, false⟩,
   ⟨12713, 13225, 512, 24, 4, 0, false⟩, ⟨13225, 13737, 512, 23, 4, 0, false⟩,
   ⟨13737, 14761, 512, 22, 6, 1, false⟩, ⟨14761, 15785, 512, 20, 6, 0, false⟩,
   ⟨15785, 16809, 512, 18, 5, 0, false⟩, ⟨16809, 17833, 512, 16, 5, 0, false⟩,
   ⟨17833, 18857, 512, 14, 5, 0, false⟩, ⟨18857, 19881, 512, 12, 4, 0, false⟩,
   ⟨19881, 20905, 512, 10, 4, 0, false⟩, ⟨20905, 21929, 512, 8, 4, 0, false⟩,
   ⟨21929, 22953, 512, 6, 4, 0, false⟩, ⟨22953, 24576, 512, 4, 4, 0, false⟩]
def pcp078_od2_s1_boxes : List OddFastBox :=
  pcp078_od2_s1_boxes_c0 ++ pcp078_od2_s1_boxes_c1
private theorem pcp078_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp078_pPos pcp078_pNeg pcp078_pPosCol pcp078_pNegCol
      1021 1024 2575 2595 2000 2 48 1 24576 512
      7337 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp078_pPos pcp078_pNeg pcp078_pPosCol pcp078_pNegCol
      1021 1024 2575 2595 2000 2 48 1 24576 512
      2507 512 (pcp078_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_59 <|
  hr
private theorem pcp078_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp078_pPos pcp078_pNeg pcp078_pPosCol pcp078_pNegCol
      1021 1024 2575 2595 2000 2 48 1 24576 512
      7337 512 pcp078_od2_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od2_s1_85 <|
  checkOddSegFast_nil (by decide)
theorem pcp078_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp078_pPos pcp078_pNeg pcp078_pPosCol pcp078_pNegCol
      1021 1024 2575 2595 2000 2 48 1 24576 512
      2507 512 pcp078_od2_s1_boxes = true :=
  pcp078_od2_s1_ok_s0 <|
  pcp078_od2_s1_ok_last

theorem pcp078_od2_s1 :
    OnRect 1021 1024 2575 2595 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp078_alpha 48 1 2
        2507 512 24576 512) :=
  pcp078_oddSeg 2 2507 512 (by decide) 24576 512 (by decide)
    pcp078_od2_s1_boxes rfl pcp078_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
