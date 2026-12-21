/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP116Core

/-!
# Parent Odd Continuum Chunk 4 for `[509/1000,1021/2000]x[501/400,101/80]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp116_od4_s0_0 :
    pcp116_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp116_od4_s0_1 :
    pcp116_odBoxOk 4
      ⟨41, 42, 8, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp116_od4_s0_2 :
    pcp116_odBoxOk 4
      ⟨42, 43, 8, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp116_od4_s0_3 :
    pcp116_odBoxOk 4
      ⟨43, 44, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp116_od4_s0_4 :
    pcp116_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s0_5 :
    pcp116_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s0_6 :
    pcp116_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s0_7 :
    pcp116_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s0_8 :
    pcp116_odBoxOk 4
      ⟨92, 93, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s0_9 :
    pcp116_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s0_10 :
    pcp116_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s0_11 :
    pcp116_odBoxOk 4
      ⟨188, 189, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s0_12 :
    pcp116_odBoxOk 4
      ⟨378, 379, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s0_13 :
    pcp116_odBoxOk 4
      ⟨379, 380, 64, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s0_14 :
    pcp116_odBoxOk 4
      ⟨3040, 3041, 512, 49, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s0_15 :
    pcp116_odBoxOk 4
      ⟨6082, 6083, 1024, 49, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s0_16 :
    pcp116_odBoxOk 4
      ⟨6083, 6084, 1024, 49, 17, 2, false⟩ = true := by
  decide +kernel
def pcp116_od4_s0_boxes : List OddFastBox :=
  [⟨40, 41, 8, 43, 11, 1, true⟩, ⟨41, 42, 8, 43, 9, 1, true⟩, ⟨42, 43, 8, 43, 9, 1, true⟩,
   ⟨43, 44, 8, 43, 10, 1, true⟩, ⟨88, 89, 16, 43, 9, 1, false⟩, ⟨89, 90, 16, 43, 9, 1, false⟩,
   ⟨90, 91, 16, 43, 10, 1, false⟩, ⟨91, 92, 16, 43, 10, 1, false⟩, ⟨92, 93, 16, 43, 12, 1, false⟩,
   ⟨186, 187, 32, 43, 10, 1, false⟩, ⟨187, 188, 32, 43, 11, 1, false⟩,
   ⟨188, 189, 32, 43, 12, 1, false⟩, ⟨378, 379, 64, 43, 12, 1, false⟩,
   ⟨379, 380, 64, 43, 15, 1, false⟩, ⟨3040, 3041, 512, 49, 14, 1, false⟩,
   ⟨6082, 6083, 1024, 49, 15, 1, false⟩, ⟨6083, 6084, 1024, 49, 17, 2, false⟩]
theorem pcp116_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp116_pPos pcp116_pNeg pcp116_pPosCol pcp116_pNegCol
      1018 1021 2505 2525 2000 4 48 1 6084 1024 40 8 pcp116_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp116_od4_s0 :
    OnRect 1018 1021 2505 2525 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp116_alpha 48 1 4
        40 8 6084 1024) :=
  pcp116_oddSeg 4 40 8 (by decide) 6084 1024 (by decide)
    pcp116_od4_s0_boxes rfl pcp116_od4_s0_ok

theorem pcp116_od4_s1_0 :
    pcp116_odBoxOk 4
      ⟨3146, 3147, 512, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_1 :
    pcp116_odBoxOk 4
      ⟨3147, 3149, 512, 48, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_2 :
    pcp116_odBoxOk 4
      ⟨3149, 3153, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_3 :
    pcp116_odBoxOk 4
      ⟨3153, 3161, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_4 :
    pcp116_odBoxOk 4
      ⟨3161, 3177, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_5 :
    pcp116_odBoxOk 4
      ⟨3177, 3193, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_6 :
    pcp116_odBoxOk 4
      ⟨3193, 3209, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_7 :
    pcp116_odBoxOk 4
      ⟨3209, 3241, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_8 :
    pcp116_odBoxOk 4
      ⟨3241, 3273, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_9 :
    pcp116_odBoxOk 4
      ⟨3273, 3305, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_10 :
    pcp116_odBoxOk 4
      ⟨3305, 3337, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_11 :
    pcp116_odBoxOk 4
      ⟨3337, 3369, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_12 :
    pcp116_odBoxOk 4
      ⟨3369, 3433, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_13 :
    pcp116_odBoxOk 4
      ⟨3433, 3497, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_14 :
    pcp116_odBoxOk 4
      ⟨3497, 3561, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_15 :
    pcp116_odBoxOk 4
      ⟨3561, 3625, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_16 :
    pcp116_odBoxOk 4
      ⟨3625, 3689, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_17 :
    pcp116_odBoxOk 4
      ⟨3689, 3753, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_18 :
    pcp116_odBoxOk 4
      ⟨3753, 3817, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_19 :
    pcp116_odBoxOk 4
      ⟨3817, 3881, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_20 :
    pcp116_odBoxOk 4
      ⟨3881, 3945, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_21 :
    pcp116_odBoxOk 4
      ⟨3945, 4009, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_22 :
    pcp116_odBoxOk 4
      ⟨4009, 4073, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_23 :
    pcp116_odBoxOk 4
      ⟨4073, 4137, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_24 :
    pcp116_odBoxOk 4
      ⟨4137, 4265, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_25 :
    pcp116_odBoxOk 4
      ⟨4265, 4393, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_26 :
    pcp116_odBoxOk 4
      ⟨4393, 4521, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_27 :
    pcp116_odBoxOk 4
      ⟨4521, 4649, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_28 :
    pcp116_odBoxOk 4
      ⟨4649, 4777, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_29 :
    pcp116_odBoxOk 4
      ⟨4777, 4905, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_30 :
    pcp116_odBoxOk 4
      ⟨4905, 5033, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_31 :
    pcp116_odBoxOk 4
      ⟨5033, 5161, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_32 :
    pcp116_odBoxOk 4
      ⟨5161, 5289, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_33 :
    pcp116_odBoxOk 4
      ⟨5289, 5417, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_34 :
    pcp116_odBoxOk 4
      ⟨5417, 5545, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_35 :
    pcp116_odBoxOk 4
      ⟨5545, 5673, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_36 :
    pcp116_odBoxOk 4
      ⟨5673, 5801, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_37 :
    pcp116_odBoxOk 4
      ⟨5801, 5929, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_38 :
    pcp116_odBoxOk 4
      ⟨5929, 6057, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_39 :
    pcp116_odBoxOk 4
      ⟨6057, 6185, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_40 :
    pcp116_odBoxOk 4
      ⟨6185, 6313, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_41 :
    pcp116_odBoxOk 4
      ⟨6313, 6441, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_42 :
    pcp116_odBoxOk 4
      ⟨6441, 6569, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_43 :
    pcp116_odBoxOk 4
      ⟨6569, 6697, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_44 :
    pcp116_odBoxOk 4
      ⟨6697, 6825, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_45 :
    pcp116_odBoxOk 4
      ⟨6825, 7081, 512, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_46 :
    pcp116_odBoxOk 4
      ⟨7081, 7337, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_47 :
    pcp116_odBoxOk 4
      ⟨7337, 7593, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_48 :
    pcp116_odBoxOk 4
      ⟨7593, 7849, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_49 :
    pcp116_odBoxOk 4
      ⟨7849, 8105, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_50 :
    pcp116_odBoxOk 4
      ⟨8105, 8361, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_51 :
    pcp116_odBoxOk 4
      ⟨8361, 8617, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_52 :
    pcp116_odBoxOk 4
      ⟨8617, 8873, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_53 :
    pcp116_odBoxOk 4
      ⟨8873, 9129, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_54 :
    pcp116_odBoxOk 4
      ⟨9129, 9385, 512, 31, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_55 :
    pcp116_odBoxOk 4
      ⟨9385, 9897, 512, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_56 :
    pcp116_odBoxOk 4
      ⟨9897, 10409, 512, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_57 :
    pcp116_odBoxOk 4
      ⟨10409, 10921, 512, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_58 :
    pcp116_odBoxOk 4
      ⟨10921, 11433, 512, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_59 :
    pcp116_odBoxOk 4
      ⟨11433, 11945, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_60 :
    pcp116_odBoxOk 4
      ⟨11945, 12457, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_61 :
    pcp116_odBoxOk 4
      ⟨12457, 12969, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_62 :
    pcp116_odBoxOk 4
      ⟨12969, 13481, 512, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_63 :
    pcp116_odBoxOk 4
      ⟨13481, 13993, 512, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_64 :
    pcp116_odBoxOk 4
      ⟨13993, 15017, 512, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_65 :
    pcp116_odBoxOk 4
      ⟨15017, 16041, 512, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_66 :
    pcp116_odBoxOk 4
      ⟨16041, 17065, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_67 :
    pcp116_odBoxOk 4
      ⟨17065, 18089, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_68 :
    pcp116_odBoxOk 4
      ⟨18089, 19113, 512, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_69 :
    pcp116_odBoxOk 4
      ⟨19113, 20137, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_70 :
    pcp116_odBoxOk 4
      ⟨20137, 21161, 512, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_71 :
    pcp116_odBoxOk 4
      ⟨21161, 22185, 512, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_72 :
    pcp116_odBoxOk 4
      ⟨22185, 23209, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od4_s1_73 :
    pcp116_odBoxOk 4
      ⟨23209, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp116_od4_s1_boxes : List OddFastBox :=
  [⟨3146, 3147, 512, 48, 13, 1, false⟩, ⟨3147, 3149, 512, 48, 12, 1, false⟩,
   ⟨3149, 3153, 512, 42, 12, 1, false⟩, ⟨3153, 3161, 512, 42, 12, 1, false⟩,
   ⟨3161, 3177, 512, 42, 12, 1, false⟩, ⟨3177, 3193, 512, 42, 10, 1, false⟩,
   ⟨3193, 3209, 512, 42, 10, 1, false⟩, ⟨3209, 3241, 512, 42, 11, 1, false⟩,
   ⟨3241, 3273, 512, 42, 10, 1, false⟩, ⟨3273, 3305, 512, 42, 9, 1, false⟩,
   ⟨3305, 3337, 512, 42, 9, 1, false⟩, ⟨3337, 3369, 512, 42, 8, 1, false⟩,
   ⟨3369, 3433, 512, 42, 11, 1, false⟩, ⟨3433, 3497, 512, 42, 9, 1, false⟩,
   ⟨3497, 3561, 512, 42, 8, 1, false⟩, ⟨3561, 3625, 512, 42, 8, 1, false⟩,
   ⟨3625, 3689, 512, 41, 7, 1, false⟩, ⟨3689, 3753, 512, 41, 7, 1, false⟩,
   ⟨3753, 3817, 512, 41, 7, 1, false⟩, ⟨3817, 3881, 512, 41, 7, 1, false⟩,
   ⟨3881, 3945, 512, 41, 7, 1, false⟩, ⟨3945, 4009, 512, 41, 7, 1, false⟩,
   ⟨4009, 4073, 512, 41, 7, 1, false⟩, ⟨4073, 4137, 512, 41, 7, 1, false⟩,
   ⟨4137, 4265, 512, 40, 9, 1, false⟩, ⟨4265, 4393, 512, 40, 8, 1, false⟩,
   ⟨4393, 4521, 512, 40, 8, 1, false⟩, ⟨4521, 4649, 512, 40, 7, 1, false⟩,
   ⟨4649, 4777, 512, 39, 7, 1, false⟩, ⟨4777, 4905, 512, 39, 7, 1, false⟩,
   ⟨4905, 5033, 512, 39, 7, 1, false⟩, ⟨5033, 5161, 512, 39, 7, 1, false⟩,
   ⟨5161, 5289, 512, 38, 7, 1, false⟩, ⟨5289, 5417, 512, 38, 7, 1, false⟩,
   ⟨5417, 5545, 512, 38, 7, 1, false⟩, ⟨5545, 5673, 512, 38, 6, 1, false⟩,
   ⟨5673, 5801, 512, 37, 6, 1, false⟩, ⟨5801, 5929, 512, 37, 6, 1, false⟩,
   ⟨5929, 6057, 512, 37, 6, 1, false⟩, ⟨6057, 6185, 512, 37, 6, 1, false⟩,
   ⟨6185, 6313, 512, 36, 6, 1, false⟩, ⟨6313, 6441, 512, 36, 5, 1, false⟩,
   ⟨6441, 6569, 512, 36, 5, 1, false⟩, ⟨6569, 6697, 512, 36, 5, 1, false⟩,
   ⟨6697, 6825, 512, 35, 5, 1, false⟩, ⟨6825, 7081, 512, 35, 8, 1, false⟩,
   ⟨7081, 7337, 512, 35, 7, 1, false⟩, ⟨7337, 7593, 512, 34, 6, 1, false⟩,
   ⟨7593, 7849, 512, 34, 6, 1, false⟩, ⟨7849, 8105, 512, 33, 5, 1, false⟩,
   ⟨8105, 8361, 512, 33, 5, 1, false⟩, ⟨8361, 8617, 512, 32, 5, 1, false⟩,
   ⟨8617, 8873, 512, 32, 5, 1, false⟩, ⟨8873, 9129, 512, 31, 5, 1, false⟩,
   ⟨9129, 9385, 512, 31, 4, 1, false⟩, ⟨9385, 9897, 512, 30, 7, 1, false⟩,
   ⟨9897, 10409, 512, 29, 6, 1, false⟩, ⟨10409, 10921, 512, 28, 5, 1, false⟩,
   ⟨10921, 11433, 512, 27, 6, 0, false⟩, ⟨11433, 11945, 512, 26, 5, 0, false⟩,
   ⟨11945, 12457, 512, 25, 5, 0, false⟩, ⟨12457, 12969, 512, 24, 5, 0, false⟩,
   ⟨12969, 13481, 512, 23, 4, 0, false⟩, ⟨13481, 13993, 512, 22, 4, 0, false⟩,
   ⟨13993, 15017, 512, 21, 6, 1, false⟩, ⟨15017, 16041, 512, 19, 6, 0, false⟩,
   ⟨16041, 17065, 512, 17, 5, 0, false⟩, ⟨17065, 18089, 512, 15, 5, 0, false⟩,
   ⟨18089, 19113, 512, 13, 5, 0, false⟩, ⟨19113, 20137, 512, 11, 4, 0, false⟩,
   ⟨20137, 21161, 512, 9, 4, 0, false⟩, ⟨21161, 22185, 512, 7, 4, 0, false⟩,
   ⟨22185, 23209, 512, 5, 4, 0, false⟩, ⟨23209, 24576, 512, 3, 3, 0, false⟩]
theorem pcp116_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp116_pPos pcp116_pNeg pcp116_pPosCol pcp116_pNegCol
      1018 1021 2505 2525 2000 4 48 1 24576 512 3146 512 pcp116_od4_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od4_s1_73 <|
  checkOddSegFast_nil (by decide)

theorem pcp116_od4_s1 :
    OnRect 1018 1021 2505 2525 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp116_alpha 48 1 4
        3146 512 24576 512) :=
  pcp116_oddSeg 4 3146 512 (by decide) 24576 512 (by decide)
    pcp116_od4_s1_boxes rfl pcp116_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
