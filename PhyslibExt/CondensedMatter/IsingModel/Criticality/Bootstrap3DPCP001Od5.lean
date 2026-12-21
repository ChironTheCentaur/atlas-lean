/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP001Core

/-!
# Parent Odd Continuum Chunk 5 for `[103/200,517/1000]x[32/25,129/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp001_od5_s0_0 :
    pcp001_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od5_s0_1 :
    pcp001_odBoxOk 5
      ⟨97, 98, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od5_s0_2 :
    pcp001_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od5_s0_3 :
    pcp001_odBoxOk 5
      ⟨197, 198, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od5_s0_4 :
    pcp001_odBoxOk 5
      ⟨198, 199, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od5_s0_5 :
    pcp001_odBoxOk 5
      ⟨398, 399, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od5_s0_6 :
    pcp001_odBoxOk 5
      ⟨1596, 1597, 256, 48, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od5_s0_7 :
    pcp001_odBoxOk 5
      ⟨3194, 3195, 512, 48, 15, 4, true⟩ = true := by
  decide +kernel
def pcp001_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 10, 1, true⟩, ⟨97, 98, 16, 42, 12, 1, true⟩, ⟨196, 197, 32, 42, 10, 1, true⟩,
   ⟨197, 198, 32, 42, 11, 1, true⟩, ⟨198, 199, 32, 42, 13, 1, true⟩,
   ⟨398, 399, 64, 42, 14, 1, true⟩, ⟨1596, 1597, 256, 48, 15, 1, true⟩,
   ⟨3194, 3195, 512, 48, 15, 4, true⟩]
theorem pcp001_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp001_pPos pcp001_pNeg pcp001_pPosCol pcp001_pNegCol
      515 517 1280 1290 1000 5 48 1 3195 512 96 16 pcp001_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp001_od5_s0 :
    OnRect 515 517 1280 1290 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp001_alpha 48 1 5
        96 16 3195 512) :=
  pcp001_oddSeg 5 96 16 (by decide) 3195 512 (by decide)
    pcp001_od5_s0_boxes rfl pcp001_od5_s0_ok

theorem pcp001_od5_s1_0 :
    pcp001_odBoxOk 5
      ⟨3795, 3797, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_1 :
    pcp001_odBoxOk 5
      ⟨3797, 3801, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_2 :
    pcp001_odBoxOk 5
      ⟨3801, 3809, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_3 :
    pcp001_odBoxOk 5
      ⟨3809, 3817, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_4 :
    pcp001_odBoxOk 5
      ⟨3817, 3833, 512, 41, 13, 2, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_5 :
    pcp001_odBoxOk 5
      ⟨3833, 3849, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_6 :
    pcp001_odBoxOk 5
      ⟨3849, 3865, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_7 :
    pcp001_odBoxOk 5
      ⟨3865, 3881, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_8 :
    pcp001_odBoxOk 5
      ⟨3881, 3897, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_9 :
    pcp001_odBoxOk 5
      ⟨3897, 3913, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_10 :
    pcp001_odBoxOk 5
      ⟨3913, 3929, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_11 :
    pcp001_odBoxOk 5
      ⟨3929, 3945, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_12 :
    pcp001_odBoxOk 5
      ⟨3945, 3977, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_13 :
    pcp001_odBoxOk 5
      ⟨3977, 4009, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_14 :
    pcp001_odBoxOk 5
      ⟨4009, 4041, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_15 :
    pcp001_odBoxOk 5
      ⟨4041, 4073, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_16 :
    pcp001_odBoxOk 5
      ⟨4073, 4105, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_17 :
    pcp001_odBoxOk 5
      ⟨4105, 4137, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_18 :
    pcp001_odBoxOk 5
      ⟨4137, 4169, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_19 :
    pcp001_odBoxOk 5
      ⟨4169, 4201, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_20 :
    pcp001_odBoxOk 5
      ⟨4201, 4233, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_21 :
    pcp001_odBoxOk 5
      ⟨4233, 4265, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_22 :
    pcp001_odBoxOk 5
      ⟨4265, 4297, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_23 :
    pcp001_odBoxOk 5
      ⟨4297, 4329, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_24 :
    pcp001_odBoxOk 5
      ⟨4329, 4361, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_25 :
    pcp001_odBoxOk 5
      ⟨4361, 4393, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_26 :
    pcp001_odBoxOk 5
      ⟨4393, 4457, 512, 40, 19, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_27 :
    pcp001_odBoxOk 5
      ⟨4457, 4521, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_28 :
    pcp001_odBoxOk 5
      ⟨4521, 4585, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_29 :
    pcp001_odBoxOk 5
      ⟨4585, 4649, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_30 :
    pcp001_odBoxOk 5
      ⟨4649, 4713, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_31 :
    pcp001_odBoxOk 5
      ⟨4713, 4777, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_32 :
    pcp001_odBoxOk 5
      ⟨4777, 4841, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_33 :
    pcp001_odBoxOk 5
      ⟨4841, 4905, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_34 :
    pcp001_odBoxOk 5
      ⟨4905, 4969, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_35 :
    pcp001_odBoxOk 5
      ⟨4969, 5033, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_36 :
    pcp001_odBoxOk 5
      ⟨5033, 5097, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_37 :
    pcp001_odBoxOk 5
      ⟨5097, 5161, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_38 :
    pcp001_odBoxOk 5
      ⟨5161, 5225, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_39 :
    pcp001_odBoxOk 5
      ⟨5225, 5289, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_40 :
    pcp001_odBoxOk 5
      ⟨5289, 5353, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_41 :
    pcp001_odBoxOk 5
      ⟨5353, 5417, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_42 :
    pcp001_odBoxOk 5
      ⟨5417, 5545, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_43 :
    pcp001_odBoxOk 5
      ⟨5545, 5673, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_44 :
    pcp001_odBoxOk 5
      ⟨5673, 5801, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_45 :
    pcp001_odBoxOk 5
      ⟨5801, 5929, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_46 :
    pcp001_odBoxOk 5
      ⟨5929, 6057, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_47 :
    pcp001_odBoxOk 5
      ⟨6057, 6185, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_48 :
    pcp001_odBoxOk 5
      ⟨6185, 6313, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_49 :
    pcp001_odBoxOk 5
      ⟨6313, 6441, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_50 :
    pcp001_odBoxOk 5
      ⟨6441, 6569, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_51 :
    pcp001_odBoxOk 5
      ⟨6569, 6697, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_52 :
    pcp001_odBoxOk 5
      ⟨6697, 6825, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_53 :
    pcp001_odBoxOk 5
      ⟨6825, 6953, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_54 :
    pcp001_odBoxOk 5
      ⟨6953, 7081, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_55 :
    pcp001_odBoxOk 5
      ⟨7081, 7337, 512, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_56 :
    pcp001_odBoxOk 5
      ⟨7337, 7593, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_57 :
    pcp001_odBoxOk 5
      ⟨7593, 7849, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_58 :
    pcp001_odBoxOk 5
      ⟨7849, 8105, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_59 :
    pcp001_odBoxOk 5
      ⟨8105, 8361, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_60 :
    pcp001_odBoxOk 5
      ⟨8361, 8617, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_61 :
    pcp001_odBoxOk 5
      ⟨8617, 8873, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_62 :
    pcp001_odBoxOk 5
      ⟨8873, 9129, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_63 :
    pcp001_odBoxOk 5
      ⟨9129, 9385, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_64 :
    pcp001_odBoxOk 5
      ⟨9385, 9641, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_65 :
    pcp001_odBoxOk 5
      ⟨9641, 10153, 512, 30, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_66 :
    pcp001_odBoxOk 5
      ⟨10153, 10665, 512, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_67 :
    pcp001_odBoxOk 5
      ⟨10665, 11177, 512, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_68 :
    pcp001_odBoxOk 5
      ⟨11177, 11689, 512, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_69 :
    pcp001_odBoxOk 5
      ⟨11689, 12201, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_70 :
    pcp001_odBoxOk 5
      ⟨12201, 12713, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_71 :
    pcp001_odBoxOk 5
      ⟨12713, 13225, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_72 :
    pcp001_odBoxOk 5
      ⟨13225, 13737, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_73 :
    pcp001_odBoxOk 5
      ⟨13737, 14249, 512, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_74 :
    pcp001_odBoxOk 5
      ⟨14249, 14761, 512, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_75 :
    pcp001_odBoxOk 5
      ⟨14761, 15785, 512, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_76 :
    pcp001_odBoxOk 5
      ⟨15785, 16809, 512, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_77 :
    pcp001_odBoxOk 5
      ⟨16809, 17833, 512, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_78 :
    pcp001_odBoxOk 5
      ⟨17833, 18857, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_79 :
    pcp001_odBoxOk 5
      ⟨18857, 19881, 512, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_80 :
    pcp001_odBoxOk 5
      ⟨19881, 20905, 512, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_81 :
    pcp001_odBoxOk 5
      ⟨20905, 21929, 512, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_82 :
    pcp001_odBoxOk 5
      ⟨21929, 22953, 512, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od5_s1_83 :
    pcp001_odBoxOk 5
      ⟨22953, 24576, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp001_od5_s1_boxes_c0 : List OddFastBox :=
  [⟨3795, 3797, 512, 47, 13, 1, false⟩, ⟨3797, 3801, 512, 41, 12, 1, false⟩,
   ⟨3801, 3809, 512, 41, 12, 1, false⟩, ⟨3809, 3817, 512, 41, 11, 1, false⟩,
   ⟨3817, 3833, 512, 41, 13, 2, false⟩, ⟨3833, 3849, 512, 41, 11, 1, false⟩,
   ⟨3849, 3865, 512, 41, 11, 1, false⟩, ⟨3865, 3881, 512, 41, 10, 1, false⟩,
   ⟨3881, 3897, 512, 41, 10, 1, false⟩, ⟨3897, 3913, 512, 41, 10, 1, false⟩,
   ⟨3913, 3929, 512, 41, 10, 1, false⟩, ⟨3929, 3945, 512, 41, 9, 1, false⟩,
   ⟨3945, 3977, 512, 41, 13, 1, false⟩, ⟨3977, 4009, 512, 41, 11, 1, false⟩,
   ⟨4009, 4041, 512, 41, 10, 1, false⟩, ⟨4041, 4073, 512, 41, 10, 1, false⟩,
   ⟨4073, 4105, 512, 41, 9, 1, false⟩, ⟨4105, 4137, 512, 40, 9, 1, false⟩,
   ⟨4137, 4169, 512, 40, 9, 1, false⟩, ⟨4169, 4201, 512, 40, 8, 1, false⟩,
   ⟨4201, 4233, 512, 40, 8, 1, false⟩, ⟨4233, 4265, 512, 40, 8, 1, false⟩,
   ⟨4265, 4297, 512, 40, 8, 1, false⟩, ⟨4297, 4329, 512, 40, 8, 1, false⟩,
   ⟨4329, 4361, 512, 40, 8, 1, false⟩, ⟨4361, 4393, 512, 40, 8, 1, false⟩,
   ⟨4393, 4457, 512, 40, 19, 1, false⟩, ⟨4457, 4521, 512, 40, 9, 1, false⟩,
   ⟨4521, 4585, 512, 40, 9, 1, false⟩, ⟨4585, 4649, 512, 40, 8, 1, false⟩,
   ⟨4649, 4713, 512, 39, 8, 1, false⟩, ⟨4713, 4777, 512, 39, 8, 1, false⟩,
   ⟨4777, 4841, 512, 39, 8, 1, false⟩, ⟨4841, 4905, 512, 39, 7, 1, false⟩,
   ⟨4905, 4969, 512, 39, 7, 1, false⟩, ⟨4969, 5033, 512, 39, 7, 1, false⟩,
   ⟨5033, 5097, 512, 39, 7, 1, false⟩, ⟨5097, 5161, 512, 39, 7, 1, false⟩,
   ⟨5161, 5225, 512, 38, 7, 1, false⟩, ⟨5225, 5289, 512, 38, 6, 1, false⟩,
   ⟨5289, 5353, 512, 38, 6, 1, false⟩, ⟨5353, 5417, 512, 38, 6, 1, false⟩,
   ⟨5417, 5545, 512, 38, 10, 1, false⟩, ⟨5545, 5673, 512, 38, 8, 1, false⟩,
   ⟨5673, 5801, 512, 37, 7, 1, false⟩, ⟨5801, 5929, 512, 37, 7, 1, false⟩,
   ⟨5929, 6057, 512, 37, 7, 1, false⟩, ⟨6057, 6185, 512, 37, 6, 1, false⟩,
   ⟨6185, 6313, 512, 36, 6, 1, false⟩, ⟨6313, 6441, 512, 36, 6, 1, false⟩,
   ⟨6441, 6569, 512, 36, 6, 1, false⟩, ⟨6569, 6697, 512, 36, 6, 1, false⟩,
   ⟨6697, 6825, 512, 35, 6, 1, false⟩, ⟨6825, 6953, 512, 35, 5, 1, false⟩,
   ⟨6953, 7081, 512, 35, 5, 1, false⟩, ⟨7081, 7337, 512, 35, 8, 1, false⟩,
   ⟨7337, 7593, 512, 34, 6, 1, false⟩, ⟨7593, 7849, 512, 34, 6, 1, false⟩,
   ⟨7849, 8105, 512, 33, 6, 1, false⟩, ⟨8105, 8361, 512, 33, 6, 1, false⟩]
def pcp001_od5_s1_boxes_c1 : List OddFastBox :=
  [⟨8361, 8617, 512, 32, 5, 1, false⟩, ⟨8617, 8873, 512, 32, 5, 1, false⟩,
   ⟨8873, 9129, 512, 31, 5, 1, false⟩, ⟨9129, 9385, 512, 31, 5, 1, false⟩,
   ⟨9385, 9641, 512, 30, 5, 1, false⟩, ⟨9641, 10153, 512, 30, 8, 1, false⟩,
   ⟨10153, 10665, 512, 29, 6, 1, false⟩, ⟨10665, 11177, 512, 28, 6, 1, false⟩,
   ⟨11177, 11689, 512, 27, 6, 0, false⟩, ⟨11689, 12201, 512, 26, 6, 0, false⟩,
   ⟨12201, 12713, 512, 25, 5, 0, false⟩, ⟨12713, 13225, 512, 24, 5, 0, false⟩,
   ⟨13225, 13737, 512, 23, 5, 0, false⟩, ⟨13737, 14249, 512, 22, 4, 0, false⟩,
   ⟨14249, 14761, 512, 21, 4, 0, false⟩, ⟨14761, 15785, 512, 20, 7, 1, false⟩,
   ⟨15785, 16809, 512, 18, 6, 0, false⟩, ⟨16809, 17833, 512, 16, 6, 0, false⟩,
   ⟨17833, 18857, 512, 14, 5, 0, false⟩, ⟨18857, 19881, 512, 12, 5, 0, false⟩,
   ⟨19881, 20905, 512, 10, 5, 0, false⟩, ⟨20905, 21929, 512, 8, 4, 0, false⟩,
   ⟨21929, 22953, 512, 6, 4, 0, false⟩, ⟨22953, 24576, 512, 4, 4, 0, false⟩]
def pcp001_od5_s1_boxes : List OddFastBox :=
  pcp001_od5_s1_boxes_c0 ++ pcp001_od5_s1_boxes_c1
private theorem pcp001_od5_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp001_pPos pcp001_pNeg pcp001_pPosCol pcp001_pNegCol
      515 517 1280 1290 1000 5 48 1 24576 512
      8361 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp001_pPos pcp001_pNeg pcp001_pPosCol pcp001_pNegCol
      515 517 1280 1290 1000 5 48 1 24576 512
      3795 512 (pcp001_od5_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_59 <|
  hr
private theorem pcp001_od5_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp001_pPos pcp001_pNeg pcp001_pPosCol pcp001_pNegCol
      515 517 1280 1290 1000 5 48 1 24576 512
      8361 512 pcp001_od5_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od5_s1_83 <|
  checkOddSegFast_nil (by decide)
theorem pcp001_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp001_pPos pcp001_pNeg pcp001_pPosCol pcp001_pNegCol
      515 517 1280 1290 1000 5 48 1 24576 512
      3795 512 pcp001_od5_s1_boxes = true :=
  pcp001_od5_s1_ok_s0 <|
  pcp001_od5_s1_ok_last

theorem pcp001_od5_s1 :
    OnRect 515 517 1280 1290 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp001_alpha 48 1 5
        3795 512 24576 512) :=
  pcp001_oddSeg 5 3795 512 (by decide) 24576 512 (by decide)
    pcp001_od5_s1_boxes rfl pcp001_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
