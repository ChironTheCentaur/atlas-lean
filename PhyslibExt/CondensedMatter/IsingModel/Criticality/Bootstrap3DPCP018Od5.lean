/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP018Core

/-!
# Parent Odd Continuum Chunk 5 for `[517/1000,324/625]x[2113/1600,133/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp018_od5_s0_0 :
    pcp018_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od5_s0_1 :
    pcp018_odBoxOk 5
      ⟨97, 98, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od5_s0_2 :
    pcp018_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od5_s0_3 :
    pcp018_odBoxOk 5
      ⟨197, 198, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od5_s0_4 :
    pcp018_odBoxOk 5
      ⟨198, 199, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od5_s0_5 :
    pcp018_odBoxOk 5
      ⟨398, 399, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od5_s0_6 :
    pcp018_odBoxOk 5
      ⟨1596, 1597, 256, 48, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od5_s0_7 :
    pcp018_odBoxOk 5
      ⟨3194, 3195, 512, 48, 14, 4, true⟩ = true := by
  decide +kernel
def pcp018_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 10, 1, true⟩, ⟨97, 98, 16, 42, 12, 1, true⟩, ⟨196, 197, 32, 42, 10, 1, true⟩,
   ⟨197, 198, 32, 42, 11, 1, true⟩, ⟨198, 199, 32, 42, 13, 1, true⟩,
   ⟨398, 399, 64, 42, 14, 1, true⟩, ⟨1596, 1597, 256, 48, 15, 1, true⟩,
   ⟨3194, 3195, 512, 48, 14, 4, true⟩]
theorem pcp018_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp018_pPos pcp018_pNeg pcp018_pPosCol pcp018_pNegCol
      20680 20736 52825 53200 40000 5 48 1 3195 512 96 16 pcp018_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp018_od5_s0 :
    OnRect 20680 20736 52825 53200 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp018_alpha 48 1 5
        96 16 3195 512) :=
  pcp018_oddSeg 5 96 16 (by decide) 3195 512 (by decide)
    pcp018_od5_s0_boxes rfl pcp018_od5_s0_ok

theorem pcp018_od5_s1_0 :
    pcp018_odBoxOk 5
      ⟨3867, 3869, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_1 :
    pcp018_odBoxOk 5
      ⟨3869, 3873, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_2 :
    pcp018_odBoxOk 5
      ⟨3873, 3881, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_3 :
    pcp018_odBoxOk 5
      ⟨3881, 3889, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_4 :
    pcp018_odBoxOk 5
      ⟨3889, 3905, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_5 :
    pcp018_odBoxOk 5
      ⟨3905, 3921, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_6 :
    pcp018_odBoxOk 5
      ⟨3921, 3937, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_7 :
    pcp018_odBoxOk 5
      ⟨3937, 3953, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_8 :
    pcp018_odBoxOk 5
      ⟨3953, 3969, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_9 :
    pcp018_odBoxOk 5
      ⟨3969, 3985, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_10 :
    pcp018_odBoxOk 5
      ⟨3985, 4001, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_11 :
    pcp018_odBoxOk 5
      ⟨4001, 4033, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_12 :
    pcp018_odBoxOk 5
      ⟨4033, 4065, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_13 :
    pcp018_odBoxOk 5
      ⟨4065, 4097, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_14 :
    pcp018_odBoxOk 5
      ⟨4097, 4129, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_15 :
    pcp018_odBoxOk 5
      ⟨4129, 4161, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_16 :
    pcp018_odBoxOk 5
      ⟨4161, 4193, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_17 :
    pcp018_odBoxOk 5
      ⟨4193, 4225, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_18 :
    pcp018_odBoxOk 5
      ⟨4225, 4257, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_19 :
    pcp018_odBoxOk 5
      ⟨4257, 4289, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_20 :
    pcp018_odBoxOk 5
      ⟨4289, 4321, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_21 :
    pcp018_odBoxOk 5
      ⟨4321, 4353, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_22 :
    pcp018_odBoxOk 5
      ⟨4353, 4385, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_23 :
    pcp018_odBoxOk 5
      ⟨4385, 4449, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_24 :
    pcp018_odBoxOk 5
      ⟨4449, 4513, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_25 :
    pcp018_odBoxOk 5
      ⟨4513, 4577, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_26 :
    pcp018_odBoxOk 5
      ⟨4577, 4641, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_27 :
    pcp018_odBoxOk 5
      ⟨4641, 4705, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_28 :
    pcp018_odBoxOk 5
      ⟨4705, 4769, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_29 :
    pcp018_odBoxOk 5
      ⟨4769, 4833, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_30 :
    pcp018_odBoxOk 5
      ⟨4833, 4897, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_31 :
    pcp018_odBoxOk 5
      ⟨4897, 4961, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_32 :
    pcp018_odBoxOk 5
      ⟨4961, 5025, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_33 :
    pcp018_odBoxOk 5
      ⟨5025, 5089, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_34 :
    pcp018_odBoxOk 5
      ⟨5089, 5153, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_35 :
    pcp018_odBoxOk 5
      ⟨5153, 5217, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_36 :
    pcp018_odBoxOk 5
      ⟨5217, 5281, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_37 :
    pcp018_odBoxOk 5
      ⟨5281, 5345, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_38 :
    pcp018_odBoxOk 5
      ⟨5345, 5473, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_39 :
    pcp018_odBoxOk 5
      ⟨5473, 5601, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_40 :
    pcp018_odBoxOk 5
      ⟨5601, 5729, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_41 :
    pcp018_odBoxOk 5
      ⟨5729, 5857, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_42 :
    pcp018_odBoxOk 5
      ⟨5857, 5985, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_43 :
    pcp018_odBoxOk 5
      ⟨5985, 6113, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_44 :
    pcp018_odBoxOk 5
      ⟨6113, 6241, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_45 :
    pcp018_odBoxOk 5
      ⟨6241, 6369, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_46 :
    pcp018_odBoxOk 5
      ⟨6369, 6497, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_47 :
    pcp018_odBoxOk 5
      ⟨6497, 6625, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_48 :
    pcp018_odBoxOk 5
      ⟨6625, 6753, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_49 :
    pcp018_odBoxOk 5
      ⟨6753, 6881, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_50 :
    pcp018_odBoxOk 5
      ⟨6881, 7009, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_51 :
    pcp018_odBoxOk 5
      ⟨7009, 7265, 512, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_52 :
    pcp018_odBoxOk 5
      ⟨7265, 7521, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_53 :
    pcp018_odBoxOk 5
      ⟨7521, 7777, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_54 :
    pcp018_odBoxOk 5
      ⟨7777, 8033, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_55 :
    pcp018_odBoxOk 5
      ⟨8033, 8289, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_56 :
    pcp018_odBoxOk 5
      ⟨8289, 8545, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_57 :
    pcp018_odBoxOk 5
      ⟨8545, 8801, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_58 :
    pcp018_odBoxOk 5
      ⟨8801, 9057, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_59 :
    pcp018_odBoxOk 5
      ⟨9057, 9313, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_60 :
    pcp018_odBoxOk 5
      ⟨9313, 9569, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_61 :
    pcp018_odBoxOk 5
      ⟨9569, 10081, 512, 30, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_62 :
    pcp018_odBoxOk 5
      ⟨10081, 10593, 512, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_63 :
    pcp018_odBoxOk 5
      ⟨10593, 11105, 512, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_64 :
    pcp018_odBoxOk 5
      ⟨11105, 11617, 512, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_65 :
    pcp018_odBoxOk 5
      ⟨11617, 12129, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_66 :
    pcp018_odBoxOk 5
      ⟨12129, 12641, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_67 :
    pcp018_odBoxOk 5
      ⟨12641, 13153, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_68 :
    pcp018_odBoxOk 5
      ⟨13153, 13665, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_69 :
    pcp018_odBoxOk 5
      ⟨13665, 14177, 512, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_70 :
    pcp018_odBoxOk 5
      ⟨14177, 15201, 512, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_71 :
    pcp018_odBoxOk 5
      ⟨15201, 16225, 512, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_72 :
    pcp018_odBoxOk 5
      ⟨16225, 17249, 512, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_73 :
    pcp018_odBoxOk 5
      ⟨17249, 18273, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_74 :
    pcp018_odBoxOk 5
      ⟨18273, 19297, 512, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_75 :
    pcp018_odBoxOk 5
      ⟨19297, 20321, 512, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_76 :
    pcp018_odBoxOk 5
      ⟨20321, 21345, 512, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_77 :
    pcp018_odBoxOk 5
      ⟨21345, 22369, 512, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_78 :
    pcp018_odBoxOk 5
      ⟨22369, 23393, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od5_s1_79 :
    pcp018_odBoxOk 5
      ⟨23393, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp018_od5_s1_boxes : List OddFastBox :=
  [⟨3867, 3869, 512, 47, 13, 1, false⟩, ⟨3869, 3873, 512, 41, 12, 1, false⟩,
   ⟨3873, 3881, 512, 41, 12, 1, false⟩, ⟨3881, 3889, 512, 41, 12, 1, false⟩,
   ⟨3889, 3905, 512, 41, 14, 1, false⟩, ⟨3905, 3921, 512, 41, 11, 1, false⟩,
   ⟨3921, 3937, 512, 41, 11, 1, false⟩, ⟨3937, 3953, 512, 41, 10, 1, false⟩,
   ⟨3953, 3969, 512, 41, 10, 1, false⟩, ⟨3969, 3985, 512, 41, 10, 1, false⟩,
   ⟨3985, 4001, 512, 41, 10, 1, false⟩, ⟨4001, 4033, 512, 41, 12, 1, false⟩,
   ⟨4033, 4065, 512, 41, 10, 1, false⟩, ⟨4065, 4097, 512, 41, 10, 1, false⟩,
   ⟨4097, 4129, 512, 40, 9, 1, false⟩, ⟨4129, 4161, 512, 40, 9, 1, false⟩,
   ⟨4161, 4193, 512, 40, 9, 1, false⟩, ⟨4193, 4225, 512, 40, 9, 1, false⟩,
   ⟨4225, 4257, 512, 40, 8, 1, false⟩, ⟨4257, 4289, 512, 40, 8, 1, false⟩,
   ⟨4289, 4321, 512, 40, 8, 1, false⟩, ⟨4321, 4353, 512, 40, 8, 1, false⟩,
   ⟨4353, 4385, 512, 40, 8, 1, false⟩, ⟨4385, 4449, 512, 40, 10, 1, false⟩,
   ⟨4449, 4513, 512, 40, 9, 1, false⟩, ⟨4513, 4577, 512, 40, 9, 1, false⟩,
   ⟨4577, 4641, 512, 40, 8, 1, false⟩, ⟨4641, 4705, 512, 39, 8, 1, false⟩,
   ⟨4705, 4769, 512, 39, 8, 1, false⟩, ⟨4769, 4833, 512, 39, 8, 1, false⟩,
   ⟨4833, 4897, 512, 39, 7, 1, false⟩, ⟨4897, 4961, 512, 39, 7, 1, false⟩,
   ⟨4961, 5025, 512, 39, 7, 1, false⟩, ⟨5025, 5089, 512, 39, 7, 1, false⟩,
   ⟨5089, 5153, 512, 39, 7, 1, false⟩, ⟨5153, 5217, 512, 38, 7, 1, false⟩,
   ⟨5217, 5281, 512, 38, 6, 1, false⟩, ⟨5281, 5345, 512, 38, 6, 1, false⟩,
   ⟨5345, 5473, 512, 38, 9, 1, false⟩, ⟨5473, 5601, 512, 38, 8, 1, false⟩,
   ⟨5601, 5729, 512, 38, 8, 1, false⟩, ⟨5729, 5857, 512, 37, 7, 1, false⟩,
   ⟨5857, 5985, 512, 37, 7, 1, false⟩, ⟨5985, 6113, 512, 37, 6, 1, false⟩,
   ⟨6113, 6241, 512, 37, 6, 1, false⟩, ⟨6241, 6369, 512, 36, 6, 1, false⟩,
   ⟨6369, 6497, 512, 36, 6, 1, false⟩, ⟨6497, 6625, 512, 36, 6, 1, false⟩,
   ⟨6625, 6753, 512, 36, 6, 1, false⟩, ⟨6753, 6881, 512, 35, 6, 1, false⟩,
   ⟨6881, 7009, 512, 35, 5, 1, false⟩, ⟨7009, 7265, 512, 35, 8, 1, false⟩,
   ⟨7265, 7521, 512, 34, 7, 1, false⟩, ⟨7521, 7777, 512, 34, 6, 1, false⟩,
   ⟨7777, 8033, 512, 33, 6, 1, false⟩, ⟨8033, 8289, 512, 33, 6, 1, false⟩,
   ⟨8289, 8545, 512, 32, 5, 1, false⟩, ⟨8545, 8801, 512, 32, 5, 1, false⟩,
   ⟨8801, 9057, 512, 31, 5, 1, false⟩, ⟨9057, 9313, 512, 31, 5, 1, false⟩,
   ⟨9313, 9569, 512, 30, 5, 1, false⟩, ⟨9569, 10081, 512, 30, 8, 1, false⟩,
   ⟨10081, 10593, 512, 29, 6, 1, false⟩, ⟨10593, 11105, 512, 28, 6, 1, false⟩,
   ⟨11105, 11617, 512, 27, 6, 0, false⟩, ⟨11617, 12129, 512, 26, 6, 0, false⟩,
   ⟨12129, 12641, 512, 25, 5, 0, false⟩, ⟨12641, 13153, 512, 24, 5, 0, false⟩,
   ⟨13153, 13665, 512, 23, 5, 0, false⟩, ⟨13665, 14177, 512, 22, 4, 0, false⟩,
   ⟨14177, 15201, 512, 21, 7, 1, false⟩, ⟨15201, 16225, 512, 19, 6, 0, false⟩,
   ⟨16225, 17249, 512, 17, 6, 0, false⟩, ⟨17249, 18273, 512, 15, 5, 0, false⟩,
   ⟨18273, 19297, 512, 13, 5, 0, false⟩, ⟨19297, 20321, 512, 11, 5, 0, false⟩,
   ⟨20321, 21345, 512, 9, 4, 0, false⟩, ⟨21345, 22369, 512, 7, 4, 0, false⟩,
   ⟨22369, 23393, 512, 5, 4, 0, false⟩, ⟨23393, 24576, 512, 3, 3, 0, false⟩]
theorem pcp018_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp018_pPos pcp018_pNeg pcp018_pPosCol pcp018_pNegCol
      20680 20736 52825 53200 40000 5 48 1 24576 512 3867 512 pcp018_od5_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od5_s1_79 <|
  checkOddSegFast_nil (by decide)

theorem pcp018_od5_s1 :
    OnRect 20680 20736 52825 53200 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp018_alpha 48 1 5
        3867 512 24576 512) :=
  pcp018_oddSeg 5 3867 512 (by decide) 24576 512 (by decide)
    pcp018_od5_s1_boxes rfl pcp018_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
