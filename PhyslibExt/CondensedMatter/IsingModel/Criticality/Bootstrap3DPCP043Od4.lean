/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP043Core

/-!
# Parent Odd Continuum Chunk 4 for `[103/200,517/1000]x[13/10,131/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp043_od4_s0_0 :
    pcp043_odBoxOk 4
      ⟨80, 81, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp043_od4_s0_1 :
    pcp043_odBoxOk 4
      ⟨81, 82, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp043_od4_s0_2 :
    pcp043_odBoxOk 4
      ⟨82, 83, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp043_od4_s0_3 :
    pcp043_odBoxOk 4
      ⟨83, 84, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp043_od4_s0_4 :
    pcp043_odBoxOk 4
      ⟨84, 85, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp043_od4_s0_5 :
    pcp043_odBoxOk 4
      ⟨85, 86, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp043_od4_s0_6 :
    pcp043_odBoxOk 4
      ⟨86, 87, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp043_od4_s0_7 :
    pcp043_odBoxOk 4
      ⟨87, 88, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp043_od4_s0_8 :
    pcp043_odBoxOk 4
      ⟨176, 177, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s0_9 :
    pcp043_odBoxOk 4
      ⟨177, 178, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s0_10 :
    pcp043_odBoxOk 4
      ⟨178, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s0_11 :
    pcp043_odBoxOk 4
      ⟨179, 180, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s0_12 :
    pcp043_odBoxOk 4
      ⟨180, 181, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s0_13 :
    pcp043_odBoxOk 4
      ⟨181, 182, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s0_14 :
    pcp043_odBoxOk 4
      ⟨364, 365, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s0_15 :
    pcp043_odBoxOk 4
      ⟨365, 366, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s0_16 :
    pcp043_odBoxOk 4
      ⟨732, 733, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s0_17 :
    pcp043_odBoxOk 4
      ⟨733, 734, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s0_18 :
    pcp043_odBoxOk 4
      ⟨2936, 2937, 512, 49, 15, 1, false⟩ = true := by
  decide +kernel
def pcp043_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 12, 4, true⟩, ⟨81, 82, 16, 43, 11, 1, true⟩, ⟨82, 83, 16, 43, 10, 1, true⟩,
   ⟨83, 84, 16, 43, 10, 1, true⟩, ⟨84, 85, 16, 43, 10, 1, true⟩, ⟨85, 86, 16, 43, 10, 1, true⟩,
   ⟨86, 87, 16, 43, 11, 1, true⟩, ⟨87, 88, 16, 43, 11, 1, true⟩, ⟨176, 177, 32, 43, 10, 1, false⟩,
   ⟨177, 178, 32, 43, 10, 1, false⟩, ⟨178, 179, 32, 43, 10, 1, false⟩,
   ⟨179, 180, 32, 43, 11, 1, false⟩, ⟨180, 181, 32, 43, 11, 1, false⟩,
   ⟨181, 182, 32, 43, 12, 1, false⟩, ⟨364, 365, 64, 43, 11, 1, false⟩,
   ⟨365, 366, 64, 43, 12, 1, false⟩, ⟨732, 733, 128, 43, 12, 1, false⟩,
   ⟨733, 734, 128, 43, 14, 1, false⟩, ⟨2936, 2937, 512, 49, 15, 1, false⟩]
theorem pcp043_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp043_pPos pcp043_pNeg pcp043_pPosCol pcp043_pNegCol
      515 517 1300 1310 1000 4 48 1 2937 512 80 16 pcp043_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp043_od4_s0 :
    OnRect 515 517 1300 1310 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp043_alpha 48 1 4
        80 16 2937 512) :=
  pcp043_oddSeg 4 80 16 (by decide) 2937 512 (by decide)
    pcp043_od4_s0_boxes rfl pcp043_od4_s0_ok

theorem pcp043_od4_s1_0 :
    pcp043_odBoxOk 4
      ⟨3273, 3275, 512, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_1 :
    pcp043_odBoxOk 4
      ⟨3275, 3279, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_2 :
    pcp043_odBoxOk 4
      ⟨3279, 3287, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_3 :
    pcp043_odBoxOk 4
      ⟨3287, 3295, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_4 :
    pcp043_odBoxOk 4
      ⟨3295, 3311, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_5 :
    pcp043_odBoxOk 4
      ⟨3311, 3327, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_6 :
    pcp043_odBoxOk 4
      ⟨3327, 3343, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_7 :
    pcp043_odBoxOk 4
      ⟨3343, 3359, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_8 :
    pcp043_odBoxOk 4
      ⟨3359, 3375, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_9 :
    pcp043_odBoxOk 4
      ⟨3375, 3391, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_10 :
    pcp043_odBoxOk 4
      ⟨3391, 3423, 512, 42, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_11 :
    pcp043_odBoxOk 4
      ⟨3423, 3455, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_12 :
    pcp043_odBoxOk 4
      ⟨3455, 3487, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_13 :
    pcp043_odBoxOk 4
      ⟨3487, 3519, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_14 :
    pcp043_odBoxOk 4
      ⟨3519, 3551, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_15 :
    pcp043_odBoxOk 4
      ⟨3551, 3583, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_16 :
    pcp043_odBoxOk 4
      ⟨3583, 3615, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_17 :
    pcp043_odBoxOk 4
      ⟨3615, 3647, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_18 :
    pcp043_odBoxOk 4
      ⟨3647, 3679, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_19 :
    pcp043_odBoxOk 4
      ⟨3679, 3711, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_20 :
    pcp043_odBoxOk 4
      ⟨3711, 3743, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_21 :
    pcp043_odBoxOk 4
      ⟨3743, 3775, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_22 :
    pcp043_odBoxOk 4
      ⟨3775, 3807, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_23 :
    pcp043_odBoxOk 4
      ⟨3807, 3839, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_24 :
    pcp043_odBoxOk 4
      ⟨3839, 3871, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_25 :
    pcp043_odBoxOk 4
      ⟨3871, 3903, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_26 :
    pcp043_odBoxOk 4
      ⟨3903, 3935, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_27 :
    pcp043_odBoxOk 4
      ⟨3935, 3967, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_28 :
    pcp043_odBoxOk 4
      ⟨3967, 3999, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_29 :
    pcp043_odBoxOk 4
      ⟨3999, 4031, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_30 :
    pcp043_odBoxOk 4
      ⟨4031, 4063, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_31 :
    pcp043_odBoxOk 4
      ⟨4063, 4127, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_32 :
    pcp043_odBoxOk 4
      ⟨4127, 4191, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_33 :
    pcp043_odBoxOk 4
      ⟨4191, 4255, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_34 :
    pcp043_odBoxOk 4
      ⟨4255, 4319, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_35 :
    pcp043_odBoxOk 4
      ⟨4319, 4383, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_36 :
    pcp043_odBoxOk 4
      ⟨4383, 4447, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_37 :
    pcp043_odBoxOk 4
      ⟨4447, 4511, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_38 :
    pcp043_odBoxOk 4
      ⟨4511, 4575, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_39 :
    pcp043_odBoxOk 4
      ⟨4575, 4639, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_40 :
    pcp043_odBoxOk 4
      ⟨4639, 4703, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_41 :
    pcp043_odBoxOk 4
      ⟨4703, 4767, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_42 :
    pcp043_odBoxOk 4
      ⟨4767, 4831, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_43 :
    pcp043_odBoxOk 4
      ⟨4831, 4895, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_44 :
    pcp043_odBoxOk 4
      ⟨4895, 4959, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_45 :
    pcp043_odBoxOk 4
      ⟨4959, 5023, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_46 :
    pcp043_odBoxOk 4
      ⟨5023, 5087, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_47 :
    pcp043_odBoxOk 4
      ⟨5087, 5151, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_48 :
    pcp043_odBoxOk 4
      ⟨5151, 5215, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_49 :
    pcp043_odBoxOk 4
      ⟨5215, 5279, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_50 :
    pcp043_odBoxOk 4
      ⟨5279, 5343, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_51 :
    pcp043_odBoxOk 4
      ⟨5343, 5407, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_52 :
    pcp043_odBoxOk 4
      ⟨5407, 5471, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_53 :
    pcp043_odBoxOk 4
      ⟨5471, 5535, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_54 :
    pcp043_odBoxOk 4
      ⟨5535, 5599, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_55 :
    pcp043_odBoxOk 4
      ⟨5599, 5663, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_56 :
    pcp043_odBoxOk 4
      ⟨5663, 5727, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_57 :
    pcp043_odBoxOk 4
      ⟨5727, 5791, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_58 :
    pcp043_odBoxOk 4
      ⟨5791, 5855, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_59 :
    pcp043_odBoxOk 4
      ⟨5855, 5919, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_60 :
    pcp043_odBoxOk 4
      ⟨5919, 5983, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_61 :
    pcp043_odBoxOk 4
      ⟨5983, 6047, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_62 :
    pcp043_odBoxOk 4
      ⟨6047, 6111, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_63 :
    pcp043_odBoxOk 4
      ⟨6111, 6175, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_64 :
    pcp043_odBoxOk 4
      ⟨6175, 6239, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_65 :
    pcp043_odBoxOk 4
      ⟨6239, 6303, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_66 :
    pcp043_odBoxOk 4
      ⟨6303, 6367, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_67 :
    pcp043_odBoxOk 4
      ⟨6367, 6495, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_68 :
    pcp043_odBoxOk 4
      ⟨6495, 6623, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_69 :
    pcp043_odBoxOk 4
      ⟨6623, 6751, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_70 :
    pcp043_odBoxOk 4
      ⟨6751, 6879, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_71 :
    pcp043_odBoxOk 4
      ⟨6879, 7007, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_72 :
    pcp043_odBoxOk 4
      ⟨7007, 7135, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_73 :
    pcp043_odBoxOk 4
      ⟨7135, 7263, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_74 :
    pcp043_odBoxOk 4
      ⟨7263, 7391, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_75 :
    pcp043_odBoxOk 4
      ⟨7391, 7519, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_76 :
    pcp043_odBoxOk 4
      ⟨7519, 7647, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_77 :
    pcp043_odBoxOk 4
      ⟨7647, 7775, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_78 :
    pcp043_odBoxOk 4
      ⟨7775, 7903, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_79 :
    pcp043_odBoxOk 4
      ⟨7903, 8031, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_80 :
    pcp043_odBoxOk 4
      ⟨8031, 8159, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_81 :
    pcp043_odBoxOk 4
      ⟨8159, 8287, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_82 :
    pcp043_odBoxOk 4
      ⟨8287, 8415, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_83 :
    pcp043_odBoxOk 4
      ⟨8415, 8543, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_84 :
    pcp043_odBoxOk 4
      ⟨8543, 8799, 512, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_85 :
    pcp043_odBoxOk 4
      ⟨8799, 9055, 512, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_86 :
    pcp043_odBoxOk 4
      ⟨9055, 9311, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_87 :
    pcp043_odBoxOk 4
      ⟨9311, 9567, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_88 :
    pcp043_odBoxOk 4
      ⟨9567, 9823, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_89 :
    pcp043_odBoxOk 4
      ⟨9823, 10079, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_90 :
    pcp043_odBoxOk 4
      ⟨10079, 10335, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_91 :
    pcp043_odBoxOk 4
      ⟨10335, 10591, 512, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_92 :
    pcp043_odBoxOk 4
      ⟨10591, 10847, 512, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_93 :
    pcp043_odBoxOk 4
      ⟨10847, 11103, 512, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_94 :
    pcp043_odBoxOk 4
      ⟨11103, 11359, 512, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_95 :
    pcp043_odBoxOk 4
      ⟨11359, 11615, 512, 26, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_96 :
    pcp043_odBoxOk 4
      ⟨11615, 11871, 512, 26, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_97 :
    pcp043_odBoxOk 4
      ⟨11871, 12127, 512, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_98 :
    pcp043_odBoxOk 4
      ⟨12127, 12383, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_99 :
    pcp043_odBoxOk 4
      ⟨12383, 12895, 512, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_100 :
    pcp043_odBoxOk 4
      ⟨12895, 13407, 512, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_101 :
    pcp043_odBoxOk 4
      ⟨13407, 13919, 512, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_102 :
    pcp043_odBoxOk 4
      ⟨13919, 14431, 512, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_103 :
    pcp043_odBoxOk 4
      ⟨14431, 14943, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_104 :
    pcp043_odBoxOk 4
      ⟨14943, 15455, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_105 :
    pcp043_odBoxOk 4
      ⟨15455, 15967, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_106 :
    pcp043_odBoxOk 4
      ⟨15967, 16479, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_107 :
    pcp043_odBoxOk 4
      ⟨16479, 16991, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_108 :
    pcp043_odBoxOk 4
      ⟨16991, 17503, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_109 :
    pcp043_odBoxOk 4
      ⟨17503, 18015, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_110 :
    pcp043_odBoxOk 4
      ⟨18015, 18527, 512, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_111 :
    pcp043_odBoxOk 4
      ⟨18527, 19039, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_112 :
    pcp043_odBoxOk 4
      ⟨19039, 19551, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_113 :
    pcp043_odBoxOk 4
      ⟨19551, 20063, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_114 :
    pcp043_odBoxOk 4
      ⟨20063, 21087, 512, 9, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_115 :
    pcp043_odBoxOk 4
      ⟨21087, 22111, 512, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_116 :
    pcp043_odBoxOk 4
      ⟨22111, 23135, 512, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_117 :
    pcp043_odBoxOk 4
      ⟨46270, 47711, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od4_s1_118 :
    pcp043_odBoxOk 4
      ⟨47711, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp043_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨3273, 3275, 512, 48, 13, 1, false⟩, ⟨3275, 3279, 512, 42, 12, 1, false⟩,
   ⟨3279, 3287, 512, 42, 12, 1, false⟩, ⟨3287, 3295, 512, 42, 11, 1, false⟩,
   ⟨3295, 3311, 512, 42, 12, 1, false⟩, ⟨3311, 3327, 512, 42, 11, 1, false⟩,
   ⟨3327, 3343, 512, 42, 10, 1, false⟩, ⟨3343, 3359, 512, 42, 9, 1, false⟩,
   ⟨3359, 3375, 512, 42, 9, 1, false⟩, ⟨3375, 3391, 512, 42, 9, 1, false⟩,
   ⟨3391, 3423, 512, 42, 14, 2, false⟩, ⟨3423, 3455, 512, 42, 11, 1, false⟩,
   ⟨3455, 3487, 512, 42, 9, 1, false⟩, ⟨3487, 3519, 512, 42, 9, 1, false⟩,
   ⟨3519, 3551, 512, 42, 9, 1, false⟩, ⟨3551, 3583, 512, 42, 9, 1, false⟩,
   ⟨3583, 3615, 512, 42, 9, 1, false⟩, ⟨3615, 3647, 512, 41, 9, 1, false⟩,
   ⟨3647, 3679, 512, 41, 8, 1, false⟩, ⟨3679, 3711, 512, 41, 8, 1, false⟩,
   ⟨3711, 3743, 512, 41, 8, 1, false⟩, ⟨3743, 3775, 512, 41, 7, 1, false⟩,
   ⟨3775, 3807, 512, 41, 7, 1, false⟩, ⟨3807, 3839, 512, 41, 7, 1, false⟩,
   ⟨3839, 3871, 512, 41, 7, 1, false⟩, ⟨3871, 3903, 512, 41, 7, 1, false⟩,
   ⟨3903, 3935, 512, 41, 7, 1, false⟩, ⟨3935, 3967, 512, 41, 7, 1, false⟩,
   ⟨3967, 3999, 512, 41, 7, 1, false⟩, ⟨3999, 4031, 512, 41, 7, 1, false⟩,
   ⟨4031, 4063, 512, 41, 7, 1, false⟩, ⟨4063, 4127, 512, 41, 11, 1, false⟩,
   ⟨4127, 4191, 512, 40, 9, 1, false⟩, ⟨4191, 4255, 512, 40, 9, 1, false⟩,
   ⟨4255, 4319, 512, 40, 9, 1, false⟩, ⟨4319, 4383, 512, 40, 9, 1, false⟩,
   ⟨4383, 4447, 512, 40, 8, 1, false⟩, ⟨4447, 4511, 512, 40, 8, 1, false⟩,
   ⟨4511, 4575, 512, 40, 8, 1, false⟩, ⟨4575, 4639, 512, 40, 7, 1, false⟩,
   ⟨4639, 4703, 512, 39, 7, 1, false⟩, ⟨4703, 4767, 512, 39, 7, 1, false⟩,
   ⟨4767, 4831, 512, 39, 7, 1, false⟩, ⟨4831, 4895, 512, 39, 7, 1, false⟩,
   ⟨4895, 4959, 512, 39, 7, 1, false⟩, ⟨4959, 5023, 512, 39, 7, 1, false⟩,
   ⟨5023, 5087, 512, 39, 7, 1, false⟩, ⟨5087, 5151, 512, 39, 7, 1, false⟩,
   ⟨5151, 5215, 512, 38, 7, 1, false⟩, ⟨5215, 5279, 512, 38, 7, 1, false⟩,
   ⟨5279, 5343, 512, 38, 7, 1, false⟩, ⟨5343, 5407, 512, 38, 7, 1, false⟩,
   ⟨5407, 5471, 512, 38, 7, 1, false⟩, ⟨5471, 5535, 512, 38, 7, 1, false⟩,
   ⟨5535, 5599, 512, 38, 7, 1, false⟩, ⟨5599, 5663, 512, 38, 7, 1, false⟩,
   ⟨5663, 5727, 512, 37, 7, 1, false⟩, ⟨5727, 5791, 512, 37, 6, 1, false⟩,
   ⟨5791, 5855, 512, 37, 6, 1, false⟩, ⟨5855, 5919, 512, 37, 6, 1, false⟩]
def pcp043_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨5919, 5983, 512, 37, 6, 1, false⟩, ⟨5983, 6047, 512, 37, 5, 1, false⟩,
   ⟨6047, 6111, 512, 37, 5, 1, false⟩, ⟨6111, 6175, 512, 37, 5, 1, false⟩,
   ⟨6175, 6239, 512, 36, 5, 1, false⟩, ⟨6239, 6303, 512, 36, 5, 1, false⟩,
   ⟨6303, 6367, 512, 36, 5, 1, false⟩, ⟨6367, 6495, 512, 36, 9, 1, false⟩,
   ⟨6495, 6623, 512, 36, 7, 1, false⟩, ⟨6623, 6751, 512, 36, 7, 1, false⟩,
   ⟨6751, 6879, 512, 35, 7, 1, false⟩, ⟨6879, 7007, 512, 35, 6, 1, false⟩,
   ⟨7007, 7135, 512, 35, 5, 1, false⟩, ⟨7135, 7263, 512, 35, 5, 1, false⟩,
   ⟨7263, 7391, 512, 34, 5, 1, false⟩, ⟨7391, 7519, 512, 34, 5, 1, false⟩,
   ⟨7519, 7647, 512, 34, 5, 1, false⟩, ⟨7647, 7775, 512, 34, 5, 1, false⟩,
   ⟨7775, 7903, 512, 33, 5, 1, false⟩, ⟨7903, 8031, 512, 33, 5, 1, false⟩,
   ⟨8031, 8159, 512, 33, 5, 1, false⟩, ⟨8159, 8287, 512, 33, 5, 1, false⟩,
   ⟨8287, 8415, 512, 32, 5, 1, false⟩, ⟨8415, 8543, 512, 32, 5, 1, false⟩,
   ⟨8543, 8799, 512, 32, 7, 1, false⟩, ⟨8799, 9055, 512, 31, 6, 1, false⟩,
   ⟨9055, 9311, 512, 31, 5, 1, false⟩, ⟨9311, 9567, 512, 30, 5, 1, false⟩,
   ⟨9567, 9823, 512, 30, 5, 1, false⟩, ⟨9823, 10079, 512, 29, 5, 1, false⟩,
   ⟨10079, 10335, 512, 29, 5, 1, false⟩, ⟨10335, 10591, 512, 28, 5, 1, false⟩,
   ⟨10591, 10847, 512, 28, 5, 1, false⟩, ⟨10847, 11103, 512, 27, 5, 1, false⟩,
   ⟨11103, 11359, 512, 27, 4, 1, false⟩, ⟨11359, 11615, 512, 26, 4, 1, false⟩,
   ⟨11615, 11871, 512, 26, 4, 1, false⟩, ⟨11871, 12127, 512, 25, 6, 0, false⟩,
   ⟨12127, 12383, 512, 25, 5, 0, false⟩, ⟨12383, 12895, 512, 24, 7, 1, false⟩,
   ⟨12895, 13407, 512, 23, 5, 1, false⟩, ⟨13407, 13919, 512, 22, 5, 1, false⟩,
   ⟨13919, 14431, 512, 21, 7, 0, false⟩, ⟨14431, 14943, 512, 20, 5, 0, false⟩,
   ⟨14943, 15455, 512, 19, 5, 0, false⟩, ⟨15455, 15967, 512, 18, 5, 0, false⟩,
   ⟨15967, 16479, 512, 17, 5, 0, false⟩, ⟨16479, 16991, 512, 16, 5, 0, false⟩,
   ⟨16991, 17503, 512, 15, 5, 0, false⟩, ⟨17503, 18015, 512, 14, 4, 0, false⟩,
   ⟨18015, 18527, 512, 13, 4, 0, false⟩, ⟨18527, 19039, 512, 12, 4, 0, false⟩,
   ⟨19039, 19551, 512, 11, 4, 0, false⟩, ⟨19551, 20063, 512, 10, 4, 0, false⟩,
   ⟨20063, 21087, 512, 9, 6, 1, false⟩, ⟨21087, 22111, 512, 7, 5, 0, false⟩,
   ⟨22111, 23135, 512, 5, 5, 0, false⟩, ⟨46270, 47711, 1024, 3, 3, 0, false⟩,
   ⟨47711, 49152, 1024, 2, 2, 0, false⟩]
def pcp043_od4_s1_boxes : List OddFastBox :=
  pcp043_od4_s1_boxes_c0 ++ pcp043_od4_s1_boxes_c1
private theorem pcp043_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp043_pPos pcp043_pNeg pcp043_pPosCol pcp043_pNegCol
      515 517 1300 1310 1000 4 48 1 49152 1024
      5919 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp043_pPos pcp043_pNeg pcp043_pPosCol pcp043_pNegCol
      515 517 1300 1310 1000 4 48 1 49152 1024
      3273 512 (pcp043_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_59 <|
  hr
private theorem pcp043_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp043_pPos pcp043_pNeg pcp043_pPosCol pcp043_pNegCol
      515 517 1300 1310 1000 4 48 1 49152 1024
      5919 512 pcp043_od4_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od4_s1_118 <|
  checkOddSegFast_nil (by decide)
theorem pcp043_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp043_pPos pcp043_pNeg pcp043_pPosCol pcp043_pNegCol
      515 517 1300 1310 1000 4 48 1 49152 1024
      3273 512 pcp043_od4_s1_boxes = true :=
  pcp043_od4_s1_ok_s0 <|
  pcp043_od4_s1_ok_last

theorem pcp043_od4_s1 :
    OnRect 515 517 1300 1310 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp043_alpha 48 1 4
        3273 512 49152 1024) :=
  pcp043_oddSeg 4 3273 512 (by decide) 49152 1024 (by decide)
    pcp043_od4_s1_boxes rfl pcp043_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
