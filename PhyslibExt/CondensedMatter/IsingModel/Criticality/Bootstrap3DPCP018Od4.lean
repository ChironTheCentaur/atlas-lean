/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP018Core

/-!
# Parent Odd Continuum Chunk 4 for `[517/1000,324/625]x[2113/1600,133/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp018_od4_s0_0 :
    pcp018_odBoxOk 4
      ⟨80, 81, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od4_s0_1 :
    pcp018_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od4_s0_2 :
    pcp018_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od4_s0_3 :
    pcp018_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od4_s0_4 :
    pcp018_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od4_s0_5 :
    pcp018_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od4_s0_6 :
    pcp018_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od4_s0_7 :
    pcp018_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od4_s0_8 :
    pcp018_odBoxOk 4
      ⟨88, 89, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s0_9 :
    pcp018_odBoxOk 4
      ⟨89, 90, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s0_10 :
    pcp018_odBoxOk 4
      ⟨180, 181, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s0_11 :
    pcp018_odBoxOk 4
      ⟨181, 182, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s0_12 :
    pcp018_odBoxOk 4
      ⟨182, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s0_13 :
    pcp018_odBoxOk 4
      ⟨183, 184, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s0_14 :
    pcp018_odBoxOk 4
      ⟨184, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s0_15 :
    pcp018_odBoxOk 4
      ⟨185, 186, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s0_16 :
    pcp018_odBoxOk 4
      ⟨372, 373, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s0_17 :
    pcp018_odBoxOk 4
      ⟨373, 374, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s0_18 :
    pcp018_odBoxOk 4
      ⟨374, 375, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s0_19 :
    pcp018_odBoxOk 4
      ⟨1500, 1501, 256, 49, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s0_20 :
    pcp018_odBoxOk 4
      ⟨3002, 3003, 512, 49, 15, 1, false⟩ = true := by
  decide +kernel
def pcp018_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 12, 1, true⟩, ⟨81, 82, 16, 43, 10, 1, true⟩, ⟨82, 83, 16, 43, 9, 1, true⟩,
   ⟨83, 84, 16, 43, 9, 1, true⟩, ⟨84, 85, 16, 43, 9, 1, true⟩, ⟨85, 86, 16, 43, 9, 1, true⟩,
   ⟨86, 87, 16, 43, 9, 1, true⟩, ⟨87, 88, 16, 43, 10, 1, true⟩, ⟨88, 89, 16, 43, 11, 1, false⟩,
   ⟨89, 90, 16, 43, 11, 1, false⟩, ⟨180, 181, 32, 43, 9, 1, false⟩,
   ⟨181, 182, 32, 43, 10, 1, false⟩, ⟨182, 183, 32, 43, 10, 1, false⟩,
   ⟨183, 184, 32, 43, 11, 1, false⟩, ⟨184, 185, 32, 43, 11, 1, false⟩,
   ⟨185, 186, 32, 43, 11, 1, false⟩, ⟨372, 373, 64, 43, 11, 1, false⟩,
   ⟨373, 374, 64, 43, 12, 1, false⟩, ⟨374, 375, 64, 43, 14, 1, false⟩,
   ⟨1500, 1501, 256, 49, 13, 1, false⟩, ⟨3002, 3003, 512, 49, 15, 1, false⟩]
theorem pcp018_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp018_pPos pcp018_pNeg pcp018_pPosCol pcp018_pNegCol
      20680 20736 52825 53200 40000 4 48 1 3003 512 80 16 pcp018_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp018_od4_s0 :
    OnRect 20680 20736 52825 53200 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp018_alpha 48 1 4
        80 16 3003 512) :=
  pcp018_oddSeg 4 80 16 (by decide) 3003 512 (by decide)
    pcp018_od4_s0_boxes rfl pcp018_od4_s0_ok

theorem pcp018_od4_s1_0 :
    pcp018_odBoxOk 4
      ⟨3259, 3261, 512, 48, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_1 :
    pcp018_odBoxOk 4
      ⟨3261, 3265, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_2 :
    pcp018_odBoxOk 4
      ⟨3265, 3273, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_3 :
    pcp018_odBoxOk 4
      ⟨3273, 3281, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_4 :
    pcp018_odBoxOk 4
      ⟨3281, 3297, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_5 :
    pcp018_odBoxOk 4
      ⟨3297, 3313, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_6 :
    pcp018_odBoxOk 4
      ⟨3313, 3329, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_7 :
    pcp018_odBoxOk 4
      ⟨3329, 3345, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_8 :
    pcp018_odBoxOk 4
      ⟨3345, 3361, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_9 :
    pcp018_odBoxOk 4
      ⟨3361, 3377, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_10 :
    pcp018_odBoxOk 4
      ⟨3377, 3409, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_11 :
    pcp018_odBoxOk 4
      ⟨3409, 3441, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_12 :
    pcp018_odBoxOk 4
      ⟨3441, 3473, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_13 :
    pcp018_odBoxOk 4
      ⟨3473, 3505, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_14 :
    pcp018_odBoxOk 4
      ⟨3505, 3537, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_15 :
    pcp018_odBoxOk 4
      ⟨3537, 3569, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_16 :
    pcp018_odBoxOk 4
      ⟨3569, 3601, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_17 :
    pcp018_odBoxOk 4
      ⟨3601, 3633, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_18 :
    pcp018_odBoxOk 4
      ⟨3633, 3665, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_19 :
    pcp018_odBoxOk 4
      ⟨3665, 3697, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_20 :
    pcp018_odBoxOk 4
      ⟨3697, 3729, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_21 :
    pcp018_odBoxOk 4
      ⟨3729, 3761, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_22 :
    pcp018_odBoxOk 4
      ⟨3761, 3793, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_23 :
    pcp018_odBoxOk 4
      ⟨3793, 3825, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_24 :
    pcp018_odBoxOk 4
      ⟨3825, 3857, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_25 :
    pcp018_odBoxOk 4
      ⟨3857, 3889, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_26 :
    pcp018_odBoxOk 4
      ⟨3889, 3921, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_27 :
    pcp018_odBoxOk 4
      ⟨3921, 3985, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_28 :
    pcp018_odBoxOk 4
      ⟨3985, 4049, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_29 :
    pcp018_odBoxOk 4
      ⟨4049, 4113, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_30 :
    pcp018_odBoxOk 4
      ⟨4113, 4177, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_31 :
    pcp018_odBoxOk 4
      ⟨4177, 4241, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_32 :
    pcp018_odBoxOk 4
      ⟨4241, 4305, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_33 :
    pcp018_odBoxOk 4
      ⟨4305, 4369, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_34 :
    pcp018_odBoxOk 4
      ⟨4369, 4433, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_35 :
    pcp018_odBoxOk 4
      ⟨4433, 4497, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_36 :
    pcp018_odBoxOk 4
      ⟨4497, 4561, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_37 :
    pcp018_odBoxOk 4
      ⟨4561, 4625, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_38 :
    pcp018_odBoxOk 4
      ⟨4625, 4689, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_39 :
    pcp018_odBoxOk 4
      ⟨4689, 4753, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_40 :
    pcp018_odBoxOk 4
      ⟨4753, 4817, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_41 :
    pcp018_odBoxOk 4
      ⟨4817, 4881, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_42 :
    pcp018_odBoxOk 4
      ⟨4881, 4945, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_43 :
    pcp018_odBoxOk 4
      ⟨4945, 5009, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_44 :
    pcp018_odBoxOk 4
      ⟨5009, 5073, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_45 :
    pcp018_odBoxOk 4
      ⟨5073, 5137, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_46 :
    pcp018_odBoxOk 4
      ⟨5137, 5201, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_47 :
    pcp018_odBoxOk 4
      ⟨5201, 5265, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_48 :
    pcp018_odBoxOk 4
      ⟨5265, 5329, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_49 :
    pcp018_odBoxOk 4
      ⟨5329, 5393, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_50 :
    pcp018_odBoxOk 4
      ⟨5393, 5457, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_51 :
    pcp018_odBoxOk 4
      ⟨5457, 5521, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_52 :
    pcp018_odBoxOk 4
      ⟨5521, 5585, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_53 :
    pcp018_odBoxOk 4
      ⟨5585, 5649, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_54 :
    pcp018_odBoxOk 4
      ⟨5649, 5713, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_55 :
    pcp018_odBoxOk 4
      ⟨5713, 5777, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_56 :
    pcp018_odBoxOk 4
      ⟨5777, 5841, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_57 :
    pcp018_odBoxOk 4
      ⟨5841, 5905, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_58 :
    pcp018_odBoxOk 4
      ⟨5905, 5969, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_59 :
    pcp018_odBoxOk 4
      ⟨5969, 6033, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_60 :
    pcp018_odBoxOk 4
      ⟨6033, 6097, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_61 :
    pcp018_odBoxOk 4
      ⟨6097, 6161, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_62 :
    pcp018_odBoxOk 4
      ⟨6161, 6225, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_63 :
    pcp018_odBoxOk 4
      ⟨6225, 6289, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_64 :
    pcp018_odBoxOk 4
      ⟨6289, 6353, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_65 :
    pcp018_odBoxOk 4
      ⟨6353, 6417, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_66 :
    pcp018_odBoxOk 4
      ⟨6417, 6545, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_67 :
    pcp018_odBoxOk 4
      ⟨6545, 6673, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_68 :
    pcp018_odBoxOk 4
      ⟨6673, 6801, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_69 :
    pcp018_odBoxOk 4
      ⟨6801, 6929, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_70 :
    pcp018_odBoxOk 4
      ⟨6929, 7057, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_71 :
    pcp018_odBoxOk 4
      ⟨7057, 7185, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_72 :
    pcp018_odBoxOk 4
      ⟨7185, 7313, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_73 :
    pcp018_odBoxOk 4
      ⟨7313, 7441, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_74 :
    pcp018_odBoxOk 4
      ⟨7441, 7569, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_75 :
    pcp018_odBoxOk 4
      ⟨7569, 7697, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_76 :
    pcp018_odBoxOk 4
      ⟨7697, 7825, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_77 :
    pcp018_odBoxOk 4
      ⟨7825, 7953, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_78 :
    pcp018_odBoxOk 4
      ⟨7953, 8081, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_79 :
    pcp018_odBoxOk 4
      ⟨8081, 8209, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_80 :
    pcp018_odBoxOk 4
      ⟨8209, 8337, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_81 :
    pcp018_odBoxOk 4
      ⟨8337, 8465, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_82 :
    pcp018_odBoxOk 4
      ⟨8465, 8593, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_83 :
    pcp018_odBoxOk 4
      ⟨8593, 8849, 512, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_84 :
    pcp018_odBoxOk 4
      ⟨8849, 9105, 512, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_85 :
    pcp018_odBoxOk 4
      ⟨9105, 9361, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_86 :
    pcp018_odBoxOk 4
      ⟨9361, 9617, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_87 :
    pcp018_odBoxOk 4
      ⟨9617, 9873, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_88 :
    pcp018_odBoxOk 4
      ⟨9873, 10129, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_89 :
    pcp018_odBoxOk 4
      ⟨10129, 10385, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_90 :
    pcp018_odBoxOk 4
      ⟨10385, 10641, 512, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_91 :
    pcp018_odBoxOk 4
      ⟨10641, 10897, 512, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_92 :
    pcp018_odBoxOk 4
      ⟨10897, 11153, 512, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_93 :
    pcp018_odBoxOk 4
      ⟨11153, 11409, 512, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_94 :
    pcp018_odBoxOk 4
      ⟨11409, 11665, 512, 26, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_95 :
    pcp018_odBoxOk 4
      ⟨11665, 11921, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_96 :
    pcp018_odBoxOk 4
      ⟨11921, 12177, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_97 :
    pcp018_odBoxOk 4
      ⟨12177, 12433, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_98 :
    pcp018_odBoxOk 4
      ⟨12433, 12945, 512, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_99 :
    pcp018_odBoxOk 4
      ⟨12945, 13457, 512, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_100 :
    pcp018_odBoxOk 4
      ⟨13457, 13969, 512, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_101 :
    pcp018_odBoxOk 4
      ⟨13969, 14481, 512, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_102 :
    pcp018_odBoxOk 4
      ⟨14481, 14993, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_103 :
    pcp018_odBoxOk 4
      ⟨14993, 15505, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_104 :
    pcp018_odBoxOk 4
      ⟨15505, 16017, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_105 :
    pcp018_odBoxOk 4
      ⟨16017, 16529, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_106 :
    pcp018_odBoxOk 4
      ⟨16529, 17041, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_107 :
    pcp018_odBoxOk 4
      ⟨17041, 17553, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_108 :
    pcp018_odBoxOk 4
      ⟨17553, 18065, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_109 :
    pcp018_odBoxOk 4
      ⟨18065, 18577, 512, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_110 :
    pcp018_odBoxOk 4
      ⟨18577, 19089, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_111 :
    pcp018_odBoxOk 4
      ⟨19089, 19601, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_112 :
    pcp018_odBoxOk 4
      ⟨19601, 20625, 512, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_113 :
    pcp018_odBoxOk 4
      ⟨20625, 21649, 512, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_114 :
    pcp018_odBoxOk 4
      ⟨21649, 22673, 512, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_115 :
    pcp018_odBoxOk 4
      ⟨45346, 47249, 1024, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od4_s1_116 :
    pcp018_odBoxOk 4
      ⟨47249, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp018_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨3259, 3261, 512, 48, 12, 1, false⟩, ⟨3261, 3265, 512, 42, 12, 1, false⟩,
   ⟨3265, 3273, 512, 42, 12, 1, false⟩, ⟨3273, 3281, 512, 42, 11, 1, false⟩,
   ⟨3281, 3297, 512, 42, 12, 1, false⟩, ⟨3297, 3313, 512, 42, 11, 1, false⟩,
   ⟨3313, 3329, 512, 42, 10, 1, false⟩, ⟨3329, 3345, 512, 42, 10, 1, false⟩,
   ⟨3345, 3361, 512, 42, 9, 1, false⟩, ⟨3361, 3377, 512, 42, 9, 1, false⟩,
   ⟨3377, 3409, 512, 42, 12, 1, false⟩, ⟨3409, 3441, 512, 42, 10, 1, false⟩,
   ⟨3441, 3473, 512, 42, 9, 1, false⟩, ⟨3473, 3505, 512, 42, 9, 1, false⟩,
   ⟨3505, 3537, 512, 42, 9, 1, false⟩, ⟨3537, 3569, 512, 42, 9, 1, false⟩,
   ⟨3569, 3601, 512, 42, 9, 1, false⟩, ⟨3601, 3633, 512, 41, 8, 1, false⟩,
   ⟨3633, 3665, 512, 41, 8, 1, false⟩, ⟨3665, 3697, 512, 41, 8, 1, false⟩,
   ⟨3697, 3729, 512, 41, 7, 1, false⟩, ⟨3729, 3761, 512, 41, 7, 1, false⟩,
   ⟨3761, 3793, 512, 41, 7, 1, false⟩, ⟨3793, 3825, 512, 41, 7, 1, false⟩,
   ⟨3825, 3857, 512, 41, 7, 1, false⟩, ⟨3857, 3889, 512, 41, 7, 1, false⟩,
   ⟨3889, 3921, 512, 41, 7, 1, false⟩, ⟨3921, 3985, 512, 41, 11, 1, false⟩,
   ⟨3985, 4049, 512, 41, 9, 1, false⟩, ⟨4049, 4113, 512, 41, 9, 1, false⟩,
   ⟨4113, 4177, 512, 40, 9, 1, false⟩, ⟨4177, 4241, 512, 40, 9, 1, false⟩,
   ⟨4241, 4305, 512, 40, 8, 1, false⟩, ⟨4305, 4369, 512, 40, 8, 1, false⟩,
   ⟨4369, 4433, 512, 40, 7, 1, false⟩, ⟨4433, 4497, 512, 40, 7, 1, false⟩,
   ⟨4497, 4561, 512, 40, 7, 1, false⟩, ⟨4561, 4625, 512, 40, 7, 1, false⟩,
   ⟨4625, 4689, 512, 39, 7, 1, false⟩, ⟨4689, 4753, 512, 39, 7, 1, false⟩,
   ⟨4753, 4817, 512, 39, 7, 1, false⟩, ⟨4817, 4881, 512, 39, 7, 1, false⟩,
   ⟨4881, 4945, 512, 39, 7, 1, false⟩, ⟨4945, 5009, 512, 39, 7, 1, false⟩,
   ⟨5009, 5073, 512, 39, 7, 1, false⟩, ⟨5073, 5137, 512, 39, 7, 1, false⟩,
   ⟨5137, 5201, 512, 38, 7, 1, false⟩, ⟨5201, 5265, 512, 38, 7, 1, false⟩,
   ⟨5265, 5329, 512, 38, 7, 1, false⟩, ⟨5329, 5393, 512, 38, 7, 1, false⟩,
   ⟨5393, 5457, 512, 38, 7, 1, false⟩, ⟨5457, 5521, 512, 38, 7, 1, false⟩,
   ⟨5521, 5585, 512, 38, 7, 1, false⟩, ⟨5585, 5649, 512, 38, 7, 1, false⟩,
   ⟨5649, 5713, 512, 37, 7, 1, false⟩, ⟨5713, 5777, 512, 37, 6, 1, false⟩,
   ⟨5777, 5841, 512, 37, 6, 1, false⟩, ⟨5841, 5905, 512, 37, 6, 1, false⟩,
   ⟨5905, 5969, 512, 37, 6, 1, false⟩, ⟨5969, 6033, 512, 37, 5, 1, false⟩]
def pcp018_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨6033, 6097, 512, 37, 5, 1, false⟩, ⟨6097, 6161, 512, 37, 5, 1, false⟩,
   ⟨6161, 6225, 512, 36, 5, 1, false⟩, ⟨6225, 6289, 512, 36, 5, 1, false⟩,
   ⟨6289, 6353, 512, 36, 5, 1, false⟩, ⟨6353, 6417, 512, 36, 5, 1, false⟩,
   ⟨6417, 6545, 512, 36, 8, 1, false⟩, ⟨6545, 6673, 512, 36, 7, 1, false⟩,
   ⟨6673, 6801, 512, 35, 7, 1, false⟩, ⟨6801, 6929, 512, 35, 7, 1, false⟩,
   ⟨6929, 7057, 512, 35, 6, 1, false⟩, ⟨7057, 7185, 512, 35, 5, 1, false⟩,
   ⟨7185, 7313, 512, 34, 5, 1, false⟩, ⟨7313, 7441, 512, 34, 5, 1, false⟩,
   ⟨7441, 7569, 512, 34, 5, 1, false⟩, ⟨7569, 7697, 512, 34, 5, 1, false⟩,
   ⟨7697, 7825, 512, 33, 5, 1, false⟩, ⟨7825, 7953, 512, 33, 5, 1, false⟩,
   ⟨7953, 8081, 512, 33, 5, 1, false⟩, ⟨8081, 8209, 512, 33, 5, 1, false⟩,
   ⟨8209, 8337, 512, 32, 5, 1, false⟩, ⟨8337, 8465, 512, 32, 5, 1, false⟩,
   ⟨8465, 8593, 512, 32, 5, 1, false⟩, ⟨8593, 8849, 512, 32, 7, 1, false⟩,
   ⟨8849, 9105, 512, 31, 6, 1, false⟩, ⟨9105, 9361, 512, 31, 5, 1, false⟩,
   ⟨9361, 9617, 512, 30, 5, 1, false⟩, ⟨9617, 9873, 512, 30, 5, 1, false⟩,
   ⟨9873, 10129, 512, 29, 5, 1, false⟩, ⟨10129, 10385, 512, 29, 5, 1, false⟩,
   ⟨10385, 10641, 512, 28, 5, 1, false⟩, ⟨10641, 10897, 512, 28, 5, 1, false⟩,
   ⟨10897, 11153, 512, 27, 5, 1, false⟩, ⟨11153, 11409, 512, 27, 4, 1, false⟩,
   ⟨11409, 11665, 512, 26, 4, 1, false⟩, ⟨11665, 11921, 512, 26, 6, 0, false⟩,
   ⟨11921, 12177, 512, 25, 5, 0, false⟩, ⟨12177, 12433, 512, 25, 5, 0, false⟩,
   ⟨12433, 12945, 512, 24, 6, 1, false⟩, ⟨12945, 13457, 512, 23, 5, 1, false⟩,
   ⟨13457, 13969, 512, 22, 5, 1, false⟩, ⟨13969, 14481, 512, 21, 6, 0, false⟩,
   ⟨14481, 14993, 512, 20, 5, 0, false⟩, ⟨14993, 15505, 512, 19, 5, 0, false⟩,
   ⟨15505, 16017, 512, 18, 5, 0, false⟩, ⟨16017, 16529, 512, 17, 5, 0, false⟩,
   ⟨16529, 17041, 512, 16, 5, 0, false⟩, ⟨17041, 17553, 512, 15, 4, 0, false⟩,
   ⟨17553, 18065, 512, 14, 4, 0, false⟩, ⟨18065, 18577, 512, 13, 4, 0, false⟩,
   ⟨18577, 19089, 512, 12, 4, 0, false⟩, ⟨19089, 19601, 512, 11, 4, 0, false⟩,
   ⟨19601, 20625, 512, 10, 7, 1, false⟩, ⟨20625, 21649, 512, 8, 6, 0, false⟩,
   ⟨21649, 22673, 512, 6, 5, 0, false⟩, ⟨45346, 47249, 1024, 4, 3, 0, false⟩,
   ⟨47249, 49152, 1024, 2, 2, 0, false⟩]
def pcp018_od4_s1_boxes : List OddFastBox :=
  pcp018_od4_s1_boxes_c0 ++ pcp018_od4_s1_boxes_c1
private theorem pcp018_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp018_pPos pcp018_pNeg pcp018_pPosCol pcp018_pNegCol
      20680 20736 52825 53200 40000 4 48 1 49152 1024
      6033 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp018_pPos pcp018_pNeg pcp018_pPosCol pcp018_pNegCol
      20680 20736 52825 53200 40000 4 48 1 49152 1024
      3259 512 (pcp018_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_59 <|
  hr
private theorem pcp018_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp018_pPos pcp018_pNeg pcp018_pPosCol pcp018_pNegCol
      20680 20736 52825 53200 40000 4 48 1 49152 1024
      6033 512 pcp018_od4_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od4_s1_116 <|
  checkOddSegFast_nil (by decide)
theorem pcp018_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp018_pPos pcp018_pNeg pcp018_pPosCol pcp018_pNegCol
      20680 20736 52825 53200 40000 4 48 1 49152 1024
      3259 512 pcp018_od4_s1_boxes = true :=
  pcp018_od4_s1_ok_s0 <|
  pcp018_od4_s1_ok_last

theorem pcp018_od4_s1 :
    OnRect 20680 20736 52825 53200 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp018_alpha 48 1 4
        3259 512 49152 1024) :=
  pcp018_oddSeg 4 3259 512 (by decide) 49152 1024 (by decide)
    pcp018_od4_s1_boxes rfl pcp018_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
