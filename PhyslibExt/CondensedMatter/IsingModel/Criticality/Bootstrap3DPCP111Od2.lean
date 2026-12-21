/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP111Core

/-!
# Parent Odd Continuum Chunk 2 for `[517/1000,324/625]x[5277/4000,2113/1600]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp111_od2_s0_0 :
    pcp111_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp111_od2_s0_1 :
    pcp111_odBoxOk 2
      ⟨49, 50, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp111_od2_s0_2 :
    pcp111_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp111_od2_s0_3 :
    pcp111_odBoxOk 2
      ⟨51, 52, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp111_od2_s0_4 :
    pcp111_odBoxOk 2
      ⟨104, 105, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp111_od2_s0_5 :
    pcp111_odBoxOk 2
      ⟨105, 106, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp111_od2_s0_6 :
    pcp111_odBoxOk 2
      ⟨106, 107, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp111_od2_s0_7 :
    pcp111_odBoxOk 2
      ⟨107, 108, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp111_od2_s0_8 :
    pcp111_odBoxOk 2
      ⟨216, 217, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp111_od2_s0_9 :
    pcp111_odBoxOk 2
      ⟨217, 218, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp111_od2_s0_10 :
    pcp111_odBoxOk 2
      ⟨218, 219, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp111_od2_s0_11 :
    pcp111_odBoxOk 2
      ⟨219, 220, 64, 45, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp111_od2_s0_12 :
    pcp111_odBoxOk 2
      ⟨440, 441, 128, 45, 17, 1, true⟩ = true := by
  decide +kernel
theorem pcp111_od2_s0_13 :
    pcp111_odBoxOk 2
      ⟨441, 442, 128, 45, 17, 4, true⟩ = true := by
  decide +kernel
theorem pcp111_od2_s0_14 :
    pcp111_odBoxOk 2
      ⟨884, 885, 256, 51, 19, 4, true⟩ = true := by
  decide +kernel
theorem pcp111_od2_s0_15 :
    pcp111_odBoxOk 2
      ⟨3540, 3541, 1024, 51, 18, 5, true⟩ = true := by
  decide +kernel
def pcp111_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 10, 1, true⟩, ⟨49, 50, 16, 45, 10, 1, true⟩, ⟨50, 51, 16, 45, 11, 1, true⟩,
   ⟨51, 52, 16, 45, 12, 1, true⟩, ⟨104, 105, 32, 45, 11, 1, true⟩,
   ⟨105, 106, 32, 45, 12, 1, true⟩, ⟨106, 107, 32, 45, 12, 1, true⟩,
   ⟨107, 108, 32, 45, 13, 1, true⟩, ⟨216, 217, 64, 45, 13, 1, true⟩,
   ⟨217, 218, 64, 45, 13, 1, true⟩, ⟨218, 219, 64, 45, 14, 1, true⟩,
   ⟨219, 220, 64, 45, 15, 4, true⟩, ⟨440, 441, 128, 45, 17, 1, true⟩,
   ⟨441, 442, 128, 45, 17, 4, true⟩, ⟨884, 885, 256, 51, 19, 4, true⟩,
   ⟨3540, 3541, 1024, 51, 18, 5, true⟩]
theorem pcp111_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp111_pPos pcp111_pNeg pcp111_pPosCol pcp111_pNegCol
      20680 20736 52770 52825 40000 2 48 1 3541 1024 48 16 pcp111_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp111_od2_s0 :
    OnRect 20680 20736 52770 52825 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp111_alpha 48 1 2
        48 16 3541 1024) :=
  pcp111_oddSeg 2 48 16 (by decide) 3541 1024 (by decide)
    pcp111_od2_s0_boxes rfl pcp111_od2_s0_ok

theorem pcp111_od2_s1_0 :
    pcp111_odBoxOk 2
      ⟨3557, 3559, 1024, 51, 17, 5, true⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_1 :
    pcp111_odBoxOk 2
      ⟨3559, 3563, 1024, 51, 17, 4, true⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_2 :
    pcp111_odBoxOk 2
      ⟨3563, 3571, 1024, 45, 17, 4, true⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_3 :
    pcp111_odBoxOk 2
      ⟨3571, 3579, 1024, 45, 17, 1, true⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_4 :
    pcp111_odBoxOk 2
      ⟨3579, 3595, 1024, 45, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_5 :
    pcp111_odBoxOk 2
      ⟨3595, 3603, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_6 :
    pcp111_odBoxOk 2
      ⟨3603, 3611, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_7 :
    pcp111_odBoxOk 2
      ⟨3611, 3619, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_8 :
    pcp111_odBoxOk 2
      ⟨3619, 3635, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_9 :
    pcp111_odBoxOk 2
      ⟨3635, 3651, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_10 :
    pcp111_odBoxOk 2
      ⟨3651, 3667, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_11 :
    pcp111_odBoxOk 2
      ⟨3667, 3683, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_12 :
    pcp111_odBoxOk 2
      ⟨3683, 3699, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_13 :
    pcp111_odBoxOk 2
      ⟨3699, 3715, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_14 :
    pcp111_odBoxOk 2
      ⟨3715, 3731, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_15 :
    pcp111_odBoxOk 2
      ⟨3731, 3763, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_16 :
    pcp111_odBoxOk 2
      ⟨3763, 3795, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_17 :
    pcp111_odBoxOk 2
      ⟨3795, 3827, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_18 :
    pcp111_odBoxOk 2
      ⟨3827, 3859, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_19 :
    pcp111_odBoxOk 2
      ⟨3859, 3891, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_20 :
    pcp111_odBoxOk 2
      ⟨3891, 3923, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_21 :
    pcp111_odBoxOk 2
      ⟨3923, 3955, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_22 :
    pcp111_odBoxOk 2
      ⟨3955, 3987, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_23 :
    pcp111_odBoxOk 2
      ⟨3987, 4019, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_24 :
    pcp111_odBoxOk 2
      ⟨4019, 4051, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_25 :
    pcp111_odBoxOk 2
      ⟨4051, 4083, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_26 :
    pcp111_odBoxOk 2
      ⟨4083, 4115, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_27 :
    pcp111_odBoxOk 2
      ⟨4115, 4147, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_28 :
    pcp111_odBoxOk 2
      ⟨4147, 4179, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_29 :
    pcp111_odBoxOk 2
      ⟨4179, 4211, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_30 :
    pcp111_odBoxOk 2
      ⟨4211, 4243, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_31 :
    pcp111_odBoxOk 2
      ⟨4243, 4275, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_32 :
    pcp111_odBoxOk 2
      ⟨4275, 4307, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_33 :
    pcp111_odBoxOk 2
      ⟨4307, 4339, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_34 :
    pcp111_odBoxOk 2
      ⟨4339, 4371, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_35 :
    pcp111_odBoxOk 2
      ⟨4371, 4403, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_36 :
    pcp111_odBoxOk 2
      ⟨4403, 4435, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_37 :
    pcp111_odBoxOk 2
      ⟨4435, 4467, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_38 :
    pcp111_odBoxOk 2
      ⟨4467, 4499, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_39 :
    pcp111_odBoxOk 2
      ⟨4499, 4531, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_40 :
    pcp111_odBoxOk 2
      ⟨4531, 4563, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_41 :
    pcp111_odBoxOk 2
      ⟨4563, 4595, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_42 :
    pcp111_odBoxOk 2
      ⟨4595, 4627, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_43 :
    pcp111_odBoxOk 2
      ⟨4627, 4643, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_44 :
    pcp111_odBoxOk 2
      ⟨4643, 4659, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_45 :
    pcp111_odBoxOk 2
      ⟨4659, 4675, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_46 :
    pcp111_odBoxOk 2
      ⟨4675, 4691, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_47 :
    pcp111_odBoxOk 2
      ⟨4691, 4707, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_48 :
    pcp111_odBoxOk 2
      ⟨4707, 4723, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_49 :
    pcp111_odBoxOk 2
      ⟨4723, 4739, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_50 :
    pcp111_odBoxOk 2
      ⟨4739, 4755, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_51 :
    pcp111_odBoxOk 2
      ⟨4755, 4763, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_52 :
    pcp111_odBoxOk 2
      ⟨4763, 4771, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_53 :
    pcp111_odBoxOk 2
      ⟨4771, 4779, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_54 :
    pcp111_odBoxOk 2
      ⟨4779, 4787, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_55 :
    pcp111_odBoxOk 2
      ⟨4787, 4803, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_56 :
    pcp111_odBoxOk 2
      ⟨4803, 4819, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_57 :
    pcp111_odBoxOk 2
      ⟨4819, 4835, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_58 :
    pcp111_odBoxOk 2
      ⟨4835, 4851, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_59 :
    pcp111_odBoxOk 2
      ⟨4851, 4867, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_60 :
    pcp111_odBoxOk 2
      ⟨4867, 4883, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_61 :
    pcp111_odBoxOk 2
      ⟨4883, 4899, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_62 :
    pcp111_odBoxOk 2
      ⟨4899, 4931, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_63 :
    pcp111_odBoxOk 2
      ⟨4931, 4963, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_64 :
    pcp111_odBoxOk 2
      ⟨4963, 4995, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_65 :
    pcp111_odBoxOk 2
      ⟨4995, 5027, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_66 :
    pcp111_odBoxOk 2
      ⟨5027, 5059, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_67 :
    pcp111_odBoxOk 2
      ⟨5059, 5091, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_68 :
    pcp111_odBoxOk 2
      ⟨5091, 5123, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_69 :
    pcp111_odBoxOk 2
      ⟨5123, 5187, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_70 :
    pcp111_odBoxOk 2
      ⟨5187, 5251, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_71 :
    pcp111_odBoxOk 2
      ⟨5251, 5315, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_72 :
    pcp111_odBoxOk 2
      ⟨5315, 5379, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_73 :
    pcp111_odBoxOk 2
      ⟨5379, 5443, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_74 :
    pcp111_odBoxOk 2
      ⟨5443, 5507, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_75 :
    pcp111_odBoxOk 2
      ⟨5507, 5571, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_76 :
    pcp111_odBoxOk 2
      ⟨5571, 5635, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_77 :
    pcp111_odBoxOk 2
      ⟨5635, 5699, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_78 :
    pcp111_odBoxOk 2
      ⟨5699, 5827, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_79 :
    pcp111_odBoxOk 2
      ⟨5827, 5955, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_80 :
    pcp111_odBoxOk 2
      ⟨5955, 6083, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_81 :
    pcp111_odBoxOk 2
      ⟨6083, 6211, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_82 :
    pcp111_odBoxOk 2
      ⟨6211, 6339, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_83 :
    pcp111_odBoxOk 2
      ⟨6339, 6467, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_84 :
    pcp111_odBoxOk 2
      ⟨6467, 6595, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_85 :
    pcp111_odBoxOk 2
      ⟨6595, 6723, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_86 :
    pcp111_odBoxOk 2
      ⟨6723, 6851, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_87 :
    pcp111_odBoxOk 2
      ⟨6851, 6979, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_88 :
    pcp111_odBoxOk 2
      ⟨6979, 7107, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_89 :
    pcp111_odBoxOk 2
      ⟨7107, 7363, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_90 :
    pcp111_odBoxOk 2
      ⟨7363, 7619, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_91 :
    pcp111_odBoxOk 2
      ⟨7619, 7875, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_92 :
    pcp111_odBoxOk 2
      ⟨7875, 8131, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_93 :
    pcp111_odBoxOk 2
      ⟨8131, 8387, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_94 :
    pcp111_odBoxOk 2
      ⟨8387, 8643, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_95 :
    pcp111_odBoxOk 2
      ⟨8643, 8899, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_96 :
    pcp111_odBoxOk 2
      ⟨8899, 9155, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_97 :
    pcp111_odBoxOk 2
      ⟨9155, 9411, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_98 :
    pcp111_odBoxOk 2
      ⟨9411, 9667, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_99 :
    pcp111_odBoxOk 2
      ⟨9667, 9923, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_100 :
    pcp111_odBoxOk 2
      ⟨9923, 10179, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_101 :
    pcp111_odBoxOk 2
      ⟨10179, 10435, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_102 :
    pcp111_odBoxOk 2
      ⟨10435, 10691, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_103 :
    pcp111_odBoxOk 2
      ⟨10691, 10947, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_104 :
    pcp111_odBoxOk 2
      ⟨10947, 11459, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_105 :
    pcp111_odBoxOk 2
      ⟨11459, 11971, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_106 :
    pcp111_odBoxOk 2
      ⟨11971, 12483, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_107 :
    pcp111_odBoxOk 2
      ⟨12483, 12995, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_108 :
    pcp111_odBoxOk 2
      ⟨12995, 13507, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_109 :
    pcp111_odBoxOk 2
      ⟨13507, 14019, 1024, 35, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_110 :
    pcp111_odBoxOk 2
      ⟨14019, 14531, 1024, 35, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_111 :
    pcp111_odBoxOk 2
      ⟨14531, 15043, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_112 :
    pcp111_odBoxOk 2
      ⟨15043, 15555, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_113 :
    pcp111_odBoxOk 2
      ⟨15555, 16067, 1024, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_114 :
    pcp111_odBoxOk 2
      ⟨16067, 16579, 1024, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_115 :
    pcp111_odBoxOk 2
      ⟨16579, 17603, 1024, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_116 :
    pcp111_odBoxOk 2
      ⟨17603, 18627, 1024, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_117 :
    pcp111_odBoxOk 2
      ⟨18627, 19651, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_118 :
    pcp111_odBoxOk 2
      ⟨19651, 20675, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_119 :
    pcp111_odBoxOk 2
      ⟨20675, 21699, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_120 :
    pcp111_odBoxOk 2
      ⟨21699, 22723, 1024, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_121 :
    pcp111_odBoxOk 2
      ⟨22723, 23747, 1024, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_122 :
    pcp111_odBoxOk 2
      ⟨23747, 24771, 1024, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_123 :
    pcp111_odBoxOk 2
      ⟨24771, 25795, 1024, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_124 :
    pcp111_odBoxOk 2
      ⟨25795, 27843, 1024, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_125 :
    pcp111_odBoxOk 2
      ⟨27843, 29891, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_126 :
    pcp111_odBoxOk 2
      ⟨29891, 31939, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_127 :
    pcp111_odBoxOk 2
      ⟨31939, 33987, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_128 :
    pcp111_odBoxOk 2
      ⟨33987, 36035, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_129 :
    pcp111_odBoxOk 2
      ⟨36035, 38083, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_130 :
    pcp111_odBoxOk 2
      ⟨38083, 40131, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_131 :
    pcp111_odBoxOk 2
      ⟨40131, 42179, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_132 :
    pcp111_odBoxOk 2
      ⟨42179, 46275, 1024, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od2_s1_133 :
    pcp111_odBoxOk 2
      ⟨46275, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp111_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨3557, 3559, 1024, 51, 17, 5, true⟩, ⟨3559, 3563, 1024, 51, 17, 4, true⟩,
   ⟨3563, 3571, 1024, 45, 17, 4, true⟩, ⟨3571, 3579, 1024, 45, 17, 1, true⟩,
   ⟨3579, 3595, 1024, 45, 16, 4, true⟩, ⟨3595, 3603, 1024, 45, 14, 1, false⟩,
   ⟨3603, 3611, 1024, 45, 13, 1, false⟩, ⟨3611, 3619, 1024, 45, 13, 1, false⟩,
   ⟨3619, 3635, 1024, 45, 15, 1, false⟩, ⟨3635, 3651, 1024, 45, 13, 1, false⟩,
   ⟨3651, 3667, 1024, 45, 13, 1, false⟩, ⟨3667, 3683, 1024, 45, 12, 1, false⟩,
   ⟨3683, 3699, 1024, 45, 12, 1, false⟩, ⟨3699, 3715, 1024, 45, 12, 1, false⟩,
   ⟨3715, 3731, 1024, 45, 11, 1, false⟩, ⟨3731, 3763, 1024, 45, 13, 1, false⟩,
   ⟨3763, 3795, 1024, 45, 12, 1, false⟩, ⟨3795, 3827, 1024, 45, 12, 1, false⟩,
   ⟨3827, 3859, 1024, 45, 11, 1, false⟩, ⟨3859, 3891, 1024, 45, 11, 1, false⟩,
   ⟨3891, 3923, 1024, 45, 11, 1, false⟩, ⟨3923, 3955, 1024, 45, 11, 1, false⟩,
   ⟨3955, 3987, 1024, 45, 11, 1, false⟩, ⟨3987, 4019, 1024, 45, 11, 1, false⟩,
   ⟨4019, 4051, 1024, 45, 11, 1, false⟩, ⟨4051, 4083, 1024, 45, 11, 1, false⟩,
   ⟨4083, 4115, 1024, 45, 11, 1, false⟩, ⟨4115, 4147, 1024, 44, 11, 1, false⟩,
   ⟨4147, 4179, 1024, 44, 11, 1, false⟩, ⟨4179, 4211, 1024, 44, 11, 1, false⟩,
   ⟨4211, 4243, 1024, 44, 11, 1, false⟩, ⟨4243, 4275, 1024, 44, 11, 1, false⟩,
   ⟨4275, 4307, 1024, 44, 11, 1, false⟩, ⟨4307, 4339, 1024, 44, 11, 1, false⟩,
   ⟨4339, 4371, 1024, 44, 11, 1, false⟩, ⟨4371, 4403, 1024, 44, 11, 1, false⟩,
   ⟨4403, 4435, 1024, 44, 11, 1, false⟩, ⟨4435, 4467, 1024, 44, 11, 1, false⟩,
   ⟨4467, 4499, 1024, 44, 11, 1, false⟩, ⟨4499, 4531, 1024, 44, 12, 1, false⟩,
   ⟨4531, 4563, 1024, 44, 12, 1, false⟩, ⟨4563, 4595, 1024, 44, 13, 1, false⟩,
   ⟨4595, 4627, 1024, 44, 14, 1, false⟩, ⟨4627, 4643, 1024, 44, 12, 1, false⟩,
   ⟨4643, 4659, 1024, 44, 12, 1, false⟩, ⟨4659, 4675, 1024, 44, 12, 1, false⟩,
   ⟨4675, 4691, 1024, 44, 13, 1, false⟩, ⟨4691, 4707, 1024, 44, 13, 1, false⟩,
   ⟨4707, 4723, 1024, 44, 13, 1, false⟩, ⟨4723, 4739, 1024, 44, 14, 1, false⟩,
   ⟨4739, 4755, 1024, 44, 15, 1, false⟩, ⟨4755, 4763, 1024, 44, 13, 1, false⟩,
   ⟨4763, 4771, 1024, 44, 13, 1, false⟩, ⟨4771, 4779, 1024, 44, 13, 1, false⟩,
   ⟨4779, 4787, 1024, 44, 13, 1, false⟩, ⟨4787, 4803, 1024, 44, 16, 1, false⟩,
   ⟨4803, 4819, 1024, 44, 14, 1, false⟩, ⟨4819, 4835, 1024, 44, 13, 1, false⟩,
   ⟨4835, 4851, 1024, 44, 13, 1, false⟩, ⟨4851, 4867, 1024, 44, 13, 1, false⟩]
def pcp111_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨4867, 4883, 1024, 44, 12, 1, false⟩, ⟨4883, 4899, 1024, 44, 12, 1, false⟩,
   ⟨4899, 4931, 1024, 44, 14, 1, false⟩, ⟨4931, 4963, 1024, 44, 12, 1, false⟩,
   ⟨4963, 4995, 1024, 44, 11, 1, false⟩, ⟨4995, 5027, 1024, 44, 11, 1, false⟩,
   ⟨5027, 5059, 1024, 44, 11, 1, false⟩, ⟨5059, 5091, 1024, 44, 10, 1, false⟩,
   ⟨5091, 5123, 1024, 44, 10, 1, false⟩, ⟨5123, 5187, 1024, 43, 12, 1, false⟩,
   ⟨5187, 5251, 1024, 43, 11, 1, false⟩, ⟨5251, 5315, 1024, 43, 10, 1, false⟩,
   ⟨5315, 5379, 1024, 43, 9, 1, false⟩, ⟨5379, 5443, 1024, 43, 9, 1, false⟩,
   ⟨5443, 5507, 1024, 43, 9, 1, false⟩, ⟨5507, 5571, 1024, 43, 9, 1, false⟩,
   ⟨5571, 5635, 1024, 43, 9, 1, false⟩, ⟨5635, 5699, 1024, 43, 8, 1, false⟩,
   ⟨5699, 5827, 1024, 43, 10, 1, false⟩, ⟨5827, 5955, 1024, 43, 9, 1, false⟩,
   ⟨5955, 6083, 1024, 43, 9, 1, false⟩, ⟨6083, 6211, 1024, 43, 8, 1, false⟩,
   ⟨6211, 6339, 1024, 42, 8, 1, false⟩, ⟨6339, 6467, 1024, 42, 7, 1, false⟩,
   ⟨6467, 6595, 1024, 42, 7, 1, false⟩, ⟨6595, 6723, 1024, 42, 7, 1, false⟩,
   ⟨6723, 6851, 1024, 42, 7, 1, false⟩, ⟨6851, 6979, 1024, 42, 7, 1, false⟩,
   ⟨6979, 7107, 1024, 42, 7, 1, false⟩, ⟨7107, 7363, 1024, 42, 9, 1, false⟩,
   ⟨7363, 7619, 1024, 41, 8, 1, false⟩, ⟨7619, 7875, 1024, 41, 7, 1, false⟩,
   ⟨7875, 8131, 1024, 41, 7, 1, false⟩, ⟨8131, 8387, 1024, 41, 7, 1, false⟩,
   ⟨8387, 8643, 1024, 40, 7, 1, false⟩, ⟨8643, 8899, 1024, 40, 6, 1, false⟩,
   ⟨8899, 9155, 1024, 40, 6, 1, false⟩, ⟨9155, 9411, 1024, 40, 6, 1, false⟩,
   ⟨9411, 9667, 1024, 39, 6, 1, false⟩, ⟨9667, 9923, 1024, 39, 5, 1, false⟩,
   ⟨9923, 10179, 1024, 39, 5, 1, false⟩, ⟨10179, 10435, 1024, 39, 5, 1, false⟩,
   ⟨10435, 10691, 1024, 38, 5, 1, false⟩, ⟨10691, 10947, 1024, 38, 5, 1, false⟩,
   ⟨10947, 11459, 1024, 38, 7, 1, false⟩, ⟨11459, 11971, 1024, 37, 7, 1, false⟩,
   ⟨11971, 12483, 1024, 37, 6, 1, false⟩, ⟨12483, 12995, 1024, 36, 6, 1, false⟩,
   ⟨12995, 13507, 1024, 36, 5, 1, false⟩, ⟨13507, 14019, 1024, 35, 7, 0, false⟩,
   ⟨14019, 14531, 1024, 35, 6, 0, false⟩, ⟨14531, 15043, 1024, 34, 5, 0, false⟩,
   ⟨15043, 15555, 1024, 34, 5, 0, false⟩, ⟨15555, 16067, 1024, 33, 5, 0, false⟩,
   ⟨16067, 16579, 1024, 33, 5, 0, false⟩, ⟨16579, 17603, 1024, 32, 7, 1, false⟩,
   ⟨17603, 18627, 1024, 31, 6, 0, false⟩, ⟨18627, 19651, 1024, 30, 5, 0, false⟩,
   ⟨19651, 20675, 1024, 29, 5, 0, false⟩, ⟨20675, 21699, 1024, 28, 5, 0, false⟩]
def pcp111_od2_s1_boxes_c2 : List OddFastBox :=
  [⟨21699, 22723, 1024, 27, 4, 0, false⟩, ⟨22723, 23747, 1024, 26, 4, 0, false⟩,
   ⟨23747, 24771, 1024, 25, 4, 0, false⟩, ⟨24771, 25795, 1024, 24, 4, 0, false⟩,
   ⟨25795, 27843, 1024, 23, 6, 0, false⟩, ⟨27843, 29891, 1024, 21, 5, 0, false⟩,
   ⟨29891, 31939, 1024, 19, 5, 0, false⟩, ⟨31939, 33987, 1024, 17, 5, 0, false⟩,
   ⟨33987, 36035, 1024, 15, 4, 0, false⟩, ⟨36035, 38083, 1024, 13, 4, 0, false⟩,
   ⟨38083, 40131, 1024, 11, 4, 0, false⟩, ⟨40131, 42179, 1024, 9, 4, 0, false⟩,
   ⟨42179, 46275, 1024, 7, 6, 0, false⟩, ⟨46275, 49152, 1024, 3, 3, 0, false⟩]
def pcp111_od2_s1_boxes : List OddFastBox :=
  pcp111_od2_s1_boxes_c0 ++ pcp111_od2_s1_boxes_c1 ++ pcp111_od2_s1_boxes_c2
private theorem pcp111_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp111_pPos pcp111_pNeg pcp111_pPosCol pcp111_pNegCol
      20680 20736 52770 52825 40000 2 48 1 49152 1024
      4867 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp111_pPos pcp111_pNeg pcp111_pPosCol pcp111_pNegCol
      20680 20736 52770 52825 40000 2 48 1 49152 1024
      3557 1024 (pcp111_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_59 <|
  hr
private theorem pcp111_od2_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp111_pPos pcp111_pNeg pcp111_pPosCol pcp111_pNegCol
      20680 20736 52770 52825 40000 2 48 1 49152 1024
      21699 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp111_pPos pcp111_pNeg pcp111_pPosCol pcp111_pNegCol
      20680 20736 52770 52825 40000 2 48 1 49152 1024
      4867 1024 (pcp111_od2_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_119 <|
  hr
private theorem pcp111_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp111_pPos pcp111_pNeg pcp111_pPosCol pcp111_pNegCol
      20680 20736 52770 52825 40000 2 48 1 49152 1024
      21699 1024 pcp111_od2_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od2_s1_133 <|
  checkOddSegFast_nil (by decide)
theorem pcp111_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp111_pPos pcp111_pNeg pcp111_pPosCol pcp111_pNegCol
      20680 20736 52770 52825 40000 2 48 1 49152 1024
      3557 1024 pcp111_od2_s1_boxes = true :=
  pcp111_od2_s1_ok_s0 <|
  pcp111_od2_s1_ok_s1 <|
  pcp111_od2_s1_ok_last

theorem pcp111_od2_s1 :
    OnRect 20680 20736 52770 52825 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp111_alpha 48 1 2
        3557 1024 49152 1024) :=
  pcp111_oddSeg 2 3557 1024 (by decide) 49152 1024 (by decide)
    pcp111_od2_s1_boxes rfl pcp111_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
