/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP047Core

/-!
# Parent Odd Continuum Chunk 4 for `[517/1000,324/625]x[5553/4000,2783/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp047_od4_s0_0 :
    pcp047_odBoxOk 4
      ⟨80, 81, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp047_od4_s0_1 :
    pcp047_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od4_s0_2 :
    pcp047_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od4_s0_3 :
    pcp047_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od4_s0_4 :
    pcp047_odBoxOk 4
      ⟨42, 43, 8, 43, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp047_od4_s0_5 :
    pcp047_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od4_s0_6 :
    pcp047_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od4_s0_7 :
    pcp047_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s0_8 :
    pcp047_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s0_9 :
    pcp047_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s0_10 :
    pcp047_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s0_11 :
    pcp047_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s0_12 :
    pcp047_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s0_13 :
    pcp047_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s0_14 :
    pcp047_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s0_15 :
    pcp047_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s0_16 :
    pcp047_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s0_17 :
    pcp047_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s0_18 :
    pcp047_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s0_19 :
    pcp047_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s0_20 :
    pcp047_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s0_21 :
    pcp047_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s0_22 :
    pcp047_odBoxOk 4
      ⟨776, 777, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s0_23 :
    pcp047_odBoxOk 4
      ⟨777, 778, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s0_24 :
    pcp047_odBoxOk 4
      ⟨778, 779, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s0_25 :
    pcp047_odBoxOk 4
      ⟨3116, 3117, 512, 48, 17, 2, false⟩ = true := by
  decide +kernel
def pcp047_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 12, 4, true⟩, ⟨81, 82, 16, 43, 10, 1, true⟩, ⟨82, 83, 16, 43, 9, 1, true⟩,
   ⟨83, 84, 16, 43, 9, 1, true⟩, ⟨42, 43, 8, 43, 12, 4, true⟩, ⟨86, 87, 16, 43, 9, 1, true⟩,
   ⟨87, 88, 16, 43, 9, 1, true⟩, ⟨88, 89, 16, 43, 10, 1, false⟩, ⟨89, 90, 16, 43, 10, 1, false⟩,
   ⟨90, 91, 16, 43, 10, 1, false⟩, ⟨91, 92, 16, 43, 11, 1, false⟩, ⟨92, 93, 16, 43, 11, 1, false⟩,
   ⟨186, 187, 32, 43, 10, 1, false⟩, ⟨187, 188, 32, 43, 10, 1, false⟩,
   ⟨188, 189, 32, 43, 10, 1, false⟩, ⟨189, 190, 32, 43, 11, 1, false⟩,
   ⟨190, 191, 32, 43, 11, 1, false⟩, ⟨191, 192, 32, 43, 12, 1, false⟩,
   ⟨384, 385, 64, 42, 11, 1, false⟩, ⟨385, 386, 64, 42, 11, 1, false⟩,
   ⟨386, 387, 64, 42, 12, 1, false⟩, ⟨387, 388, 64, 42, 13, 1, false⟩,
   ⟨776, 777, 128, 42, 12, 1, false⟩, ⟨777, 778, 128, 42, 13, 1, false⟩,
   ⟨778, 779, 128, 42, 16, 1, false⟩, ⟨3116, 3117, 512, 48, 17, 2, false⟩]
theorem pcp047_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 4 48 1 3117 512 80 16 pcp047_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s0_25 <|
  checkOddSegFast_nil (by decide)

theorem pcp047_od4_s0 :
    OnRect 10340 10368 27765 27830 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp047_alpha 48 1 4
        80 16 3117 512) :=
  pcp047_oddSeg 4 80 16 (by decide) 3117 512 (by decide)
    pcp047_od4_s0_boxes rfl pcp047_od4_s0_ok

theorem pcp047_od4_s1_0 :
    pcp047_odBoxOk 4
      ⟨3165, 3167, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_1 :
    pcp047_odBoxOk 4
      ⟨3167, 3171, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_2 :
    pcp047_odBoxOk 4
      ⟨3171, 3179, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_3 :
    pcp047_odBoxOk 4
      ⟨3179, 3187, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_4 :
    pcp047_odBoxOk 4
      ⟨3187, 3195, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_5 :
    pcp047_odBoxOk 4
      ⟨3195, 3211, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_6 :
    pcp047_odBoxOk 4
      ⟨3211, 3227, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_7 :
    pcp047_odBoxOk 4
      ⟨3227, 3243, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_8 :
    pcp047_odBoxOk 4
      ⟨3243, 3259, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_9 :
    pcp047_odBoxOk 4
      ⟨3259, 3275, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_10 :
    pcp047_odBoxOk 4
      ⟨3275, 3291, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_11 :
    pcp047_odBoxOk 4
      ⟨3291, 3323, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_12 :
    pcp047_odBoxOk 4
      ⟨3323, 3355, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_13 :
    pcp047_odBoxOk 4
      ⟨3355, 3387, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_14 :
    pcp047_odBoxOk 4
      ⟨3387, 3419, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_15 :
    pcp047_odBoxOk 4
      ⟨3419, 3451, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_16 :
    pcp047_odBoxOk 4
      ⟨3451, 3483, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_17 :
    pcp047_odBoxOk 4
      ⟨3483, 3515, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_18 :
    pcp047_odBoxOk 4
      ⟨3515, 3547, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_19 :
    pcp047_odBoxOk 4
      ⟨3547, 3579, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_20 :
    pcp047_odBoxOk 4
      ⟨3579, 3611, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_21 :
    pcp047_odBoxOk 4
      ⟨3611, 3643, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_22 :
    pcp047_odBoxOk 4
      ⟨3643, 3675, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_23 :
    pcp047_odBoxOk 4
      ⟨3675, 3739, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_24 :
    pcp047_odBoxOk 4
      ⟨3739, 3803, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_25 :
    pcp047_odBoxOk 4
      ⟨3803, 3867, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_26 :
    pcp047_odBoxOk 4
      ⟨3867, 3931, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_27 :
    pcp047_odBoxOk 4
      ⟨3931, 3995, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_28 :
    pcp047_odBoxOk 4
      ⟨3995, 4059, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_29 :
    pcp047_odBoxOk 4
      ⟨4059, 4123, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_30 :
    pcp047_odBoxOk 4
      ⟨4123, 4187, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_31 :
    pcp047_odBoxOk 4
      ⟨4187, 4251, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_32 :
    pcp047_odBoxOk 4
      ⟨4251, 4315, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_33 :
    pcp047_odBoxOk 4
      ⟨4315, 4379, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_34 :
    pcp047_odBoxOk 4
      ⟨4379, 4443, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_35 :
    pcp047_odBoxOk 4
      ⟨4443, 4507, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_36 :
    pcp047_odBoxOk 4
      ⟨4507, 4571, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_37 :
    pcp047_odBoxOk 4
      ⟨4571, 4635, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_38 :
    pcp047_odBoxOk 4
      ⟨4635, 4699, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_39 :
    pcp047_odBoxOk 4
      ⟨4699, 4763, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_40 :
    pcp047_odBoxOk 4
      ⟨4763, 4827, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_41 :
    pcp047_odBoxOk 4
      ⟨4827, 4891, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_42 :
    pcp047_odBoxOk 4
      ⟨4891, 4923, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_43 :
    pcp047_odBoxOk 4
      ⟨4923, 4955, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_44 :
    pcp047_odBoxOk 4
      ⟨4955, 4987, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_45 :
    pcp047_odBoxOk 4
      ⟨4987, 5019, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_46 :
    pcp047_odBoxOk 4
      ⟨5019, 5051, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_47 :
    pcp047_odBoxOk 4
      ⟨5051, 5083, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_48 :
    pcp047_odBoxOk 4
      ⟨5083, 5115, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_49 :
    pcp047_odBoxOk 4
      ⟨5115, 5147, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_50 :
    pcp047_odBoxOk 4
      ⟨5147, 5179, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_51 :
    pcp047_odBoxOk 4
      ⟨5179, 5211, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_52 :
    pcp047_odBoxOk 4
      ⟨5211, 5243, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_53 :
    pcp047_odBoxOk 4
      ⟨5243, 5275, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_54 :
    pcp047_odBoxOk 4
      ⟨5275, 5307, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_55 :
    pcp047_odBoxOk 4
      ⟨5307, 5339, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_56 :
    pcp047_odBoxOk 4
      ⟨5339, 5371, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_57 :
    pcp047_odBoxOk 4
      ⟨5371, 5403, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_58 :
    pcp047_odBoxOk 4
      ⟨5403, 5435, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_59 :
    pcp047_odBoxOk 4
      ⟨5435, 5467, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_60 :
    pcp047_odBoxOk 4
      ⟨5467, 5499, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_61 :
    pcp047_odBoxOk 4
      ⟨5499, 5531, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_62 :
    pcp047_odBoxOk 4
      ⟨5531, 5563, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_63 :
    pcp047_odBoxOk 4
      ⟨5563, 5595, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_64 :
    pcp047_odBoxOk 4
      ⟨5595, 5627, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_65 :
    pcp047_odBoxOk 4
      ⟨5627, 5659, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_66 :
    pcp047_odBoxOk 4
      ⟨5659, 5691, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_67 :
    pcp047_odBoxOk 4
      ⟨5691, 5723, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_68 :
    pcp047_odBoxOk 4
      ⟨5723, 5755, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_69 :
    pcp047_odBoxOk 4
      ⟨5755, 5787, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_70 :
    pcp047_odBoxOk 4
      ⟨5787, 5819, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_71 :
    pcp047_odBoxOk 4
      ⟨5819, 5851, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_72 :
    pcp047_odBoxOk 4
      ⟨5851, 5883, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_73 :
    pcp047_odBoxOk 4
      ⟨5883, 5915, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_74 :
    pcp047_odBoxOk 4
      ⟨5915, 5947, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_75 :
    pcp047_odBoxOk 4
      ⟨5947, 5979, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_76 :
    pcp047_odBoxOk 4
      ⟨5979, 6011, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_77 :
    pcp047_odBoxOk 4
      ⟨6011, 6075, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_78 :
    pcp047_odBoxOk 4
      ⟨6075, 6139, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_79 :
    pcp047_odBoxOk 4
      ⟨6139, 6203, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_80 :
    pcp047_odBoxOk 4
      ⟨6203, 6267, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_81 :
    pcp047_odBoxOk 4
      ⟨6267, 6331, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_82 :
    pcp047_odBoxOk 4
      ⟨6331, 6395, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_83 :
    pcp047_odBoxOk 4
      ⟨6395, 6459, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_84 :
    pcp047_odBoxOk 4
      ⟨6459, 6523, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_85 :
    pcp047_odBoxOk 4
      ⟨6523, 6587, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_86 :
    pcp047_odBoxOk 4
      ⟨6587, 6651, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_87 :
    pcp047_odBoxOk 4
      ⟨6651, 6715, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_88 :
    pcp047_odBoxOk 4
      ⟨6715, 6779, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_89 :
    pcp047_odBoxOk 4
      ⟨6779, 6843, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_90 :
    pcp047_odBoxOk 4
      ⟨6843, 6971, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_91 :
    pcp047_odBoxOk 4
      ⟨6971, 7099, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_92 :
    pcp047_odBoxOk 4
      ⟨7099, 7227, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_93 :
    pcp047_odBoxOk 4
      ⟨7227, 7355, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_94 :
    pcp047_odBoxOk 4
      ⟨7355, 7483, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_95 :
    pcp047_odBoxOk 4
      ⟨7483, 7611, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_96 :
    pcp047_odBoxOk 4
      ⟨7611, 7739, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_97 :
    pcp047_odBoxOk 4
      ⟨7739, 7867, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_98 :
    pcp047_odBoxOk 4
      ⟨7867, 7995, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_99 :
    pcp047_odBoxOk 4
      ⟨7995, 8123, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_100 :
    pcp047_odBoxOk 4
      ⟨8123, 8251, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_101 :
    pcp047_odBoxOk 4
      ⟨8251, 8379, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_102 :
    pcp047_odBoxOk 4
      ⟨8379, 8507, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_103 :
    pcp047_odBoxOk 4
      ⟨8507, 8635, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_104 :
    pcp047_odBoxOk 4
      ⟨8635, 8891, 512, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_105 :
    pcp047_odBoxOk 4
      ⟨8891, 9147, 512, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_106 :
    pcp047_odBoxOk 4
      ⟨9147, 9403, 512, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_107 :
    pcp047_odBoxOk 4
      ⟨9403, 9659, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_108 :
    pcp047_odBoxOk 4
      ⟨9659, 9915, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_109 :
    pcp047_odBoxOk 4
      ⟨9915, 10171, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_110 :
    pcp047_odBoxOk 4
      ⟨10171, 10427, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_111 :
    pcp047_odBoxOk 4
      ⟨10427, 10683, 512, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_112 :
    pcp047_odBoxOk 4
      ⟨10683, 10939, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_113 :
    pcp047_odBoxOk 4
      ⟨10939, 11195, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_114 :
    pcp047_odBoxOk 4
      ⟨11195, 11451, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_115 :
    pcp047_odBoxOk 4
      ⟨11451, 11707, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_116 :
    pcp047_odBoxOk 4
      ⟨11707, 11963, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_117 :
    pcp047_odBoxOk 4
      ⟨11963, 12219, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_118 :
    pcp047_odBoxOk 4
      ⟨12219, 12475, 512, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_119 :
    pcp047_odBoxOk 4
      ⟨12475, 12731, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_120 :
    pcp047_odBoxOk 4
      ⟨12731, 13243, 512, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_121 :
    pcp047_odBoxOk 4
      ⟨13243, 13755, 512, 23, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_122 :
    pcp047_odBoxOk 4
      ⟨13755, 14267, 512, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_123 :
    pcp047_odBoxOk 4
      ⟨14267, 14779, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_124 :
    pcp047_odBoxOk 4
      ⟨14779, 15291, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_125 :
    pcp047_odBoxOk 4
      ⟨15291, 15803, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_126 :
    pcp047_odBoxOk 4
      ⟨15803, 16315, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_127 :
    pcp047_odBoxOk 4
      ⟨16315, 16827, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_128 :
    pcp047_odBoxOk 4
      ⟨16827, 17339, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_129 :
    pcp047_odBoxOk 4
      ⟨17339, 17851, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_130 :
    pcp047_odBoxOk 4
      ⟨17851, 18363, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_131 :
    pcp047_odBoxOk 4
      ⟨18363, 18875, 512, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_132 :
    pcp047_odBoxOk 4
      ⟨18875, 19387, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_133 :
    pcp047_odBoxOk 4
      ⟨19387, 19899, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_134 :
    pcp047_odBoxOk 4
      ⟨19899, 20411, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_135 :
    pcp047_odBoxOk 4
      ⟨20411, 20923, 512, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_136 :
    pcp047_odBoxOk 4
      ⟨20923, 21947, 512, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_137 :
    pcp047_odBoxOk 4
      ⟨21947, 22971, 512, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_138 :
    pcp047_odBoxOk 4
      ⟨45942, 47547, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od4_s1_139 :
    pcp047_odBoxOk 4
      ⟨47547, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp047_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨3165, 3167, 512, 48, 14, 1, false⟩, ⟨3167, 3171, 512, 42, 13, 1, false⟩,
   ⟨3171, 3179, 512, 42, 14, 1, false⟩, ⟨3179, 3187, 512, 42, 12, 1, false⟩,
   ⟨3187, 3195, 512, 42, 11, 1, false⟩, ⟨3195, 3211, 512, 42, 15, 1, false⟩,
   ⟨3211, 3227, 512, 42, 11, 1, false⟩, ⟨3227, 3243, 512, 42, 11, 1, false⟩,
   ⟨3243, 3259, 512, 42, 10, 1, false⟩, ⟨3259, 3275, 512, 42, 10, 1, false⟩,
   ⟨3275, 3291, 512, 42, 9, 1, false⟩, ⟨3291, 3323, 512, 42, 12, 1, false⟩,
   ⟨3323, 3355, 512, 42, 10, 1, false⟩, ⟨3355, 3387, 512, 42, 10, 1, false⟩,
   ⟨3387, 3419, 512, 42, 9, 1, false⟩, ⟨3419, 3451, 512, 42, 9, 1, false⟩,
   ⟨3451, 3483, 512, 42, 9, 1, false⟩, ⟨3483, 3515, 512, 42, 8, 1, false⟩,
   ⟨3515, 3547, 512, 42, 8, 1, false⟩, ⟨3547, 3579, 512, 42, 8, 1, false⟩,
   ⟨3579, 3611, 512, 42, 8, 1, false⟩, ⟨3611, 3643, 512, 41, 8, 1, false⟩,
   ⟨3643, 3675, 512, 41, 8, 1, false⟩, ⟨3675, 3739, 512, 41, 10, 1, false⟩,
   ⟨3739, 3803, 512, 41, 9, 1, false⟩, ⟨3803, 3867, 512, 41, 9, 1, false⟩,
   ⟨3867, 3931, 512, 41, 9, 1, false⟩, ⟨3931, 3995, 512, 41, 8, 1, false⟩,
   ⟨3995, 4059, 512, 41, 8, 1, false⟩, ⟨4059, 4123, 512, 41, 8, 1, false⟩,
   ⟨4123, 4187, 512, 40, 8, 1, false⟩, ⟨4187, 4251, 512, 40, 8, 1, false⟩,
   ⟨4251, 4315, 512, 40, 8, 1, false⟩, ⟨4315, 4379, 512, 40, 8, 1, false⟩,
   ⟨4379, 4443, 512, 40, 8, 1, false⟩, ⟨4443, 4507, 512, 40, 8, 1, false⟩,
   ⟨4507, 4571, 512, 40, 8, 1, false⟩, ⟨4571, 4635, 512, 40, 8, 1, false⟩,
   ⟨4635, 4699, 512, 39, 8, 1, false⟩, ⟨4699, 4763, 512, 39, 9, 1, false⟩,
   ⟨4763, 4827, 512, 39, 9, 1, false⟩, ⟨4827, 4891, 512, 39, 9, 1, false⟩,
   ⟨4891, 4923, 512, 39, 7, 1, false⟩, ⟨4923, 4955, 512, 39, 7, 1, false⟩,
   ⟨4955, 4987, 512, 39, 7, 1, false⟩, ⟨4987, 5019, 512, 39, 7, 1, false⟩,
   ⟨5019, 5051, 512, 39, 7, 1, false⟩, ⟨5051, 5083, 512, 39, 7, 1, false⟩,
   ⟨5083, 5115, 512, 39, 7, 1, false⟩, ⟨5115, 5147, 512, 39, 7, 1, false⟩,
   ⟨5147, 5179, 512, 38, 8, 1, false⟩, ⟨5179, 5211, 512, 38, 8, 1, false⟩,
   ⟨5211, 5243, 512, 38, 8, 1, false⟩, ⟨5243, 5275, 512, 38, 8, 1, false⟩,
   ⟨5275, 5307, 512, 38, 8, 1, false⟩, ⟨5307, 5339, 512, 38, 9, 1, false⟩,
   ⟨5339, 5371, 512, 38, 9, 1, false⟩, ⟨5371, 5403, 512, 38, 9, 1, false⟩,
   ⟨5403, 5435, 512, 38, 9, 1, false⟩, ⟨5435, 5467, 512, 38, 9, 1, false⟩]
def pcp047_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨5467, 5499, 512, 38, 9, 1, false⟩, ⟨5499, 5531, 512, 38, 9, 1, false⟩,
   ⟨5531, 5563, 512, 38, 9, 1, false⟩, ⟨5563, 5595, 512, 38, 9, 1, false⟩,
   ⟨5595, 5627, 512, 38, 9, 1, false⟩, ⟨5627, 5659, 512, 38, 9, 1, false⟩,
   ⟨5659, 5691, 512, 37, 9, 1, false⟩, ⟨5691, 5723, 512, 37, 9, 1, false⟩,
   ⟨5723, 5755, 512, 37, 8, 1, false⟩, ⟨5755, 5787, 512, 37, 8, 1, false⟩,
   ⟨5787, 5819, 512, 37, 8, 1, false⟩, ⟨5819, 5851, 512, 37, 7, 1, false⟩,
   ⟨5851, 5883, 512, 37, 7, 1, false⟩, ⟨5883, 5915, 512, 37, 7, 1, false⟩,
   ⟨5915, 5947, 512, 37, 7, 1, false⟩, ⟨5947, 5979, 512, 37, 7, 1, false⟩,
   ⟨5979, 6011, 512, 37, 7, 1, false⟩, ⟨6011, 6075, 512, 37, 9, 1, false⟩,
   ⟨6075, 6139, 512, 37, 8, 1, false⟩, ⟨6139, 6203, 512, 37, 7, 1, false⟩,
   ⟨6203, 6267, 512, 36, 7, 1, false⟩, ⟨6267, 6331, 512, 36, 7, 1, false⟩,
   ⟨6331, 6395, 512, 36, 7, 1, false⟩, ⟨6395, 6459, 512, 36, 6, 1, false⟩,
   ⟨6459, 6523, 512, 36, 6, 1, false⟩, ⟨6523, 6587, 512, 36, 6, 1, false⟩,
   ⟨6587, 6651, 512, 36, 6, 1, false⟩, ⟨6651, 6715, 512, 36, 6, 1, false⟩,
   ⟨6715, 6779, 512, 35, 5, 1, false⟩, ⟨6779, 6843, 512, 35, 5, 1, false⟩,
   ⟨6843, 6971, 512, 35, 7, 1, false⟩, ⟨6971, 7099, 512, 35, 7, 1, false⟩,
   ⟨7099, 7227, 512, 35, 6, 1, false⟩, ⟨7227, 7355, 512, 34, 6, 1, false⟩,
   ⟨7355, 7483, 512, 34, 6, 1, false⟩, ⟨7483, 7611, 512, 34, 5, 1, false⟩,
   ⟨7611, 7739, 512, 34, 5, 1, false⟩, ⟨7739, 7867, 512, 33, 5, 1, false⟩,
   ⟨7867, 7995, 512, 33, 5, 1, false⟩, ⟨7995, 8123, 512, 33, 5, 1, false⟩,
   ⟨8123, 8251, 512, 33, 5, 1, false⟩, ⟨8251, 8379, 512, 32, 5, 1, false⟩,
   ⟨8379, 8507, 512, 32, 5, 1, false⟩, ⟨8507, 8635, 512, 32, 5, 1, false⟩,
   ⟨8635, 8891, 512, 32, 7, 1, false⟩, ⟨8891, 9147, 512, 31, 6, 1, false⟩,
   ⟨9147, 9403, 512, 31, 6, 1, false⟩, ⟨9403, 9659, 512, 30, 5, 1, false⟩,
   ⟨9659, 9915, 512, 30, 5, 1, false⟩, ⟨9915, 10171, 512, 29, 5, 1, false⟩,
   ⟨10171, 10427, 512, 29, 5, 1, false⟩, ⟨10427, 10683, 512, 28, 6, 0, false⟩,
   ⟨10683, 10939, 512, 28, 5, 0, false⟩, ⟨10939, 11195, 512, 27, 5, 0, false⟩,
   ⟨11195, 11451, 512, 27, 5, 0, false⟩, ⟨11451, 11707, 512, 26, 5, 0, false⟩,
   ⟨11707, 11963, 512, 26, 5, 0, false⟩, ⟨11963, 12219, 512, 25, 5, 0, false⟩,
   ⟨12219, 12475, 512, 25, 4, 0, false⟩, ⟨12475, 12731, 512, 24, 4, 0, false⟩]
def pcp047_od4_s1_boxes_c2 : List OddFastBox :=
  [⟨12731, 13243, 512, 24, 6, 1, false⟩, ⟨13243, 13755, 512, 23, 8, 0, false⟩,
   ⟨13755, 14267, 512, 22, 6, 0, false⟩, ⟨14267, 14779, 512, 21, 5, 0, false⟩,
   ⟨14779, 15291, 512, 20, 5, 0, false⟩, ⟨15291, 15803, 512, 19, 5, 0, false⟩,
   ⟨15803, 16315, 512, 18, 5, 0, false⟩, ⟨16315, 16827, 512, 17, 5, 0, false⟩,
   ⟨16827, 17339, 512, 16, 5, 0, false⟩, ⟨17339, 17851, 512, 15, 4, 0, false⟩,
   ⟨17851, 18363, 512, 14, 4, 0, false⟩, ⟨18363, 18875, 512, 13, 4, 0, false⟩,
   ⟨18875, 19387, 512, 12, 4, 0, false⟩, ⟨19387, 19899, 512, 11, 4, 0, false⟩,
   ⟨19899, 20411, 512, 10, 4, 0, false⟩, ⟨20411, 20923, 512, 9, 4, 0, false⟩,
   ⟨20923, 21947, 512, 8, 7, 0, false⟩, ⟨21947, 22971, 512, 6, 5, 0, false⟩,
   ⟨45942, 47547, 1024, 4, 4, 0, false⟩, ⟨47547, 49152, 1024, 2, 2, 0, false⟩]
def pcp047_od4_s1_boxes : List OddFastBox :=
  pcp047_od4_s1_boxes_c0 ++ pcp047_od4_s1_boxes_c1 ++ pcp047_od4_s1_boxes_c2
private theorem pcp047_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 4 48 1 49152 1024
      5467 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 4 48 1 49152 1024
      3165 512 (pcp047_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_59 <|
  hr
private theorem pcp047_od4_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 4 48 1 49152 1024
      12731 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 4 48 1 49152 1024
      5467 512 (pcp047_od4_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_119 <|
  hr
private theorem pcp047_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 4 48 1 49152 1024
      12731 512 pcp047_od4_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od4_s1_139 <|
  checkOddSegFast_nil (by decide)
theorem pcp047_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 4 48 1 49152 1024
      3165 512 pcp047_od4_s1_boxes = true :=
  pcp047_od4_s1_ok_s0 <|
  pcp047_od4_s1_ok_s1 <|
  pcp047_od4_s1_ok_last

theorem pcp047_od4_s1 :
    OnRect 10340 10368 27765 27830 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp047_alpha 48 1 4
        3165 512 49152 1024) :=
  pcp047_oddSeg 4 3165 512 (by decide) 49152 1024 (by decide)
    pcp047_od4_s1_boxes rfl pcp047_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
