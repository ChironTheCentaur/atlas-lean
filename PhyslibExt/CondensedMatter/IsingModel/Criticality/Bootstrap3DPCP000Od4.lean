/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP000Core

/-!
# Parent Odd Continuum Chunk 4 for `[103/200,517/1000]x[174/125,5577/4000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp000_od4_s0_0 :
    pcp000_odBoxOk 4
      ⟨320, 321, 64, 43, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp000_od4_s0_1 :
    pcp000_odBoxOk 4
      ⟨321, 323, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od4_s0_2 :
    pcp000_odBoxOk 4
      ⟨323, 327, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od4_s0_3 :
    pcp000_odBoxOk 4
      ⟨327, 331, 64, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od4_s0_4 :
    pcp000_odBoxOk 4
      ⟨331, 339, 64, 43, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od4_s0_5 :
    pcp000_odBoxOk 4
      ⟨339, 347, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od4_s0_6 :
    pcp000_odBoxOk 4
      ⟨347, 355, 64, 43, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od4_s0_7 :
    pcp000_odBoxOk 4
      ⟨355, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s0_8 :
    pcp000_odBoxOk 4
      ⟨359, 363, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s0_9 :
    pcp000_odBoxOk 4
      ⟨363, 367, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s0_10 :
    pcp000_odBoxOk 4
      ⟨367, 371, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s0_11 :
    pcp000_odBoxOk 4
      ⟨371, 375, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s0_12 :
    pcp000_odBoxOk 4
      ⟨375, 377, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s0_13 :
    pcp000_odBoxOk 4
      ⟨377, 379, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s0_14 :
    pcp000_odBoxOk 4
      ⟨379, 381, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s0_15 :
    pcp000_odBoxOk 4
      ⟨381, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s0_16 :
    pcp000_odBoxOk 4
      ⟨383, 385, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s0_17 :
    pcp000_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s0_18 :
    pcp000_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s0_19 :
    pcp000_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s0_20 :
    pcp000_odBoxOk 4
      ⟨388, 389, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s0_21 :
    pcp000_odBoxOk 4
      ⟨778, 779, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s0_22 :
    pcp000_odBoxOk 4
      ⟨3116, 3117, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
def pcp000_od4_s0_boxes : List OddFastBox :=
  [⟨320, 321, 64, 43, 15, 4, true⟩, ⟨321, 323, 64, 43, 11, 1, true⟩,
   ⟨323, 327, 64, 43, 11, 1, true⟩, ⟨327, 331, 64, 43, 10, 1, true⟩,
   ⟨331, 339, 64, 43, 13, 1, true⟩, ⟨339, 347, 64, 43, 11, 1, true⟩,
   ⟨347, 355, 64, 43, 13, 1, true⟩, ⟨355, 359, 64, 43, 10, 1, false⟩,
   ⟨359, 363, 64, 43, 11, 1, false⟩, ⟨363, 367, 64, 43, 11, 1, false⟩,
   ⟨367, 371, 64, 43, 11, 1, false⟩, ⟨371, 375, 64, 43, 13, 1, false⟩,
   ⟨375, 377, 64, 43, 10, 1, false⟩, ⟨377, 379, 64, 43, 11, 1, false⟩,
   ⟨379, 381, 64, 43, 11, 1, false⟩, ⟨381, 383, 64, 43, 11, 1, false⟩,
   ⟨383, 385, 64, 43, 13, 1, false⟩, ⟨385, 386, 64, 42, 11, 1, false⟩,
   ⟨386, 387, 64, 42, 12, 1, false⟩, ⟨387, 388, 64, 42, 13, 1, false⟩,
   ⟨388, 389, 64, 42, 15, 1, false⟩, ⟨778, 779, 128, 42, 15, 1, false⟩,
   ⟨3116, 3117, 512, 48, 15, 1, false⟩]
theorem pcp000_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 4 48 1 3117 512 320 64 pcp000_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp000_od4_s0 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 4
        320 64 3117 512) :=
  pcp000_oddSeg 4 320 64 (by decide) 3117 512 (by decide)
    pcp000_od4_s0_boxes rfl pcp000_od4_s0_ok

theorem pcp000_od4_s1_0 :
    pcp000_odBoxOk 4
      ⟨3157, 3159, 512, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_1 :
    pcp000_odBoxOk 4
      ⟨3159, 3163, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_2 :
    pcp000_odBoxOk 4
      ⟨3163, 3171, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_3 :
    pcp000_odBoxOk 4
      ⟨3171, 3179, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_4 :
    pcp000_odBoxOk 4
      ⟨3179, 3195, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_5 :
    pcp000_odBoxOk 4
      ⟨3195, 3211, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_6 :
    pcp000_odBoxOk 4
      ⟨3211, 3227, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_7 :
    pcp000_odBoxOk 4
      ⟨3227, 3243, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_8 :
    pcp000_odBoxOk 4
      ⟨3243, 3259, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_9 :
    pcp000_odBoxOk 4
      ⟨3259, 3291, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_10 :
    pcp000_odBoxOk 4
      ⟨3291, 3323, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_11 :
    pcp000_odBoxOk 4
      ⟨3323, 3355, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_12 :
    pcp000_odBoxOk 4
      ⟨3355, 3387, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_13 :
    pcp000_odBoxOk 4
      ⟨3387, 3419, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_14 :
    pcp000_odBoxOk 4
      ⟨3419, 3451, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_15 :
    pcp000_odBoxOk 4
      ⟨3451, 3483, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_16 :
    pcp000_odBoxOk 4
      ⟨3483, 3547, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_17 :
    pcp000_odBoxOk 4
      ⟨3547, 3611, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_18 :
    pcp000_odBoxOk 4
      ⟨3611, 3675, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_19 :
    pcp000_odBoxOk 4
      ⟨3675, 3739, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_20 :
    pcp000_odBoxOk 4
      ⟨3739, 3803, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_21 :
    pcp000_odBoxOk 4
      ⟨3803, 3867, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_22 :
    pcp000_odBoxOk 4
      ⟨3867, 3931, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_23 :
    pcp000_odBoxOk 4
      ⟨3931, 3995, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_24 :
    pcp000_odBoxOk 4
      ⟨3995, 4059, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_25 :
    pcp000_odBoxOk 4
      ⟨4059, 4123, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_26 :
    pcp000_odBoxOk 4
      ⟨4123, 4187, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_27 :
    pcp000_odBoxOk 4
      ⟨4187, 4251, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_28 :
    pcp000_odBoxOk 4
      ⟨4251, 4315, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_29 :
    pcp000_odBoxOk 4
      ⟨4315, 4379, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_30 :
    pcp000_odBoxOk 4
      ⟨4379, 4443, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_31 :
    pcp000_odBoxOk 4
      ⟨4443, 4507, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_32 :
    pcp000_odBoxOk 4
      ⟨4507, 4571, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_33 :
    pcp000_odBoxOk 4
      ⟨4571, 4635, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_34 :
    pcp000_odBoxOk 4
      ⟨4635, 4699, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_35 :
    pcp000_odBoxOk 4
      ⟨4699, 4763, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_36 :
    pcp000_odBoxOk 4
      ⟨4763, 4827, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_37 :
    pcp000_odBoxOk 4
      ⟨4827, 4891, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_38 :
    pcp000_odBoxOk 4
      ⟨4891, 4955, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_39 :
    pcp000_odBoxOk 4
      ⟨4955, 5019, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_40 :
    pcp000_odBoxOk 4
      ⟨5019, 5083, 512, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_41 :
    pcp000_odBoxOk 4
      ⟨5083, 5115, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_42 :
    pcp000_odBoxOk 4
      ⟨5115, 5147, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_43 :
    pcp000_odBoxOk 4
      ⟨5147, 5179, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_44 :
    pcp000_odBoxOk 4
      ⟨5179, 5211, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_45 :
    pcp000_odBoxOk 4
      ⟨5211, 5243, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_46 :
    pcp000_odBoxOk 4
      ⟨5243, 5275, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_47 :
    pcp000_odBoxOk 4
      ⟨5275, 5307, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_48 :
    pcp000_odBoxOk 4
      ⟨5307, 5339, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_49 :
    pcp000_odBoxOk 4
      ⟨5339, 5355, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_50 :
    pcp000_odBoxOk 4
      ⟨5355, 5371, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_51 :
    pcp000_odBoxOk 4
      ⟨5371, 5387, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_52 :
    pcp000_odBoxOk 4
      ⟨5387, 5403, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_53 :
    pcp000_odBoxOk 4
      ⟨5403, 5419, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_54 :
    pcp000_odBoxOk 4
      ⟨5419, 5435, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_55 :
    pcp000_odBoxOk 4
      ⟨5435, 5451, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_56 :
    pcp000_odBoxOk 4
      ⟨5451, 5467, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_57 :
    pcp000_odBoxOk 4
      ⟨5467, 5483, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_58 :
    pcp000_odBoxOk 4
      ⟨5483, 5499, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_59 :
    pcp000_odBoxOk 4
      ⟨5499, 5515, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_60 :
    pcp000_odBoxOk 4
      ⟨5515, 5531, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_61 :
    pcp000_odBoxOk 4
      ⟨5531, 5547, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_62 :
    pcp000_odBoxOk 4
      ⟨5547, 5563, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_63 :
    pcp000_odBoxOk 4
      ⟨5563, 5595, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_64 :
    pcp000_odBoxOk 4
      ⟨5595, 5627, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_65 :
    pcp000_odBoxOk 4
      ⟨5627, 5659, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_66 :
    pcp000_odBoxOk 4
      ⟨5659, 5691, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_67 :
    pcp000_odBoxOk 4
      ⟨5691, 5723, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_68 :
    pcp000_odBoxOk 4
      ⟨5723, 5755, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_69 :
    pcp000_odBoxOk 4
      ⟨5755, 5787, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_70 :
    pcp000_odBoxOk 4
      ⟨5787, 5851, 512, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_71 :
    pcp000_odBoxOk 4
      ⟨5851, 5915, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_72 :
    pcp000_odBoxOk 4
      ⟨5915, 5979, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_73 :
    pcp000_odBoxOk 4
      ⟨5979, 6043, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_74 :
    pcp000_odBoxOk 4
      ⟨6043, 6107, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_75 :
    pcp000_odBoxOk 4
      ⟨6107, 6171, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_76 :
    pcp000_odBoxOk 4
      ⟨6171, 6235, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_77 :
    pcp000_odBoxOk 4
      ⟨6235, 6299, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_78 :
    pcp000_odBoxOk 4
      ⟨6299, 6363, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_79 :
    pcp000_odBoxOk 4
      ⟨6363, 6491, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_80 :
    pcp000_odBoxOk 4
      ⟨6491, 6619, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_81 :
    pcp000_odBoxOk 4
      ⟨6619, 6747, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_82 :
    pcp000_odBoxOk 4
      ⟨6747, 6875, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_83 :
    pcp000_odBoxOk 4
      ⟨6875, 7003, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_84 :
    pcp000_odBoxOk 4
      ⟨7003, 7131, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_85 :
    pcp000_odBoxOk 4
      ⟨7131, 7259, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_86 :
    pcp000_odBoxOk 4
      ⟨7259, 7387, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_87 :
    pcp000_odBoxOk 4
      ⟨7387, 7515, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_88 :
    pcp000_odBoxOk 4
      ⟨7515, 7643, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_89 :
    pcp000_odBoxOk 4
      ⟨7643, 7899, 512, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_90 :
    pcp000_odBoxOk 4
      ⟨7899, 8155, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_91 :
    pcp000_odBoxOk 4
      ⟨8155, 8411, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_92 :
    pcp000_odBoxOk 4
      ⟨8411, 8667, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_93 :
    pcp000_odBoxOk 4
      ⟨8667, 8923, 512, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_94 :
    pcp000_odBoxOk 4
      ⟨8923, 9179, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_95 :
    pcp000_odBoxOk 4
      ⟨9179, 9435, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_96 :
    pcp000_odBoxOk 4
      ⟨9435, 9691, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_97 :
    pcp000_odBoxOk 4
      ⟨9691, 9947, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_98 :
    pcp000_odBoxOk 4
      ⟨9947, 10203, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_99 :
    pcp000_odBoxOk 4
      ⟨10203, 10459, 512, 29, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_100 :
    pcp000_odBoxOk 4
      ⟨10459, 10715, 512, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_101 :
    pcp000_odBoxOk 4
      ⟨10715, 10971, 512, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_102 :
    pcp000_odBoxOk 4
      ⟨10971, 11483, 512, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_103 :
    pcp000_odBoxOk 4
      ⟨11483, 11995, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_104 :
    pcp000_odBoxOk 4
      ⟨11995, 12507, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_105 :
    pcp000_odBoxOk 4
      ⟨12507, 13019, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_106 :
    pcp000_odBoxOk 4
      ⟨13019, 13531, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_107 :
    pcp000_odBoxOk 4
      ⟨13531, 14043, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_108 :
    pcp000_odBoxOk 4
      ⟨14043, 14555, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_109 :
    pcp000_odBoxOk 4
      ⟨14555, 15067, 512, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_110 :
    pcp000_odBoxOk 4
      ⟨15067, 15579, 512, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_111 :
    pcp000_odBoxOk 4
      ⟨15579, 16091, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_112 :
    pcp000_odBoxOk 4
      ⟨16091, 16603, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_113 :
    pcp000_odBoxOk 4
      ⟨16603, 17115, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_114 :
    pcp000_odBoxOk 4
      ⟨17115, 17627, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_115 :
    pcp000_odBoxOk 4
      ⟨17627, 18139, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_116 :
    pcp000_odBoxOk 4
      ⟨18139, 19163, 512, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_117 :
    pcp000_odBoxOk 4
      ⟨19163, 20187, 512, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_118 :
    pcp000_odBoxOk 4
      ⟨20187, 21211, 512, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_119 :
    pcp000_odBoxOk 4
      ⟨21211, 22235, 512, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_120 :
    pcp000_odBoxOk 4
      ⟨22235, 23259, 512, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od4_s1_121 :
    pcp000_odBoxOk 4
      ⟨23259, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp000_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨3157, 3159, 512, 48, 13, 1, false⟩, ⟨3159, 3163, 512, 42, 13, 1, false⟩,
   ⟨3163, 3171, 512, 42, 13, 1, false⟩, ⟨3171, 3179, 512, 42, 12, 1, false⟩,
   ⟨3179, 3195, 512, 42, 13, 1, false⟩, ⟨3195, 3211, 512, 42, 11, 1, false⟩,
   ⟨3211, 3227, 512, 42, 11, 1, false⟩, ⟨3227, 3243, 512, 42, 11, 1, false⟩,
   ⟨3243, 3259, 512, 42, 10, 1, false⟩, ⟨3259, 3291, 512, 42, 11, 1, false⟩,
   ⟨3291, 3323, 512, 42, 11, 1, false⟩, ⟨3323, 3355, 512, 42, 10, 1, false⟩,
   ⟨3355, 3387, 512, 42, 9, 1, false⟩, ⟨3387, 3419, 512, 42, 9, 1, false⟩,
   ⟨3419, 3451, 512, 42, 9, 1, false⟩, ⟨3451, 3483, 512, 42, 9, 1, false⟩,
   ⟨3483, 3547, 512, 42, 11, 1, false⟩, ⟨3547, 3611, 512, 42, 9, 1, false⟩,
   ⟨3611, 3675, 512, 41, 9, 1, false⟩, ⟨3675, 3739, 512, 41, 9, 1, false⟩,
   ⟨3739, 3803, 512, 41, 8, 1, false⟩, ⟨3803, 3867, 512, 41, 8, 1, false⟩,
   ⟨3867, 3931, 512, 41, 8, 1, false⟩, ⟨3931, 3995, 512, 41, 8, 1, false⟩,
   ⟨3995, 4059, 512, 41, 8, 1, false⟩, ⟨4059, 4123, 512, 41, 8, 1, false⟩,
   ⟨4123, 4187, 512, 40, 7, 1, false⟩, ⟨4187, 4251, 512, 40, 7, 1, false⟩,
   ⟨4251, 4315, 512, 40, 7, 1, false⟩, ⟨4315, 4379, 512, 40, 7, 1, false⟩,
   ⟨4379, 4443, 512, 40, 7, 1, false⟩, ⟨4443, 4507, 512, 40, 7, 1, false⟩,
   ⟨4507, 4571, 512, 40, 7, 1, false⟩, ⟨4571, 4635, 512, 40, 7, 1, false⟩,
   ⟨4635, 4699, 512, 39, 8, 1, false⟩, ⟨4699, 4763, 512, 39, 8, 1, false⟩,
   ⟨4763, 4827, 512, 39, 8, 1, false⟩, ⟨4827, 4891, 512, 39, 8, 1, false⟩,
   ⟨4891, 4955, 512, 39, 9, 1, false⟩, ⟨4955, 5019, 512, 39, 9, 1, false⟩,
   ⟨5019, 5083, 512, 39, 11, 1, false⟩, ⟨5083, 5115, 512, 39, 8, 1, false⟩,
   ⟨5115, 5147, 512, 39, 8, 1, false⟩, ⟨5147, 5179, 512, 38, 8, 1, false⟩,
   ⟨5179, 5211, 512, 38, 8, 1, false⟩, ⟨5211, 5243, 512, 38, 9, 1, false⟩,
   ⟨5243, 5275, 512, 38, 9, 1, false⟩, ⟨5275, 5307, 512, 38, 9, 1, false⟩,
   ⟨5307, 5339, 512, 38, 10, 1, false⟩, ⟨5339, 5355, 512, 38, 9, 1, false⟩,
   ⟨5355, 5371, 512, 38, 9, 1, false⟩, ⟨5371, 5387, 512, 38, 9, 1, false⟩,
   ⟨5387, 5403, 512, 38, 9, 1, false⟩, ⟨5403, 5419, 512, 38, 9, 1, false⟩,
   ⟨5419, 5435, 512, 38, 10, 1, false⟩, ⟨5435, 5451, 512, 38, 10, 1, false⟩,
   ⟨5451, 5467, 512, 38, 10, 1, false⟩, ⟨5467, 5483, 512, 38, 10, 1, false⟩,
   ⟨5483, 5499, 512, 38, 9, 1, false⟩, ⟨5499, 5515, 512, 38, 9, 1, false⟩]
def pcp000_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨5515, 5531, 512, 38, 9, 1, false⟩, ⟨5531, 5547, 512, 38, 9, 1, false⟩,
   ⟨5547, 5563, 512, 38, 9, 1, false⟩, ⟨5563, 5595, 512, 38, 11, 1, false⟩,
   ⟨5595, 5627, 512, 38, 9, 1, false⟩, ⟨5627, 5659, 512, 38, 9, 1, false⟩,
   ⟨5659, 5691, 512, 37, 8, 1, false⟩, ⟨5691, 5723, 512, 37, 8, 1, false⟩,
   ⟨5723, 5755, 512, 37, 8, 1, false⟩, ⟨5755, 5787, 512, 37, 7, 1, false⟩,
   ⟨5787, 5851, 512, 37, 10, 1, false⟩, ⟨5851, 5915, 512, 37, 8, 1, false⟩,
   ⟨5915, 5979, 512, 37, 8, 1, false⟩, ⟨5979, 6043, 512, 37, 7, 1, false⟩,
   ⟨6043, 6107, 512, 37, 7, 1, false⟩, ⟨6107, 6171, 512, 37, 7, 1, false⟩,
   ⟨6171, 6235, 512, 36, 6, 1, false⟩, ⟨6235, 6299, 512, 36, 6, 1, false⟩,
   ⟨6299, 6363, 512, 36, 6, 1, false⟩, ⟨6363, 6491, 512, 36, 8, 1, false⟩,
   ⟨6491, 6619, 512, 36, 7, 1, false⟩, ⟨6619, 6747, 512, 36, 6, 1, false⟩,
   ⟨6747, 6875, 512, 35, 6, 1, false⟩, ⟨6875, 7003, 512, 35, 6, 1, false⟩,
   ⟨7003, 7131, 512, 35, 5, 1, false⟩, ⟨7131, 7259, 512, 35, 5, 1, false⟩,
   ⟨7259, 7387, 512, 34, 5, 1, false⟩, ⟨7387, 7515, 512, 34, 5, 1, false⟩,
   ⟨7515, 7643, 512, 34, 5, 1, false⟩, ⟨7643, 7899, 512, 34, 8, 1, false⟩,
   ⟨7899, 8155, 512, 33, 6, 1, false⟩, ⟨8155, 8411, 512, 33, 6, 1, false⟩,
   ⟨8411, 8667, 512, 32, 5, 1, false⟩, ⟨8667, 8923, 512, 32, 6, 0, false⟩,
   ⟨8923, 9179, 512, 31, 5, 0, false⟩, ⟨9179, 9435, 512, 31, 5, 0, false⟩,
   ⟨9435, 9691, 512, 30, 5, 0, false⟩, ⟨9691, 9947, 512, 30, 5, 0, false⟩,
   ⟨9947, 10203, 512, 29, 5, 0, false⟩, ⟨10203, 10459, 512, 29, 4, 0, false⟩,
   ⟨10459, 10715, 512, 28, 4, 0, false⟩, ⟨10715, 10971, 512, 28, 4, 0, false⟩,
   ⟨10971, 11483, 512, 27, 6, 1, false⟩, ⟨11483, 11995, 512, 26, 6, 0, false⟩,
   ⟨11995, 12507, 512, 25, 5, 0, false⟩, ⟨12507, 13019, 512, 24, 5, 0, false⟩,
   ⟨13019, 13531, 512, 23, 5, 0, false⟩, ⟨13531, 14043, 512, 22, 5, 0, false⟩,
   ⟨14043, 14555, 512, 21, 5, 0, false⟩, ⟨14555, 15067, 512, 20, 4, 0, false⟩,
   ⟨15067, 15579, 512, 19, 4, 0, false⟩, ⟨15579, 16091, 512, 18, 4, 0, false⟩,
   ⟨16091, 16603, 512, 17, 4, 0, false⟩, ⟨16603, 17115, 512, 16, 4, 0, false⟩,
   ⟨17115, 17627, 512, 15, 4, 0, false⟩, ⟨17627, 18139, 512, 14, 4, 0, false⟩,
   ⟨18139, 19163, 512, 13, 7, 0, false⟩, ⟨19163, 20187, 512, 11, 5, 0, false⟩,
   ⟨20187, 21211, 512, 9, 5, 0, false⟩, ⟨21211, 22235, 512, 7, 5, 0, false⟩]
def pcp000_od4_s1_boxes_c2 : List OddFastBox :=
  [⟨22235, 23259, 512, 5, 5, 0, false⟩, ⟨23259, 24576, 512, 3, 3, 0, false⟩]
def pcp000_od4_s1_boxes : List OddFastBox :=
  pcp000_od4_s1_boxes_c0 ++ pcp000_od4_s1_boxes_c1 ++ pcp000_od4_s1_boxes_c2
private theorem pcp000_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 4 48 1 24576 512
      5515 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 4 48 1 24576 512
      3157 512 (pcp000_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_59 <|
  hr
private theorem pcp000_od4_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 4 48 1 24576 512
      22235 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 4 48 1 24576 512
      5515 512 (pcp000_od4_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_119 <|
  hr
private theorem pcp000_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 4 48 1 24576 512
      22235 512 pcp000_od4_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od4_s1_121 <|
  checkOddSegFast_nil (by decide)
theorem pcp000_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 4 48 1 24576 512
      3157 512 pcp000_od4_s1_boxes = true :=
  pcp000_od4_s1_ok_s0 <|
  pcp000_od4_s1_ok_s1 <|
  pcp000_od4_s1_ok_last

theorem pcp000_od4_s1 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 4
        3157 512 24576 512) :=
  pcp000_oddSeg 4 3157 512 (by decide) 24576 512 (by decide)
    pcp000_od4_s1_boxes rfl pcp000_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
