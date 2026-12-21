/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP101Core

/-!
# Parent Odd Continuum Chunk 6 for `[64/125,1027/2000]x[33/25,133/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp101_od6_s0_0 :
    pcp101_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp101_od6_s0_1 :
    pcp101_odBoxOk 6
      ⟨113, 114, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp101_od6_s0_2 :
    pcp101_odBoxOk 6
      ⟨114, 115, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp101_od6_s0_3 :
    pcp101_odBoxOk 6
      ⟨115, 116, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp101_od6_s0_4 :
    pcp101_odBoxOk 6
      ⟨232, 233, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp101_od6_s0_5 :
    pcp101_odBoxOk 6
      ⟨233, 234, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp101_od6_s0_6 :
    pcp101_odBoxOk 6
      ⟨234, 235, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp101_od6_s0_7 :
    pcp101_odBoxOk 6
      ⟨235, 236, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp101_od6_s0_8 :
    pcp101_odBoxOk 6
      ⟨236, 237, 32, 41, 14, 5, true⟩ = true := by
  decide +kernel
theorem pcp101_od6_s0_9 :
    pcp101_odBoxOk 6
      ⟨474, 475, 64, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp101_od6_s0_10 :
    pcp101_odBoxOk 6
      ⟨475, 476, 64, 41, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp101_od6_s0_11 :
    pcp101_odBoxOk 6
      ⟨952, 953, 128, 41, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp101_od6_s0_12 :
    pcp101_odBoxOk 6
      ⟨3812, 3813, 512, 47, 14, 5, true⟩ = true := by
  decide +kernel
def pcp101_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 9, 1, true⟩, ⟨113, 114, 16, 41, 10, 1, true⟩,
   ⟨114, 115, 16, 41, 10, 1, true⟩, ⟨115, 116, 16, 41, 11, 1, true⟩,
   ⟨232, 233, 32, 41, 10, 1, true⟩, ⟨233, 234, 32, 41, 10, 1, true⟩,
   ⟨234, 235, 32, 41, 11, 1, true⟩, ⟨235, 236, 32, 41, 12, 1, true⟩,
   ⟨236, 237, 32, 41, 14, 5, true⟩, ⟨474, 475, 64, 41, 13, 1, true⟩,
   ⟨475, 476, 64, 41, 14, 4, true⟩, ⟨952, 953, 128, 41, 15, 4, true⟩,
   ⟨3812, 3813, 512, 47, 14, 5, true⟩]
theorem pcp101_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp101_pPos pcp101_pNeg pcp101_pPosCol pcp101_pNegCol
      1024 1027 2640 2660 2000 6 48 1 3813 512 112 16 pcp101_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp101_od6_s0 :
    OnRect 1024 1027 2640 2660 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp101_alpha 48 1 6
        112 16 3813 512) :=
  pcp101_oddSeg 6 112 16 (by decide) 3813 512 (by decide)
    pcp101_od6_s0_boxes rfl pcp101_od6_s0_ok

theorem pcp101_od6_s1_0 :
    pcp101_odBoxOk 6
      ⟨3861, 3863, 512, 47, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_1 :
    pcp101_odBoxOk 6
      ⟨3863, 3867, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_2 :
    pcp101_odBoxOk 6
      ⟨3867, 3875, 512, 41, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_3 :
    pcp101_odBoxOk 6
      ⟨3875, 3883, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_4 :
    pcp101_odBoxOk 6
      ⟨3883, 3891, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_5 :
    pcp101_odBoxOk 6
      ⟨3891, 3907, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_6 :
    pcp101_odBoxOk 6
      ⟨3907, 3923, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_7 :
    pcp101_odBoxOk 6
      ⟨3923, 3939, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_8 :
    pcp101_odBoxOk 6
      ⟨3939, 3955, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_9 :
    pcp101_odBoxOk 6
      ⟨3955, 3971, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_10 :
    pcp101_odBoxOk 6
      ⟨3971, 4003, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_11 :
    pcp101_odBoxOk 6
      ⟨4003, 4035, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_12 :
    pcp101_odBoxOk 6
      ⟨4035, 4067, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_13 :
    pcp101_odBoxOk 6
      ⟨4067, 4099, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_14 :
    pcp101_odBoxOk 6
      ⟨4099, 4131, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_15 :
    pcp101_odBoxOk 6
      ⟨4131, 4163, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_16 :
    pcp101_odBoxOk 6
      ⟨4163, 4195, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_17 :
    pcp101_odBoxOk 6
      ⟨4195, 4227, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_18 :
    pcp101_odBoxOk 6
      ⟨4227, 4291, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_19 :
    pcp101_odBoxOk 6
      ⟨4291, 4355, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_20 :
    pcp101_odBoxOk 6
      ⟨4355, 4419, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_21 :
    pcp101_odBoxOk 6
      ⟨4419, 4483, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_22 :
    pcp101_odBoxOk 6
      ⟨4483, 4547, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_23 :
    pcp101_odBoxOk 6
      ⟨4547, 4611, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_24 :
    pcp101_odBoxOk 6
      ⟨4611, 4675, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_25 :
    pcp101_odBoxOk 6
      ⟨4675, 4739, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_26 :
    pcp101_odBoxOk 6
      ⟨4739, 4803, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_27 :
    pcp101_odBoxOk 6
      ⟨4803, 4867, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_28 :
    pcp101_odBoxOk 6
      ⟨4867, 4931, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_29 :
    pcp101_odBoxOk 6
      ⟨4931, 4995, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_30 :
    pcp101_odBoxOk 6
      ⟨4995, 5059, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_31 :
    pcp101_odBoxOk 6
      ⟨5059, 5123, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_32 :
    pcp101_odBoxOk 6
      ⟨5123, 5187, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_33 :
    pcp101_odBoxOk 6
      ⟨5187, 5251, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_34 :
    pcp101_odBoxOk 6
      ⟨5251, 5315, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_35 :
    pcp101_odBoxOk 6
      ⟨5315, 5379, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_36 :
    pcp101_odBoxOk 6
      ⟨5379, 5443, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_37 :
    pcp101_odBoxOk 6
      ⟨5443, 5507, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_38 :
    pcp101_odBoxOk 6
      ⟨5507, 5571, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_39 :
    pcp101_odBoxOk 6
      ⟨5571, 5635, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_40 :
    pcp101_odBoxOk 6
      ⟨5635, 5699, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_41 :
    pcp101_odBoxOk 6
      ⟨5699, 5763, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_42 :
    pcp101_odBoxOk 6
      ⟨5763, 5827, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_43 :
    pcp101_odBoxOk 6
      ⟨5827, 5891, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_44 :
    pcp101_odBoxOk 6
      ⟨5891, 5955, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_45 :
    pcp101_odBoxOk 6
      ⟨5955, 6019, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_46 :
    pcp101_odBoxOk 6
      ⟨6019, 6083, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_47 :
    pcp101_odBoxOk 6
      ⟨6083, 6147, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_48 :
    pcp101_odBoxOk 6
      ⟨6147, 6211, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_49 :
    pcp101_odBoxOk 6
      ⟨6211, 6275, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_50 :
    pcp101_odBoxOk 6
      ⟨6275, 6339, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_51 :
    pcp101_odBoxOk 6
      ⟨6339, 6403, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_52 :
    pcp101_odBoxOk 6
      ⟨6403, 6467, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_53 :
    pcp101_odBoxOk 6
      ⟨6467, 6531, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_54 :
    pcp101_odBoxOk 6
      ⟨6531, 6659, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_55 :
    pcp101_odBoxOk 6
      ⟨6659, 6787, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_56 :
    pcp101_odBoxOk 6
      ⟨6787, 6915, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_57 :
    pcp101_odBoxOk 6
      ⟨6915, 7043, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_58 :
    pcp101_odBoxOk 6
      ⟨7043, 7171, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_59 :
    pcp101_odBoxOk 6
      ⟨7171, 7299, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_60 :
    pcp101_odBoxOk 6
      ⟨7299, 7427, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_61 :
    pcp101_odBoxOk 6
      ⟨7427, 7555, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_62 :
    pcp101_odBoxOk 6
      ⟨7555, 7683, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_63 :
    pcp101_odBoxOk 6
      ⟨7683, 7811, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_64 :
    pcp101_odBoxOk 6
      ⟨7811, 7939, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_65 :
    pcp101_odBoxOk 6
      ⟨7939, 8067, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_66 :
    pcp101_odBoxOk 6
      ⟨8067, 8195, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_67 :
    pcp101_odBoxOk 6
      ⟨8195, 8323, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_68 :
    pcp101_odBoxOk 6
      ⟨8323, 8451, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_69 :
    pcp101_odBoxOk 6
      ⟨8451, 8707, 512, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_70 :
    pcp101_odBoxOk 6
      ⟨8707, 8963, 512, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_71 :
    pcp101_odBoxOk 6
      ⟨8963, 9219, 512, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_72 :
    pcp101_odBoxOk 6
      ⟨9219, 9475, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_73 :
    pcp101_odBoxOk 6
      ⟨9475, 9731, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_74 :
    pcp101_odBoxOk 6
      ⟨9731, 9987, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_75 :
    pcp101_odBoxOk 6
      ⟨9987, 10243, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_76 :
    pcp101_odBoxOk 6
      ⟨10243, 10499, 512, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_77 :
    pcp101_odBoxOk 6
      ⟨10499, 10755, 512, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_78 :
    pcp101_odBoxOk 6
      ⟨10755, 11011, 512, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_79 :
    pcp101_odBoxOk 6
      ⟨11011, 11267, 512, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_80 :
    pcp101_odBoxOk 6
      ⟨11267, 11523, 512, 26, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_81 :
    pcp101_odBoxOk 6
      ⟨11523, 12035, 512, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_82 :
    pcp101_odBoxOk 6
      ⟨12035, 12547, 512, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_83 :
    pcp101_odBoxOk 6
      ⟨12547, 13059, 512, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_84 :
    pcp101_odBoxOk 6
      ⟨13059, 13571, 512, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_85 :
    pcp101_odBoxOk 6
      ⟨13571, 14083, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_86 :
    pcp101_odBoxOk 6
      ⟨14083, 14595, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_87 :
    pcp101_odBoxOk 6
      ⟨14595, 15107, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_88 :
    pcp101_odBoxOk 6
      ⟨15107, 15619, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_89 :
    pcp101_odBoxOk 6
      ⟨15619, 16131, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_90 :
    pcp101_odBoxOk 6
      ⟨16131, 16643, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_91 :
    pcp101_odBoxOk 6
      ⟨16643, 17155, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_92 :
    pcp101_odBoxOk 6
      ⟨17155, 17667, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_93 :
    pcp101_odBoxOk 6
      ⟨17667, 18691, 512, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_94 :
    pcp101_odBoxOk 6
      ⟨18691, 19715, 512, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_95 :
    pcp101_odBoxOk 6
      ⟨19715, 20739, 512, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_96 :
    pcp101_odBoxOk 6
      ⟨20739, 21763, 512, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_97 :
    pcp101_odBoxOk 6
      ⟨21763, 22787, 512, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_98 :
    pcp101_odBoxOk 6
      ⟨45574, 47363, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od6_s1_99 :
    pcp101_odBoxOk 6
      ⟨47363, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp101_od6_s1_boxes_c0 : List OddFastBox :=
  [⟨3861, 3863, 512, 47, 15, 2, false⟩, ⟨3863, 3867, 512, 41, 14, 1, false⟩,
   ⟨3867, 3875, 512, 41, 15, 1, false⟩, ⟨3875, 3883, 512, 41, 12, 1, false⟩,
   ⟨3883, 3891, 512, 41, 11, 1, false⟩, ⟨3891, 3907, 512, 41, 13, 1, false⟩,
   ⟨3907, 3923, 512, 41, 11, 1, false⟩, ⟨3923, 3939, 512, 41, 10, 1, false⟩,
   ⟨3939, 3955, 512, 41, 10, 1, false⟩, ⟨3955, 3971, 512, 41, 9, 1, false⟩,
   ⟨3971, 4003, 512, 41, 11, 1, false⟩, ⟨4003, 4035, 512, 41, 10, 1, false⟩,
   ⟨4035, 4067, 512, 41, 9, 1, false⟩, ⟨4067, 4099, 512, 41, 9, 1, false⟩,
   ⟨4099, 4131, 512, 40, 8, 1, false⟩, ⟨4131, 4163, 512, 40, 8, 1, false⟩,
   ⟨4163, 4195, 512, 40, 8, 1, false⟩, ⟨4195, 4227, 512, 40, 7, 1, false⟩,
   ⟨4227, 4291, 512, 40, 10, 1, false⟩, ⟨4291, 4355, 512, 40, 9, 1, false⟩,
   ⟨4355, 4419, 512, 40, 8, 1, false⟩, ⟨4419, 4483, 512, 40, 8, 1, false⟩,
   ⟨4483, 4547, 512, 40, 7, 1, false⟩, ⟨4547, 4611, 512, 40, 7, 1, false⟩,
   ⟨4611, 4675, 512, 39, 7, 1, false⟩, ⟨4675, 4739, 512, 39, 7, 1, false⟩,
   ⟨4739, 4803, 512, 39, 7, 1, false⟩, ⟨4803, 4867, 512, 39, 7, 1, false⟩,
   ⟨4867, 4931, 512, 39, 7, 1, false⟩, ⟨4931, 4995, 512, 39, 7, 1, false⟩,
   ⟨4995, 5059, 512, 39, 7, 1, false⟩, ⟨5059, 5123, 512, 39, 7, 1, false⟩,
   ⟨5123, 5187, 512, 38, 7, 1, false⟩, ⟨5187, 5251, 512, 38, 7, 1, false⟩,
   ⟨5251, 5315, 512, 38, 7, 1, false⟩, ⟨5315, 5379, 512, 38, 6, 1, false⟩,
   ⟨5379, 5443, 512, 38, 6, 1, false⟩, ⟨5443, 5507, 512, 38, 6, 1, false⟩,
   ⟨5507, 5571, 512, 38, 6, 1, false⟩, ⟨5571, 5635, 512, 38, 6, 1, false⟩,
   ⟨5635, 5699, 512, 37, 6, 1, false⟩, ⟨5699, 5763, 512, 37, 6, 1, false⟩,
   ⟨5763, 5827, 512, 37, 6, 1, false⟩, ⟨5827, 5891, 512, 37, 6, 1, false⟩,
   ⟨5891, 5955, 512, 37, 6, 1, false⟩, ⟨5955, 6019, 512, 37, 6, 1, false⟩,
   ⟨6019, 6083, 512, 37, 6, 1, false⟩, ⟨6083, 6147, 512, 37, 6, 1, false⟩,
   ⟨6147, 6211, 512, 36, 6, 1, false⟩, ⟨6211, 6275, 512, 36, 6, 1, false⟩,
   ⟨6275, 6339, 512, 36, 6, 1, false⟩, ⟨6339, 6403, 512, 36, 6, 1, false⟩,
   ⟨6403, 6467, 512, 36, 5, 1, false⟩, ⟨6467, 6531, 512, 36, 5, 1, false⟩,
   ⟨6531, 6659, 512, 36, 9, 1, false⟩, ⟨6659, 6787, 512, 35, 7, 1, false⟩,
   ⟨6787, 6915, 512, 35, 7, 1, false⟩, ⟨6915, 7043, 512, 35, 7, 1, false⟩,
   ⟨7043, 7171, 512, 35, 7, 1, false⟩, ⟨7171, 7299, 512, 34, 6, 1, false⟩]
def pcp101_od6_s1_boxes_c1 : List OddFastBox :=
  [⟨7299, 7427, 512, 34, 6, 1, false⟩, ⟨7427, 7555, 512, 34, 5, 1, false⟩,
   ⟨7555, 7683, 512, 34, 5, 1, false⟩, ⟨7683, 7811, 512, 33, 5, 1, false⟩,
   ⟨7811, 7939, 512, 33, 5, 1, false⟩, ⟨7939, 8067, 512, 33, 5, 1, false⟩,
   ⟨8067, 8195, 512, 33, 5, 1, false⟩, ⟨8195, 8323, 512, 32, 5, 1, false⟩,
   ⟨8323, 8451, 512, 32, 5, 1, false⟩, ⟨8451, 8707, 512, 32, 7, 1, false⟩,
   ⟨8707, 8963, 512, 31, 6, 1, false⟩, ⟨8963, 9219, 512, 31, 6, 1, false⟩,
   ⟨9219, 9475, 512, 30, 5, 1, false⟩, ⟨9475, 9731, 512, 30, 5, 1, false⟩,
   ⟨9731, 9987, 512, 29, 5, 1, false⟩, ⟨9987, 10243, 512, 29, 5, 1, false⟩,
   ⟨10243, 10499, 512, 28, 5, 1, false⟩, ⟨10499, 10755, 512, 28, 5, 1, false⟩,
   ⟨10755, 11011, 512, 27, 5, 1, false⟩, ⟨11011, 11267, 512, 27, 4, 1, false⟩,
   ⟨11267, 11523, 512, 26, 4, 1, false⟩, ⟨11523, 12035, 512, 26, 7, 1, false⟩,
   ⟨12035, 12547, 512, 25, 6, 1, false⟩, ⟨12547, 13059, 512, 24, 5, 1, false⟩,
   ⟨13059, 13571, 512, 23, 7, 0, false⟩, ⟨13571, 14083, 512, 22, 5, 0, false⟩,
   ⟨14083, 14595, 512, 21, 5, 0, false⟩, ⟨14595, 15107, 512, 20, 5, 0, false⟩,
   ⟨15107, 15619, 512, 19, 5, 0, false⟩, ⟨15619, 16131, 512, 18, 5, 0, false⟩,
   ⟨16131, 16643, 512, 17, 4, 0, false⟩, ⟨16643, 17155, 512, 16, 4, 0, false⟩,
   ⟨17155, 17667, 512, 15, 4, 0, false⟩, ⟨17667, 18691, 512, 14, 6, 1, false⟩,
   ⟨18691, 19715, 512, 12, 6, 0, false⟩, ⟨19715, 20739, 512, 10, 5, 0, false⟩,
   ⟨20739, 21763, 512, 8, 5, 0, false⟩, ⟨21763, 22787, 512, 6, 5, 0, false⟩,
   ⟨45574, 47363, 1024, 4, 4, 0, false⟩, ⟨47363, 49152, 1024, 2, 2, 0, false⟩]
def pcp101_od6_s1_boxes : List OddFastBox :=
  pcp101_od6_s1_boxes_c0 ++ pcp101_od6_s1_boxes_c1
private theorem pcp101_od6_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp101_pPos pcp101_pNeg pcp101_pPosCol pcp101_pNegCol
      1024 1027 2640 2660 2000 6 48 1 49152 1024
      7299 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp101_pPos pcp101_pNeg pcp101_pPosCol pcp101_pNegCol
      1024 1027 2640 2660 2000 6 48 1 49152 1024
      3861 512 (pcp101_od6_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_59 <|
  hr
private theorem pcp101_od6_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp101_pPos pcp101_pNeg pcp101_pPosCol pcp101_pNegCol
      1024 1027 2640 2660 2000 6 48 1 49152 1024
      7299 512 pcp101_od6_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od6_s1_99 <|
  checkOddSegFast_nil (by decide)
theorem pcp101_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp101_pPos pcp101_pNeg pcp101_pPosCol pcp101_pNegCol
      1024 1027 2640 2660 2000 6 48 1 49152 1024
      3861 512 pcp101_od6_s1_boxes = true :=
  pcp101_od6_s1_ok_s0 <|
  pcp101_od6_s1_ok_last

theorem pcp101_od6_s1 :
    OnRect 1024 1027 2640 2660 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp101_alpha 48 1 6
        3861 512 49152 1024) :=
  pcp101_oddSeg 6 3861 512 (by decide) 49152 1024 (by decide)
    pcp101_od6_s1_boxes rfl pcp101_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
