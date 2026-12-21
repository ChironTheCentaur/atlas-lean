/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP090Core

/-!
# Parent Odd Continuum Chunk 6 for `[103/200,517/1000]x[1103/800,2211/1600]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp090_od6_s0_0 :
    pcp090_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od6_s0_1 :
    pcp090_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od6_s0_2 :
    pcp090_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od6_s0_3 :
    pcp090_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od6_s0_4 :
    pcp090_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od6_s0_5 :
    pcp090_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od6_s0_6 :
    pcp090_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od6_s0_7 :
    pcp090_odBoxOk 6
      ⟨119, 120, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od6_s0_8 :
    pcp090_odBoxOk 6
      ⟨240, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s0_9 :
    pcp090_odBoxOk 6
      ⟨241, 242, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s0_10 :
    pcp090_odBoxOk 6
      ⟨242, 243, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s0_11 :
    pcp090_odBoxOk 6
      ⟨243, 244, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s0_12 :
    pcp090_odBoxOk 6
      ⟨244, 245, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s0_13 :
    pcp090_odBoxOk 6
      ⟨245, 246, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s0_14 :
    pcp090_odBoxOk 6
      ⟨492, 493, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s0_15 :
    pcp090_odBoxOk 6
      ⟨493, 494, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s0_16 :
    pcp090_odBoxOk 6
      ⟨494, 495, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s0_17 :
    pcp090_odBoxOk 6
      ⟨495, 496, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s0_18 :
    pcp090_odBoxOk 6
      ⟨992, 993, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s0_19 :
    pcp090_odBoxOk 6
      ⟨993, 994, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s0_20 :
    pcp090_odBoxOk 6
      ⟨1988, 1989, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s0_21 :
    pcp090_odBoxOk 6
      ⟨3978, 3979, 512, 47, 15, 1, false⟩ = true := by
  decide +kernel
def pcp090_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 9, 1, true⟩, ⟨113, 114, 16, 41, 9, 1, true⟩, ⟨114, 115, 16, 41, 9, 1, true⟩,
   ⟨115, 116, 16, 41, 9, 1, true⟩, ⟨116, 117, 16, 41, 9, 1, true⟩, ⟨117, 118, 16, 41, 9, 1, true⟩,
   ⟨118, 119, 16, 41, 9, 1, true⟩, ⟨119, 120, 16, 41, 10, 1, true⟩,
   ⟨240, 241, 32, 41, 9, 1, false⟩, ⟨241, 242, 32, 41, 10, 1, false⟩,
   ⟨242, 243, 32, 41, 10, 1, false⟩, ⟨243, 244, 32, 41, 10, 1, false⟩,
   ⟨244, 245, 32, 41, 11, 1, false⟩, ⟨245, 246, 32, 41, 12, 1, false⟩,
   ⟨492, 493, 64, 41, 11, 1, false⟩, ⟨493, 494, 64, 41, 11, 1, false⟩,
   ⟨494, 495, 64, 41, 12, 1, false⟩, ⟨495, 496, 64, 41, 13, 1, false⟩,
   ⟨992, 993, 128, 41, 12, 1, false⟩, ⟨993, 994, 128, 41, 13, 1, false⟩,
   ⟨1988, 1989, 256, 47, 14, 1, false⟩, ⟨3978, 3979, 512, 47, 15, 1, false⟩]
theorem pcp090_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 6 48 1 3979 512 112 16 pcp090_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp090_od6_s0 :
    OnRect 4120 4136 11030 11055 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp090_alpha 48 1 6
        112 16 3979 512) :=
  pcp090_oddSeg 6 112 16 (by decide) 3979 512 (by decide)
    pcp090_od6_s0_boxes rfl pcp090_od6_s0_ok

theorem pcp090_od6_s1_0 :
    pcp090_odBoxOk 6
      ⟨4011, 4013, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_1 :
    pcp090_odBoxOk 6
      ⟨4013, 4017, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_2 :
    pcp090_odBoxOk 6
      ⟨4017, 4025, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_3 :
    pcp090_odBoxOk 6
      ⟨4025, 4033, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_4 :
    pcp090_odBoxOk 6
      ⟨4033, 4041, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_5 :
    pcp090_odBoxOk 6
      ⟨4041, 4057, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_6 :
    pcp090_odBoxOk 6
      ⟨4057, 4073, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_7 :
    pcp090_odBoxOk 6
      ⟨4073, 4089, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_8 :
    pcp090_odBoxOk 6
      ⟨4089, 4105, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_9 :
    pcp090_odBoxOk 6
      ⟨4105, 4121, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_10 :
    pcp090_odBoxOk 6
      ⟨4121, 4153, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_11 :
    pcp090_odBoxOk 6
      ⟨4153, 4185, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_12 :
    pcp090_odBoxOk 6
      ⟨4185, 4217, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_13 :
    pcp090_odBoxOk 6
      ⟨4217, 4249, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_14 :
    pcp090_odBoxOk 6
      ⟨4249, 4281, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_15 :
    pcp090_odBoxOk 6
      ⟨4281, 4313, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_16 :
    pcp090_odBoxOk 6
      ⟨4313, 4345, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_17 :
    pcp090_odBoxOk 6
      ⟨4345, 4377, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_18 :
    pcp090_odBoxOk 6
      ⟨4377, 4409, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_19 :
    pcp090_odBoxOk 6
      ⟨4409, 4473, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_20 :
    pcp090_odBoxOk 6
      ⟨4473, 4537, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_21 :
    pcp090_odBoxOk 6
      ⟨4537, 4601, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_22 :
    pcp090_odBoxOk 6
      ⟨4601, 4665, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_23 :
    pcp090_odBoxOk 6
      ⟨4665, 4729, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_24 :
    pcp090_odBoxOk 6
      ⟨4729, 4793, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_25 :
    pcp090_odBoxOk 6
      ⟨4793, 4857, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_26 :
    pcp090_odBoxOk 6
      ⟨4857, 4921, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_27 :
    pcp090_odBoxOk 6
      ⟨4921, 4985, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_28 :
    pcp090_odBoxOk 6
      ⟨4985, 5049, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_29 :
    pcp090_odBoxOk 6
      ⟨5049, 5113, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_30 :
    pcp090_odBoxOk 6
      ⟨5113, 5177, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_31 :
    pcp090_odBoxOk 6
      ⟨5177, 5241, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_32 :
    pcp090_odBoxOk 6
      ⟨5241, 5305, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_33 :
    pcp090_odBoxOk 6
      ⟨5305, 5369, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_34 :
    pcp090_odBoxOk 6
      ⟨5369, 5433, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_35 :
    pcp090_odBoxOk 6
      ⟨5433, 5497, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_36 :
    pcp090_odBoxOk 6
      ⟨5497, 5561, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_37 :
    pcp090_odBoxOk 6
      ⟨5561, 5625, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_38 :
    pcp090_odBoxOk 6
      ⟨5625, 5689, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_39 :
    pcp090_odBoxOk 6
      ⟨5689, 5753, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_40 :
    pcp090_odBoxOk 6
      ⟨5753, 5817, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_41 :
    pcp090_odBoxOk 6
      ⟨5817, 5849, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_42 :
    pcp090_odBoxOk 6
      ⟨5849, 5881, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_43 :
    pcp090_odBoxOk 6
      ⟨5881, 5913, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_44 :
    pcp090_odBoxOk 6
      ⟨5913, 5945, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_45 :
    pcp090_odBoxOk 6
      ⟨5945, 5977, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_46 :
    pcp090_odBoxOk 6
      ⟨5977, 6009, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_47 :
    pcp090_odBoxOk 6
      ⟨6009, 6041, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_48 :
    pcp090_odBoxOk 6
      ⟨6041, 6073, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_49 :
    pcp090_odBoxOk 6
      ⟨6073, 6105, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_50 :
    pcp090_odBoxOk 6
      ⟨6105, 6137, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_51 :
    pcp090_odBoxOk 6
      ⟨6137, 6169, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_52 :
    pcp090_odBoxOk 6
      ⟨6169, 6201, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_53 :
    pcp090_odBoxOk 6
      ⟨6201, 6233, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_54 :
    pcp090_odBoxOk 6
      ⟨6233, 6265, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_55 :
    pcp090_odBoxOk 6
      ⟨6265, 6297, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_56 :
    pcp090_odBoxOk 6
      ⟨6297, 6329, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_57 :
    pcp090_odBoxOk 6
      ⟨6329, 6361, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_58 :
    pcp090_odBoxOk 6
      ⟨6361, 6393, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_59 :
    pcp090_odBoxOk 6
      ⟨6393, 6425, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_60 :
    pcp090_odBoxOk 6
      ⟨6425, 6457, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_61 :
    pcp090_odBoxOk 6
      ⟨6457, 6489, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_62 :
    pcp090_odBoxOk 6
      ⟨6489, 6521, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_63 :
    pcp090_odBoxOk 6
      ⟨6521, 6553, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_64 :
    pcp090_odBoxOk 6
      ⟨6553, 6585, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_65 :
    pcp090_odBoxOk 6
      ⟨6585, 6649, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_66 :
    pcp090_odBoxOk 6
      ⟨6649, 6713, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_67 :
    pcp090_odBoxOk 6
      ⟨6713, 6777, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_68 :
    pcp090_odBoxOk 6
      ⟨6777, 6841, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_69 :
    pcp090_odBoxOk 6
      ⟨6841, 6905, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_70 :
    pcp090_odBoxOk 6
      ⟨6905, 6969, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_71 :
    pcp090_odBoxOk 6
      ⟨6969, 7033, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_72 :
    pcp090_odBoxOk 6
      ⟨7033, 7097, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_73 :
    pcp090_odBoxOk 6
      ⟨7097, 7161, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_74 :
    pcp090_odBoxOk 6
      ⟨7161, 7225, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_75 :
    pcp090_odBoxOk 6
      ⟨7225, 7353, 512, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_76 :
    pcp090_odBoxOk 6
      ⟨7353, 7481, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_77 :
    pcp090_odBoxOk 6
      ⟨7481, 7609, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_78 :
    pcp090_odBoxOk 6
      ⟨7609, 7737, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_79 :
    pcp090_odBoxOk 6
      ⟨7737, 7865, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_80 :
    pcp090_odBoxOk 6
      ⟨7865, 7993, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_81 :
    pcp090_odBoxOk 6
      ⟨7993, 8121, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_82 :
    pcp090_odBoxOk 6
      ⟨8121, 8249, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_83 :
    pcp090_odBoxOk 6
      ⟨8249, 8377, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_84 :
    pcp090_odBoxOk 6
      ⟨8377, 8505, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_85 :
    pcp090_odBoxOk 6
      ⟨8505, 8633, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_86 :
    pcp090_odBoxOk 6
      ⟨8633, 8889, 512, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_87 :
    pcp090_odBoxOk 6
      ⟨8889, 9145, 512, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_88 :
    pcp090_odBoxOk 6
      ⟨9145, 9401, 512, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_89 :
    pcp090_odBoxOk 6
      ⟨9401, 9657, 512, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_90 :
    pcp090_odBoxOk 6
      ⟨9657, 9913, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_91 :
    pcp090_odBoxOk 6
      ⟨9913, 10169, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_92 :
    pcp090_odBoxOk 6
      ⟨10169, 10425, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_93 :
    pcp090_odBoxOk 6
      ⟨10425, 10681, 512, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_94 :
    pcp090_odBoxOk 6
      ⟨10681, 10937, 512, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_95 :
    pcp090_odBoxOk 6
      ⟨10937, 11193, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_96 :
    pcp090_odBoxOk 6
      ⟨11193, 11449, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_97 :
    pcp090_odBoxOk 6
      ⟨11449, 11705, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_98 :
    pcp090_odBoxOk 6
      ⟨11705, 12217, 512, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_99 :
    pcp090_odBoxOk 6
      ⟨12217, 12729, 512, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_100 :
    pcp090_odBoxOk 6
      ⟨12729, 13241, 512, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_101 :
    pcp090_odBoxOk 6
      ⟨13241, 13753, 512, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_102 :
    pcp090_odBoxOk 6
      ⟨13753, 14265, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_103 :
    pcp090_odBoxOk 6
      ⟨14265, 14777, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_104 :
    pcp090_odBoxOk 6
      ⟨14777, 15289, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_105 :
    pcp090_odBoxOk 6
      ⟨15289, 15801, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_106 :
    pcp090_odBoxOk 6
      ⟨15801, 16313, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_107 :
    pcp090_odBoxOk 6
      ⟨16313, 16825, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_108 :
    pcp090_odBoxOk 6
      ⟨16825, 17337, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_109 :
    pcp090_odBoxOk 6
      ⟨17337, 17849, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_110 :
    pcp090_odBoxOk 6
      ⟨17849, 18361, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_111 :
    pcp090_odBoxOk 6
      ⟨18361, 19385, 512, 13, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_112 :
    pcp090_odBoxOk 6
      ⟨19385, 20409, 512, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_113 :
    pcp090_odBoxOk 6
      ⟨20409, 21433, 512, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_114 :
    pcp090_odBoxOk 6
      ⟨21433, 22457, 512, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_115 :
    pcp090_odBoxOk 6
      ⟨22457, 23481, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od6_s1_116 :
    pcp090_odBoxOk 6
      ⟨23481, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp090_od6_s1_boxes_c0 : List OddFastBox :=
  [⟨4011, 4013, 512, 47, 13, 1, false⟩, ⟨4013, 4017, 512, 41, 13, 1, false⟩,
   ⟨4017, 4025, 512, 41, 13, 1, false⟩, ⟨4025, 4033, 512, 41, 12, 1, false⟩,
   ⟨4033, 4041, 512, 41, 11, 1, false⟩, ⟨4041, 4057, 512, 41, 13, 1, false⟩,
   ⟨4057, 4073, 512, 41, 11, 1, false⟩, ⟨4073, 4089, 512, 41, 10, 1, false⟩,
   ⟨4089, 4105, 512, 41, 10, 1, false⟩, ⟨4105, 4121, 512, 40, 9, 1, false⟩,
   ⟨4121, 4153, 512, 40, 12, 1, false⟩, ⟨4153, 4185, 512, 40, 10, 1, false⟩,
   ⟨4185, 4217, 512, 40, 9, 1, false⟩, ⟨4217, 4249, 512, 40, 9, 1, false⟩,
   ⟨4249, 4281, 512, 40, 8, 1, false⟩, ⟨4281, 4313, 512, 40, 8, 1, false⟩,
   ⟨4313, 4345, 512, 40, 8, 1, false⟩, ⟨4345, 4377, 512, 40, 8, 1, false⟩,
   ⟨4377, 4409, 512, 40, 8, 1, false⟩, ⟨4409, 4473, 512, 40, 10, 1, false⟩,
   ⟨4473, 4537, 512, 40, 9, 1, false⟩, ⟨4537, 4601, 512, 40, 8, 1, false⟩,
   ⟨4601, 4665, 512, 40, 8, 1, false⟩, ⟨4665, 4729, 512, 39, 8, 1, false⟩,
   ⟨4729, 4793, 512, 39, 8, 1, false⟩, ⟨4793, 4857, 512, 39, 8, 1, false⟩,
   ⟨4857, 4921, 512, 39, 7, 1, false⟩, ⟨4921, 4985, 512, 39, 7, 1, false⟩,
   ⟨4985, 5049, 512, 39, 7, 1, false⟩, ⟨5049, 5113, 512, 39, 7, 1, false⟩,
   ⟨5113, 5177, 512, 39, 7, 1, false⟩, ⟨5177, 5241, 512, 38, 7, 1, false⟩,
   ⟨5241, 5305, 512, 38, 7, 1, false⟩, ⟨5305, 5369, 512, 38, 7, 1, false⟩,
   ⟨5369, 5433, 512, 38, 7, 1, false⟩, ⟨5433, 5497, 512, 38, 8, 1, false⟩,
   ⟨5497, 5561, 512, 38, 8, 1, false⟩, ⟨5561, 5625, 512, 38, 8, 1, false⟩,
   ⟨5625, 5689, 512, 38, 8, 1, false⟩, ⟨5689, 5753, 512, 37, 9, 1, false⟩,
   ⟨5753, 5817, 512, 37, 9, 1, false⟩, ⟨5817, 5849, 512, 37, 7, 1, false⟩,
   ⟨5849, 5881, 512, 37, 7, 1, false⟩, ⟨5881, 5913, 512, 37, 7, 1, false⟩,
   ⟨5913, 5945, 512, 37, 7, 1, false⟩, ⟨5945, 5977, 512, 37, 7, 1, false⟩,
   ⟨5977, 6009, 512, 37, 8, 1, false⟩, ⟨6009, 6041, 512, 37, 8, 1, false⟩,
   ⟨6041, 6073, 512, 37, 8, 1, false⟩, ⟨6073, 6105, 512, 37, 8, 1, false⟩,
   ⟨6105, 6137, 512, 37, 8, 1, false⟩, ⟨6137, 6169, 512, 37, 8, 1, false⟩,
   ⟨6169, 6201, 512, 36, 8, 1, false⟩, ⟨6201, 6233, 512, 36, 9, 1, false⟩,
   ⟨6233, 6265, 512, 36, 9, 1, false⟩, ⟨6265, 6297, 512, 36, 9, 1, false⟩,
   ⟨6297, 6329, 512, 36, 8, 1, false⟩, ⟨6329, 6361, 512, 36, 8, 1, false⟩,
   ⟨6361, 6393, 512, 36, 8, 1, false⟩, ⟨6393, 6425, 512, 36, 8, 1, false⟩]
def pcp090_od6_s1_boxes_c1 : List OddFastBox :=
  [⟨6425, 6457, 512, 36, 8, 1, false⟩, ⟨6457, 6489, 512, 36, 7, 1, false⟩,
   ⟨6489, 6521, 512, 36, 7, 1, false⟩, ⟨6521, 6553, 512, 36, 7, 1, false⟩,
   ⟨6553, 6585, 512, 36, 7, 1, false⟩, ⟨6585, 6649, 512, 36, 9, 1, false⟩,
   ⟨6649, 6713, 512, 36, 8, 1, false⟩, ⟨6713, 6777, 512, 35, 7, 1, false⟩,
   ⟨6777, 6841, 512, 35, 7, 1, false⟩, ⟨6841, 6905, 512, 35, 7, 1, false⟩,
   ⟨6905, 6969, 512, 35, 7, 1, false⟩, ⟨6969, 7033, 512, 35, 6, 1, false⟩,
   ⟨7033, 7097, 512, 35, 6, 1, false⟩, ⟨7097, 7161, 512, 35, 6, 1, false⟩,
   ⟨7161, 7225, 512, 35, 6, 1, false⟩, ⟨7225, 7353, 512, 34, 8, 1, false⟩,
   ⟨7353, 7481, 512, 34, 7, 1, false⟩, ⟨7481, 7609, 512, 34, 6, 1, false⟩,
   ⟨7609, 7737, 512, 34, 6, 1, false⟩, ⟨7737, 7865, 512, 33, 6, 1, false⟩,
   ⟨7865, 7993, 512, 33, 6, 1, false⟩, ⟨7993, 8121, 512, 33, 5, 1, false⟩,
   ⟨8121, 8249, 512, 33, 5, 1, false⟩, ⟨8249, 8377, 512, 32, 5, 1, false⟩,
   ⟨8377, 8505, 512, 32, 5, 1, false⟩, ⟨8505, 8633, 512, 32, 5, 1, false⟩,
   ⟨8633, 8889, 512, 32, 7, 1, false⟩, ⟨8889, 9145, 512, 31, 6, 1, false⟩,
   ⟨9145, 9401, 512, 31, 6, 1, false⟩, ⟨9401, 9657, 512, 30, 6, 1, false⟩,
   ⟨9657, 9913, 512, 30, 5, 1, false⟩, ⟨9913, 10169, 512, 29, 5, 1, false⟩,
   ⟨10169, 10425, 512, 29, 5, 1, false⟩, ⟨10425, 10681, 512, 28, 5, 1, false⟩,
   ⟨10681, 10937, 512, 28, 6, 0, false⟩, ⟨10937, 11193, 512, 27, 5, 0, false⟩,
   ⟨11193, 11449, 512, 27, 5, 0, false⟩, ⟨11449, 11705, 512, 26, 5, 0, false⟩,
   ⟨11705, 12217, 512, 26, 7, 1, false⟩, ⟨12217, 12729, 512, 25, 6, 1, false⟩,
   ⟨12729, 13241, 512, 24, 6, 0, false⟩, ⟨13241, 13753, 512, 23, 6, 0, false⟩,
   ⟨13753, 14265, 512, 22, 5, 0, false⟩, ⟨14265, 14777, 512, 21, 5, 0, false⟩,
   ⟨14777, 15289, 512, 20, 5, 0, false⟩, ⟨15289, 15801, 512, 19, 5, 0, false⟩,
   ⟨15801, 16313, 512, 18, 5, 0, false⟩, ⟨16313, 16825, 512, 17, 4, 0, false⟩,
   ⟨16825, 17337, 512, 16, 4, 0, false⟩, ⟨17337, 17849, 512, 15, 4, 0, false⟩,
   ⟨17849, 18361, 512, 14, 4, 0, false⟩, ⟨18361, 19385, 512, 13, 8, 0, false⟩,
   ⟨19385, 20409, 512, 11, 6, 0, false⟩, ⟨20409, 21433, 512, 9, 5, 0, false⟩,
   ⟨21433, 22457, 512, 7, 5, 0, false⟩, ⟨22457, 23481, 512, 5, 4, 0, false⟩,
   ⟨23481, 24576, 512, 3, 3, 0, false⟩]
def pcp090_od6_s1_boxes : List OddFastBox :=
  pcp090_od6_s1_boxes_c0 ++ pcp090_od6_s1_boxes_c1
private theorem pcp090_od6_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 6 48 1 24576 512
      6425 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 6 48 1 24576 512
      4011 512 (pcp090_od6_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_59 <|
  hr
private theorem pcp090_od6_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 6 48 1 24576 512
      6425 512 pcp090_od6_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od6_s1_116 <|
  checkOddSegFast_nil (by decide)
theorem pcp090_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 6 48 1 24576 512
      4011 512 pcp090_od6_s1_boxes = true :=
  pcp090_od6_s1_ok_s0 <|
  pcp090_od6_s1_ok_last

theorem pcp090_od6_s1 :
    OnRect 4120 4136 11030 11055 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp090_alpha 48 1 6
        4011 512 24576 512) :=
  pcp090_oddSeg 6 4011 512 (by decide) 24576 512 (by decide)
    pcp090_od6_s1_boxes rfl pcp090_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
