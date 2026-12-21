/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP043Core

/-!
# Parent Odd Continuum Chunk 7 for `[103/200,517/1000]x[13/10,131/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp043_od7_s0_0 :
    pcp043_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp043_od7_s0_1 :
    pcp043_odBoxOk 7
      ⟨129, 130, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp043_od7_s0_2 :
    pcp043_odBoxOk 7
      ⟨130, 131, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp043_od7_s0_3 :
    pcp043_odBoxOk 7
      ⟨131, 132, 16, 40, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp043_od7_s0_4 :
    pcp043_odBoxOk 7
      ⟨264, 265, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp043_od7_s0_5 :
    pcp043_odBoxOk 7
      ⟨265, 266, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp043_od7_s0_6 :
    pcp043_odBoxOk 7
      ⟨266, 267, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp043_od7_s0_7 :
    pcp043_odBoxOk 7
      ⟨267, 268, 32, 40, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp043_od7_s0_8 :
    pcp043_odBoxOk 7
      ⟨536, 537, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp043_od7_s0_9 :
    pcp043_odBoxOk 7
      ⟨537, 538, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp043_od7_s0_10 :
    pcp043_odBoxOk 7
      ⟨538, 539, 64, 40, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp043_od7_s0_11 :
    pcp043_odBoxOk 7
      ⟨1078, 1079, 128, 40, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp043_od7_s0_12 :
    pcp043_odBoxOk 7
      ⟨1079, 1080, 128, 40, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp043_od7_s0_13 :
    pcp043_odBoxOk 7
      ⟨4320, 4321, 512, 46, 17, 5, true⟩ = true := by
  decide +kernel
def pcp043_od7_s0_boxes : List OddFastBox :=
  [⟨128, 129, 16, 40, 8, 1, true⟩, ⟨129, 130, 16, 40, 9, 1, true⟩,
   ⟨130, 131, 16, 40, 10, 1, true⟩, ⟨131, 132, 16, 40, 11, 1, true⟩,
   ⟨264, 265, 32, 40, 10, 1, true⟩, ⟨265, 266, 32, 40, 10, 1, true⟩,
   ⟨266, 267, 32, 40, 10, 1, true⟩, ⟨267, 268, 32, 40, 11, 1, true⟩,
   ⟨536, 537, 64, 40, 11, 1, true⟩, ⟨537, 538, 64, 40, 11, 1, true⟩,
   ⟨538, 539, 64, 40, 12, 1, true⟩, ⟨1078, 1079, 128, 40, 13, 1, true⟩,
   ⟨1079, 1080, 128, 40, 14, 4, true⟩, ⟨4320, 4321, 512, 46, 17, 5, true⟩]
theorem pcp043_od7_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp043_pPos pcp043_pNeg pcp043_pPosCol pcp043_pNegCol
      515 517 1300 1310 1000 7 48 1 4321 512 128 16 pcp043_od7_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp043_od7_s0 :
    OnRect 515 517 1300 1310 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp043_alpha 48 1 7
        128 16 4321 512) :=
  pcp043_oddSeg 7 128 16 (by decide) 4321 512 (by decide)
    pcp043_od7_s0_boxes rfl pcp043_od7_s0_ok

theorem pcp043_od7_s1_0 :
    pcp043_odBoxOk 7
      ⟨4425, 4427, 512, 46, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_1 :
    pcp043_odBoxOk 7
      ⟨4427, 4431, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_2 :
    pcp043_odBoxOk 7
      ⟨4431, 4439, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_3 :
    pcp043_odBoxOk 7
      ⟨4439, 4447, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_4 :
    pcp043_odBoxOk 7
      ⟨4447, 4463, 512, 40, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_5 :
    pcp043_odBoxOk 7
      ⟨4463, 4479, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_6 :
    pcp043_odBoxOk 7
      ⟨4479, 4495, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_7 :
    pcp043_odBoxOk 7
      ⟨4495, 4511, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_8 :
    pcp043_odBoxOk 7
      ⟨4511, 4527, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_9 :
    pcp043_odBoxOk 7
      ⟨4527, 4543, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_10 :
    pcp043_odBoxOk 7
      ⟨4543, 4575, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_11 :
    pcp043_odBoxOk 7
      ⟨4575, 4607, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_12 :
    pcp043_odBoxOk 7
      ⟨4607, 4639, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_13 :
    pcp043_odBoxOk 7
      ⟨4639, 4671, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_14 :
    pcp043_odBoxOk 7
      ⟨4671, 4703, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_15 :
    pcp043_odBoxOk 7
      ⟨4703, 4735, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_16 :
    pcp043_odBoxOk 7
      ⟨4735, 4767, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_17 :
    pcp043_odBoxOk 7
      ⟨4767, 4799, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_18 :
    pcp043_odBoxOk 7
      ⟨4799, 4831, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_19 :
    pcp043_odBoxOk 7
      ⟨4831, 4863, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_20 :
    pcp043_odBoxOk 7
      ⟨4863, 4927, 512, 39, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_21 :
    pcp043_odBoxOk 7
      ⟨4927, 4991, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_22 :
    pcp043_odBoxOk 7
      ⟨4991, 5055, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_23 :
    pcp043_odBoxOk 7
      ⟨5055, 5119, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_24 :
    pcp043_odBoxOk 7
      ⟨5119, 5183, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_25 :
    pcp043_odBoxOk 7
      ⟨5183, 5247, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_26 :
    pcp043_odBoxOk 7
      ⟨5247, 5311, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_27 :
    pcp043_odBoxOk 7
      ⟨5311, 5375, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_28 :
    pcp043_odBoxOk 7
      ⟨5375, 5439, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_29 :
    pcp043_odBoxOk 7
      ⟨5439, 5503, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_30 :
    pcp043_odBoxOk 7
      ⟨5503, 5567, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_31 :
    pcp043_odBoxOk 7
      ⟨5567, 5631, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_32 :
    pcp043_odBoxOk 7
      ⟨5631, 5695, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_33 :
    pcp043_odBoxOk 7
      ⟨5695, 5759, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_34 :
    pcp043_odBoxOk 7
      ⟨5759, 5823, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_35 :
    pcp043_odBoxOk 7
      ⟨5823, 5951, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_36 :
    pcp043_odBoxOk 7
      ⟨5951, 6079, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_37 :
    pcp043_odBoxOk 7
      ⟨6079, 6207, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_38 :
    pcp043_odBoxOk 7
      ⟨6207, 6335, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_39 :
    pcp043_odBoxOk 7
      ⟨6335, 6463, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_40 :
    pcp043_odBoxOk 7
      ⟨6463, 6591, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_41 :
    pcp043_odBoxOk 7
      ⟨6591, 6719, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_42 :
    pcp043_odBoxOk 7
      ⟨6719, 6847, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_43 :
    pcp043_odBoxOk 7
      ⟨6847, 6975, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_44 :
    pcp043_odBoxOk 7
      ⟨6975, 7103, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_45 :
    pcp043_odBoxOk 7
      ⟨7103, 7231, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_46 :
    pcp043_odBoxOk 7
      ⟨7231, 7359, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_47 :
    pcp043_odBoxOk 7
      ⟨7359, 7487, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_48 :
    pcp043_odBoxOk 7
      ⟨7487, 7743, 512, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_49 :
    pcp043_odBoxOk 7
      ⟨7743, 7999, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_50 :
    pcp043_odBoxOk 7
      ⟨7999, 8255, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_51 :
    pcp043_odBoxOk 7
      ⟨8255, 8511, 512, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_52 :
    pcp043_odBoxOk 7
      ⟨8511, 8767, 512, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_53 :
    pcp043_odBoxOk 7
      ⟨8767, 9023, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_54 :
    pcp043_odBoxOk 7
      ⟨9023, 9279, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_55 :
    pcp043_odBoxOk 7
      ⟨9279, 9535, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_56 :
    pcp043_odBoxOk 7
      ⟨9535, 9791, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_57 :
    pcp043_odBoxOk 7
      ⟨9791, 10047, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_58 :
    pcp043_odBoxOk 7
      ⟨10047, 10559, 512, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_59 :
    pcp043_odBoxOk 7
      ⟨10559, 11071, 512, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_60 :
    pcp043_odBoxOk 7
      ⟨11071, 11583, 512, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_61 :
    pcp043_odBoxOk 7
      ⟨11583, 12095, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_62 :
    pcp043_odBoxOk 7
      ⟨12095, 12607, 512, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_63 :
    pcp043_odBoxOk 7
      ⟨12607, 13119, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_64 :
    pcp043_odBoxOk 7
      ⟨13119, 13631, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_65 :
    pcp043_odBoxOk 7
      ⟨13631, 14143, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_66 :
    pcp043_odBoxOk 7
      ⟨14143, 14655, 512, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_67 :
    pcp043_odBoxOk 7
      ⟨14655, 15167, 512, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_68 :
    pcp043_odBoxOk 7
      ⟨15167, 16191, 512, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_69 :
    pcp043_odBoxOk 7
      ⟨16191, 17215, 512, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_70 :
    pcp043_odBoxOk 7
      ⟨17215, 18239, 512, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_71 :
    pcp043_odBoxOk 7
      ⟨18239, 19263, 512, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_72 :
    pcp043_odBoxOk 7
      ⟨19263, 20287, 512, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_73 :
    pcp043_odBoxOk 7
      ⟨20287, 21311, 512, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_74 :
    pcp043_odBoxOk 7
      ⟨21311, 22335, 512, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_75 :
    pcp043_odBoxOk 7
      ⟨22335, 23359, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od7_s1_76 :
    pcp043_odBoxOk 7
      ⟨23359, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp043_od7_s1_boxes : List OddFastBox :=
  [⟨4425, 4427, 512, 46, 12, 1, false⟩, ⟨4427, 4431, 512, 40, 12, 1, false⟩,
   ⟨4431, 4439, 512, 40, 12, 1, false⟩, ⟨4439, 4447, 512, 40, 11, 1, false⟩,
   ⟨4447, 4463, 512, 40, 14, 1, false⟩, ⟨4463, 4479, 512, 40, 11, 1, false⟩,
   ⟨4479, 4495, 512, 40, 10, 1, false⟩, ⟨4495, 4511, 512, 40, 10, 1, false⟩,
   ⟨4511, 4527, 512, 40, 10, 1, false⟩, ⟨4527, 4543, 512, 40, 9, 1, false⟩,
   ⟨4543, 4575, 512, 40, 12, 1, false⟩, ⟨4575, 4607, 512, 40, 10, 1, false⟩,
   ⟨4607, 4639, 512, 40, 9, 1, false⟩, ⟨4639, 4671, 512, 39, 9, 1, false⟩,
   ⟨4671, 4703, 512, 39, 8, 1, false⟩, ⟨4703, 4735, 512, 39, 8, 1, false⟩,
   ⟨4735, 4767, 512, 39, 8, 1, false⟩, ⟨4767, 4799, 512, 39, 8, 1, false⟩,
   ⟨4799, 4831, 512, 39, 8, 1, false⟩, ⟨4831, 4863, 512, 39, 8, 1, false⟩,
   ⟨4863, 4927, 512, 39, 12, 1, false⟩, ⟨4927, 4991, 512, 39, 9, 1, false⟩,
   ⟨4991, 5055, 512, 39, 8, 1, false⟩, ⟨5055, 5119, 512, 39, 8, 1, false⟩,
   ⟨5119, 5183, 512, 39, 8, 1, false⟩, ⟨5183, 5247, 512, 38, 8, 1, false⟩,
   ⟨5247, 5311, 512, 38, 7, 1, false⟩, ⟨5311, 5375, 512, 38, 7, 1, false⟩,
   ⟨5375, 5439, 512, 38, 7, 1, false⟩, ⟨5439, 5503, 512, 38, 7, 1, false⟩,
   ⟨5503, 5567, 512, 38, 7, 1, false⟩, ⟨5567, 5631, 512, 38, 6, 1, false⟩,
   ⟨5631, 5695, 512, 38, 6, 1, false⟩, ⟨5695, 5759, 512, 37, 6, 1, false⟩,
   ⟨5759, 5823, 512, 37, 6, 1, false⟩, ⟨5823, 5951, 512, 37, 8, 1, false⟩,
   ⟨5951, 6079, 512, 37, 8, 1, false⟩, ⟨6079, 6207, 512, 37, 7, 1, false⟩,
   ⟨6207, 6335, 512, 36, 7, 1, false⟩, ⟨6335, 6463, 512, 36, 6, 1, false⟩,
   ⟨6463, 6591, 512, 36, 6, 1, false⟩, ⟨6591, 6719, 512, 36, 6, 1, false⟩,
   ⟨6719, 6847, 512, 35, 6, 1, false⟩, ⟨6847, 6975, 512, 35, 6, 1, false⟩,
   ⟨6975, 7103, 512, 35, 6, 1, false⟩, ⟨7103, 7231, 512, 35, 6, 1, false⟩,
   ⟨7231, 7359, 512, 34, 5, 1, false⟩, ⟨7359, 7487, 512, 34, 5, 1, false⟩,
   ⟨7487, 7743, 512, 34, 8, 1, false⟩, ⟨7743, 7999, 512, 33, 6, 1, false⟩,
   ⟨7999, 8255, 512, 33, 6, 1, false⟩, ⟨8255, 8511, 512, 32, 6, 1, false⟩,
   ⟨8511, 8767, 512, 32, 6, 1, false⟩, ⟨8767, 9023, 512, 31, 5, 1, false⟩,
   ⟨9023, 9279, 512, 31, 5, 1, false⟩, ⟨9279, 9535, 512, 30, 5, 1, false⟩,
   ⟨9535, 9791, 512, 30, 5, 1, false⟩, ⟨9791, 10047, 512, 29, 5, 1, false⟩,
   ⟨10047, 10559, 512, 29, 8, 1, false⟩, ⟨10559, 11071, 512, 28, 6, 1, false⟩,
   ⟨11071, 11583, 512, 27, 6, 1, false⟩, ⟨11583, 12095, 512, 26, 6, 0, false⟩,
   ⟨12095, 12607, 512, 25, 6, 0, false⟩, ⟨12607, 13119, 512, 24, 5, 0, false⟩,
   ⟨13119, 13631, 512, 23, 5, 0, false⟩, ⟨13631, 14143, 512, 22, 5, 0, false⟩,
   ⟨14143, 14655, 512, 21, 4, 0, false⟩, ⟨14655, 15167, 512, 20, 4, 0, false⟩,
   ⟨15167, 16191, 512, 19, 6, 1, false⟩, ⟨16191, 17215, 512, 17, 6, 0, false⟩,
   ⟨17215, 18239, 512, 15, 6, 0, false⟩, ⟨18239, 19263, 512, 13, 5, 0, false⟩,
   ⟨19263, 20287, 512, 11, 5, 0, false⟩, ⟨20287, 21311, 512, 9, 5, 0, false⟩,
   ⟨21311, 22335, 512, 7, 4, 0, false⟩, ⟨22335, 23359, 512, 5, 4, 0, false⟩,
   ⟨23359, 24576, 512, 3, 3, 0, false⟩]
theorem pcp043_od7_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp043_pPos pcp043_pNeg pcp043_pPosCol pcp043_pNegCol
      515 517 1300 1310 1000 7 48 1 24576 512 4425 512 pcp043_od7_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od7_s1_76 <|
  checkOddSegFast_nil (by decide)

theorem pcp043_od7_s1 :
    OnRect 515 517 1300 1310 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp043_alpha 48 1 7
        4425 512 24576 512) :=
  pcp043_oddSeg 7 4425 512 (by decide) 24576 512 (by decide)
    pcp043_od7_s1_boxes rfl pcp043_od7_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
