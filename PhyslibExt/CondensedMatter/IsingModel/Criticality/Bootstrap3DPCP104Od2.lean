/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP104Core

/-!
# Parent Odd Continuum Chunk 2 for `[64/125,1027/2000]x[2157/1600,1083/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp104_od2_s0_0 :
    pcp104_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 4, true⟩ = true := by
  decide +kernel
theorem pcp104_od2_s0_1 :
    pcp104_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp104_od2_s0_2 :
    pcp104_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp104_od2_s0_3 :
    pcp104_odBoxOk 2
      ⟨52, 53, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp104_od2_s0_4 :
    pcp104_odBoxOk 2
      ⟨53, 54, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp104_od2_s0_5 :
    pcp104_odBoxOk 2
      ⟨108, 109, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp104_od2_s0_6 :
    pcp104_odBoxOk 2
      ⟨109, 110, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp104_od2_s0_7 :
    pcp104_odBoxOk 2
      ⟨110, 111, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp104_od2_s0_8 :
    pcp104_odBoxOk 2
      ⟨111, 112, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp104_od2_s0_9 :
    pcp104_odBoxOk 2
      ⟨224, 225, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s0_10 :
    pcp104_odBoxOk 2
      ⟨225, 226, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s0_11 :
    pcp104_odBoxOk 2
      ⟨452, 453, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s0_12 :
    pcp104_odBoxOk 2
      ⟨453, 454, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s0_13 :
    pcp104_odBoxOk 2
      ⟨454, 455, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s0_14 :
    pcp104_odBoxOk 2
      ⟨910, 911, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s0_15 :
    pcp104_odBoxOk 2
      ⟨911, 912, 256, 51, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s0_16 :
    pcp104_odBoxOk 2
      ⟨3648, 3649, 1024, 51, 18, 2, false⟩ = true := by
  decide +kernel
def pcp104_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 11, 4, true⟩, ⟨50, 51, 16, 45, 10, 1, true⟩, ⟨51, 52, 16, 45, 11, 1, true⟩,
   ⟨52, 53, 16, 45, 12, 1, true⟩, ⟨53, 54, 16, 45, 13, 1, true⟩, ⟨108, 109, 32, 45, 12, 1, true⟩,
   ⟨109, 110, 32, 45, 12, 1, true⟩, ⟨110, 111, 32, 45, 13, 1, true⟩,
   ⟨111, 112, 32, 45, 14, 1, true⟩, ⟨224, 225, 64, 45, 14, 1, false⟩,
   ⟨225, 226, 64, 45, 15, 1, false⟩, ⟨452, 453, 128, 45, 14, 1, false⟩,
   ⟨453, 454, 128, 45, 14, 1, false⟩, ⟨454, 455, 128, 45, 15, 1, false⟩,
   ⟨910, 911, 256, 51, 15, 1, false⟩, ⟨911, 912, 256, 51, 17, 2, false⟩,
   ⟨3648, 3649, 1024, 51, 18, 2, false⟩]
theorem pcp104_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp104_pPos pcp104_pNeg pcp104_pPosCol pcp104_pNegCol
      4096 4108 10785 10830 8000 2 48 1 3649 1024 24 8 pcp104_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp104_od2_s0 :
    OnRect 4096 4108 10785 10830 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp104_alpha 48 1 2
        24 8 3649 1024) :=
  pcp104_oddSeg 2 24 8 (by decide) 3649 1024 (by decide)
    pcp104_od2_s0_boxes rfl pcp104_od2_s0_ok

theorem pcp104_od2_s1_0 :
    pcp104_odBoxOk 2
      ⟨4785, 4787, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_1 :
    pcp104_odBoxOk 2
      ⟨4787, 4791, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_2 :
    pcp104_odBoxOk 2
      ⟨4791, 4799, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_3 :
    pcp104_odBoxOk 2
      ⟨4799, 4815, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_4 :
    pcp104_odBoxOk 2
      ⟨4815, 4831, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_5 :
    pcp104_odBoxOk 2
      ⟨4831, 4847, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_6 :
    pcp104_odBoxOk 2
      ⟨4847, 4863, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_7 :
    pcp104_odBoxOk 2
      ⟨4863, 4895, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_8 :
    pcp104_odBoxOk 2
      ⟨4895, 4927, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_9 :
    pcp104_odBoxOk 2
      ⟨4927, 4959, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_10 :
    pcp104_odBoxOk 2
      ⟨4959, 4991, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_11 :
    pcp104_odBoxOk 2
      ⟨4991, 5023, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_12 :
    pcp104_odBoxOk 2
      ⟨5023, 5055, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_13 :
    pcp104_odBoxOk 2
      ⟨5055, 5087, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_14 :
    pcp104_odBoxOk 2
      ⟨5087, 5119, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_15 :
    pcp104_odBoxOk 2
      ⟨5119, 5151, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_16 :
    pcp104_odBoxOk 2
      ⟨5151, 5183, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_17 :
    pcp104_odBoxOk 2
      ⟨5183, 5215, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_18 :
    pcp104_odBoxOk 2
      ⟨5215, 5247, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_19 :
    pcp104_odBoxOk 2
      ⟨5247, 5311, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_20 :
    pcp104_odBoxOk 2
      ⟨5311, 5375, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_21 :
    pcp104_odBoxOk 2
      ⟨5375, 5439, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_22 :
    pcp104_odBoxOk 2
      ⟨5439, 5503, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_23 :
    pcp104_odBoxOk 2
      ⟨5503, 5567, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_24 :
    pcp104_odBoxOk 2
      ⟨5567, 5631, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_25 :
    pcp104_odBoxOk 2
      ⟨5631, 5695, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_26 :
    pcp104_odBoxOk 2
      ⟨5695, 5759, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_27 :
    pcp104_odBoxOk 2
      ⟨5759, 5823, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_28 :
    pcp104_odBoxOk 2
      ⟨5823, 5887, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_29 :
    pcp104_odBoxOk 2
      ⟨5887, 5951, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_30 :
    pcp104_odBoxOk 2
      ⟨5951, 6015, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_31 :
    pcp104_odBoxOk 2
      ⟨6015, 6079, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_32 :
    pcp104_odBoxOk 2
      ⟨6079, 6143, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_33 :
    pcp104_odBoxOk 2
      ⟨6143, 6207, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_34 :
    pcp104_odBoxOk 2
      ⟨6207, 6271, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_35 :
    pcp104_odBoxOk 2
      ⟨6271, 6335, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_36 :
    pcp104_odBoxOk 2
      ⟨6335, 6399, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_37 :
    pcp104_odBoxOk 2
      ⟨6399, 6463, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_38 :
    pcp104_odBoxOk 2
      ⟨6463, 6527, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_39 :
    pcp104_odBoxOk 2
      ⟨6527, 6591, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_40 :
    pcp104_odBoxOk 2
      ⟨6591, 6655, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_41 :
    pcp104_odBoxOk 2
      ⟨6655, 6719, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_42 :
    pcp104_odBoxOk 2
      ⟨6719, 6783, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_43 :
    pcp104_odBoxOk 2
      ⟨6783, 6847, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_44 :
    pcp104_odBoxOk 2
      ⟨6847, 6911, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_45 :
    pcp104_odBoxOk 2
      ⟨6911, 7039, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_46 :
    pcp104_odBoxOk 2
      ⟨7039, 7167, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_47 :
    pcp104_odBoxOk 2
      ⟨7167, 7295, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_48 :
    pcp104_odBoxOk 2
      ⟨7295, 7423, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_49 :
    pcp104_odBoxOk 2
      ⟨7423, 7551, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_50 :
    pcp104_odBoxOk 2
      ⟨7551, 7679, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_51 :
    pcp104_odBoxOk 2
      ⟨7679, 7807, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_52 :
    pcp104_odBoxOk 2
      ⟨7807, 7935, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_53 :
    pcp104_odBoxOk 2
      ⟨7935, 8063, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_54 :
    pcp104_odBoxOk 2
      ⟨8063, 8191, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_55 :
    pcp104_odBoxOk 2
      ⟨8191, 8319, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_56 :
    pcp104_odBoxOk 2
      ⟨8319, 8447, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_57 :
    pcp104_odBoxOk 2
      ⟨8447, 8575, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_58 :
    pcp104_odBoxOk 2
      ⟨8575, 8703, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_59 :
    pcp104_odBoxOk 2
      ⟨8703, 8831, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_60 :
    pcp104_odBoxOk 2
      ⟨8831, 8959, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_61 :
    pcp104_odBoxOk 2
      ⟨8959, 9087, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_62 :
    pcp104_odBoxOk 2
      ⟨9087, 9215, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_63 :
    pcp104_odBoxOk 2
      ⟨9215, 9343, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_64 :
    pcp104_odBoxOk 2
      ⟨9343, 9471, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_65 :
    pcp104_odBoxOk 2
      ⟨9471, 9599, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_66 :
    pcp104_odBoxOk 2
      ⟨9599, 9727, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_67 :
    pcp104_odBoxOk 2
      ⟨9727, 9855, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_68 :
    pcp104_odBoxOk 2
      ⟨9855, 9983, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_69 :
    pcp104_odBoxOk 2
      ⟨9983, 10111, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_70 :
    pcp104_odBoxOk 2
      ⟨10111, 10239, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_71 :
    pcp104_odBoxOk 2
      ⟨10239, 10367, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_72 :
    pcp104_odBoxOk 2
      ⟨10367, 10623, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_73 :
    pcp104_odBoxOk 2
      ⟨10623, 10879, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_74 :
    pcp104_odBoxOk 2
      ⟨10879, 11135, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_75 :
    pcp104_odBoxOk 2
      ⟨11135, 11391, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_76 :
    pcp104_odBoxOk 2
      ⟨11391, 11647, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_77 :
    pcp104_odBoxOk 2
      ⟨11647, 11903, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_78 :
    pcp104_odBoxOk 2
      ⟨11903, 12159, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_79 :
    pcp104_odBoxOk 2
      ⟨12159, 12415, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_80 :
    pcp104_odBoxOk 2
      ⟨12415, 12671, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_81 :
    pcp104_odBoxOk 2
      ⟨12671, 12927, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_82 :
    pcp104_odBoxOk 2
      ⟨12927, 13183, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_83 :
    pcp104_odBoxOk 2
      ⟨13183, 13439, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_84 :
    pcp104_odBoxOk 2
      ⟨13439, 13695, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_85 :
    pcp104_odBoxOk 2
      ⟨13695, 13951, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_86 :
    pcp104_odBoxOk 2
      ⟨13951, 14463, 1024, 35, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_87 :
    pcp104_odBoxOk 2
      ⟨14463, 14975, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_88 :
    pcp104_odBoxOk 2
      ⟨14975, 15487, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_89 :
    pcp104_odBoxOk 2
      ⟨15487, 15999, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_90 :
    pcp104_odBoxOk 2
      ⟨15999, 16511, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_91 :
    pcp104_odBoxOk 2
      ⟨16511, 17023, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_92 :
    pcp104_odBoxOk 2
      ⟨17023, 17535, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_93 :
    pcp104_odBoxOk 2
      ⟨17535, 18047, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_94 :
    pcp104_odBoxOk 2
      ⟨18047, 18559, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_95 :
    pcp104_odBoxOk 2
      ⟨18559, 19071, 1024, 30, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_96 :
    pcp104_odBoxOk 2
      ⟨19071, 19583, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_97 :
    pcp104_odBoxOk 2
      ⟨19583, 20095, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_98 :
    pcp104_odBoxOk 2
      ⟨20095, 21119, 1024, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_99 :
    pcp104_odBoxOk 2
      ⟨21119, 22143, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_100 :
    pcp104_odBoxOk 2
      ⟨22143, 23167, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_101 :
    pcp104_odBoxOk 2
      ⟨23167, 24191, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_102 :
    pcp104_odBoxOk 2
      ⟨24191, 25215, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_103 :
    pcp104_odBoxOk 2
      ⟨25215, 26239, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_104 :
    pcp104_odBoxOk 2
      ⟨26239, 27263, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_105 :
    pcp104_odBoxOk 2
      ⟨27263, 28287, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_106 :
    pcp104_odBoxOk 2
      ⟨28287, 29311, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_107 :
    pcp104_odBoxOk 2
      ⟨29311, 30335, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_108 :
    pcp104_odBoxOk 2
      ⟨30335, 31359, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_109 :
    pcp104_odBoxOk 2
      ⟨31359, 32383, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_110 :
    pcp104_odBoxOk 2
      ⟨32383, 34431, 1024, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_111 :
    pcp104_odBoxOk 2
      ⟨34431, 36479, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_112 :
    pcp104_odBoxOk 2
      ⟨36479, 38527, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_113 :
    pcp104_odBoxOk 2
      ⟨38527, 40575, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_114 :
    pcp104_odBoxOk 2
      ⟨40575, 42623, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_115 :
    pcp104_odBoxOk 2
      ⟨42623, 44671, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_116 :
    pcp104_odBoxOk 2
      ⟨44671, 46719, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od2_s1_117 :
    pcp104_odBoxOk 2
      ⟨46719, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp104_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨4785, 4787, 1024, 50, 14, 1, false⟩, ⟨4787, 4791, 1024, 50, 14, 1, false⟩,
   ⟨4791, 4799, 1024, 44, 14, 1, false⟩, ⟨4799, 4815, 1024, 44, 14, 1, false⟩,
   ⟨4815, 4831, 1024, 44, 13, 1, false⟩, ⟨4831, 4847, 1024, 44, 13, 1, false⟩,
   ⟨4847, 4863, 1024, 44, 13, 1, false⟩, ⟨4863, 4895, 1024, 44, 15, 1, false⟩,
   ⟨4895, 4927, 1024, 44, 13, 1, false⟩, ⟨4927, 4959, 1024, 44, 13, 1, false⟩,
   ⟨4959, 4991, 1024, 44, 12, 1, false⟩, ⟨4991, 5023, 1024, 44, 12, 1, false⟩,
   ⟨5023, 5055, 1024, 44, 11, 1, false⟩, ⟨5055, 5087, 1024, 44, 11, 1, false⟩,
   ⟨5087, 5119, 1024, 44, 11, 1, false⟩, ⟨5119, 5151, 1024, 44, 11, 1, false⟩,
   ⟨5151, 5183, 1024, 43, 11, 1, false⟩, ⟨5183, 5215, 1024, 43, 11, 1, false⟩,
   ⟨5215, 5247, 1024, 43, 10, 1, false⟩, ⟨5247, 5311, 1024, 43, 13, 1, false⟩,
   ⟨5311, 5375, 1024, 43, 12, 1, false⟩, ⟨5375, 5439, 1024, 43, 11, 1, false⟩,
   ⟨5439, 5503, 1024, 43, 11, 1, false⟩, ⟨5503, 5567, 1024, 43, 11, 1, false⟩,
   ⟨5567, 5631, 1024, 43, 10, 1, false⟩, ⟨5631, 5695, 1024, 43, 10, 1, false⟩,
   ⟨5695, 5759, 1024, 43, 10, 1, false⟩, ⟨5759, 5823, 1024, 43, 9, 1, false⟩,
   ⟨5823, 5887, 1024, 43, 9, 1, false⟩, ⟨5887, 5951, 1024, 43, 9, 1, false⟩,
   ⟨5951, 6015, 1024, 43, 9, 1, false⟩, ⟨6015, 6079, 1024, 43, 9, 1, false⟩,
   ⟨6079, 6143, 1024, 43, 9, 1, false⟩, ⟨6143, 6207, 1024, 43, 9, 1, false⟩,
   ⟨6207, 6271, 1024, 42, 9, 1, false⟩, ⟨6271, 6335, 1024, 42, 9, 1, false⟩,
   ⟨6335, 6399, 1024, 42, 9, 1, false⟩, ⟨6399, 6463, 1024, 42, 9, 1, false⟩,
   ⟨6463, 6527, 1024, 42, 9, 1, false⟩, ⟨6527, 6591, 1024, 42, 8, 1, false⟩,
   ⟨6591, 6655, 1024, 42, 8, 1, false⟩, ⟨6655, 6719, 1024, 42, 8, 1, false⟩,
   ⟨6719, 6783, 1024, 42, 8, 1, false⟩, ⟨6783, 6847, 1024, 42, 8, 1, false⟩,
   ⟨6847, 6911, 1024, 42, 8, 1, false⟩, ⟨6911, 7039, 1024, 42, 11, 1, false⟩,
   ⟨7039, 7167, 1024, 42, 10, 1, false⟩, ⟨7167, 7295, 1024, 42, 10, 1, false⟩,
   ⟨7295, 7423, 1024, 41, 9, 1, false⟩, ⟨7423, 7551, 1024, 41, 9, 1, false⟩,
   ⟨7551, 7679, 1024, 41, 9, 1, false⟩, ⟨7679, 7807, 1024, 41, 9, 1, false⟩,
   ⟨7807, 7935, 1024, 41, 9, 1, false⟩, ⟨7935, 8063, 1024, 41, 9, 1, false⟩,
   ⟨8063, 8191, 1024, 41, 8, 1, false⟩, ⟨8191, 8319, 1024, 41, 8, 1, false⟩,
   ⟨8319, 8447, 1024, 40, 8, 1, false⟩, ⟨8447, 8575, 1024, 40, 8, 1, false⟩,
   ⟨8575, 8703, 1024, 40, 7, 1, false⟩, ⟨8703, 8831, 1024, 40, 7, 1, false⟩]
def pcp104_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨8831, 8959, 1024, 40, 7, 1, false⟩, ⟨8959, 9087, 1024, 40, 7, 1, false⟩,
   ⟨9087, 9215, 1024, 40, 7, 1, false⟩, ⟨9215, 9343, 1024, 40, 7, 1, false⟩,
   ⟨9343, 9471, 1024, 39, 7, 1, false⟩, ⟨9471, 9599, 1024, 39, 7, 1, false⟩,
   ⟨9599, 9727, 1024, 39, 7, 1, false⟩, ⟨9727, 9855, 1024, 39, 7, 1, false⟩,
   ⟨9855, 9983, 1024, 39, 7, 1, false⟩, ⟨9983, 10111, 1024, 39, 6, 1, false⟩,
   ⟨10111, 10239, 1024, 39, 6, 1, false⟩, ⟨10239, 10367, 1024, 39, 6, 1, false⟩,
   ⟨10367, 10623, 1024, 38, 9, 1, false⟩, ⟨10623, 10879, 1024, 38, 8, 1, false⟩,
   ⟨10879, 11135, 1024, 38, 7, 1, false⟩, ⟨11135, 11391, 1024, 38, 7, 1, false⟩,
   ⟨11391, 11647, 1024, 37, 7, 1, false⟩, ⟨11647, 11903, 1024, 37, 6, 1, false⟩,
   ⟨11903, 12159, 1024, 37, 6, 1, false⟩, ⟨12159, 12415, 1024, 37, 5, 1, false⟩,
   ⟨12415, 12671, 1024, 36, 5, 1, false⟩, ⟨12671, 12927, 1024, 36, 5, 1, false⟩,
   ⟨12927, 13183, 1024, 36, 5, 1, false⟩, ⟨13183, 13439, 1024, 36, 5, 1, false⟩,
   ⟨13439, 13695, 1024, 35, 5, 1, false⟩, ⟨13695, 13951, 1024, 35, 5, 1, false⟩,
   ⟨13951, 14463, 1024, 35, 9, 1, false⟩, ⟨14463, 14975, 1024, 34, 7, 1, false⟩,
   ⟨14975, 15487, 1024, 34, 6, 1, false⟩, ⟨15487, 15999, 1024, 33, 5, 1, false⟩,
   ⟨15999, 16511, 1024, 33, 5, 1, false⟩, ⟨16511, 17023, 1024, 32, 5, 1, false⟩,
   ⟨17023, 17535, 1024, 32, 5, 1, false⟩, ⟨17535, 18047, 1024, 31, 5, 1, false⟩,
   ⟨18047, 18559, 1024, 31, 5, 1, false⟩, ⟨18559, 19071, 1024, 30, 4, 1, false⟩,
   ⟨19071, 19583, 1024, 30, 6, 0, false⟩, ⟨19583, 20095, 1024, 29, 5, 0, false⟩,
   ⟨20095, 21119, 1024, 29, 7, 1, false⟩, ⟨21119, 22143, 1024, 28, 5, 1, false⟩,
   ⟨22143, 23167, 1024, 27, 5, 1, false⟩, ⟨23167, 24191, 1024, 26, 5, 0, false⟩,
   ⟨24191, 25215, 1024, 25, 5, 0, false⟩, ⟨25215, 26239, 1024, 24, 5, 0, false⟩,
   ⟨26239, 27263, 1024, 23, 5, 0, false⟩, ⟨27263, 28287, 1024, 22, 4, 0, false⟩,
   ⟨28287, 29311, 1024, 21, 4, 0, false⟩, ⟨29311, 30335, 1024, 20, 4, 0, false⟩,
   ⟨30335, 31359, 1024, 19, 4, 0, false⟩, ⟨31359, 32383, 1024, 18, 4, 0, false⟩,
   ⟨32383, 34431, 1024, 17, 6, 1, false⟩, ⟨34431, 36479, 1024, 15, 5, 0, false⟩,
   ⟨36479, 38527, 1024, 13, 5, 0, false⟩, ⟨38527, 40575, 1024, 11, 5, 0, false⟩,
   ⟨40575, 42623, 1024, 9, 5, 0, false⟩, ⟨42623, 44671, 1024, 7, 4, 0, false⟩,
   ⟨44671, 46719, 1024, 5, 4, 0, false⟩, ⟨46719, 49152, 1024, 3, 3, 0, false⟩]
def pcp104_od2_s1_boxes : List OddFastBox :=
  pcp104_od2_s1_boxes_c0 ++ pcp104_od2_s1_boxes_c1
private theorem pcp104_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp104_pPos pcp104_pNeg pcp104_pPosCol pcp104_pNegCol
      4096 4108 10785 10830 8000 2 48 1 49152 1024
      8831 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp104_pPos pcp104_pNeg pcp104_pPosCol pcp104_pNegCol
      4096 4108 10785 10830 8000 2 48 1 49152 1024
      4785 1024 (pcp104_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_59 <|
  hr
private theorem pcp104_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp104_pPos pcp104_pNeg pcp104_pPosCol pcp104_pNegCol
      4096 4108 10785 10830 8000 2 48 1 49152 1024
      8831 1024 pcp104_od2_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od2_s1_117 <|
  checkOddSegFast_nil (by decide)
theorem pcp104_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp104_pPos pcp104_pNeg pcp104_pPosCol pcp104_pNegCol
      4096 4108 10785 10830 8000 2 48 1 49152 1024
      4785 1024 pcp104_od2_s1_boxes = true :=
  pcp104_od2_s1_ok_s0 <|
  pcp104_od2_s1_ok_last

theorem pcp104_od2_s1 :
    OnRect 4096 4108 10785 10830 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp104_alpha 48 1 2
        4785 1024 49152 1024) :=
  pcp104_oddSeg 2 4785 1024 (by decide) 49152 1024 (by decide)
    pcp104_od2_s1_boxes rfl pcp104_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
