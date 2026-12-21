/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP102Core

/-!
# Parent Odd Continuum Chunk 2 for `[1027/2000,103/200]x[2169/1600,1089/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp102_od2_s0_0 :
    pcp102_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od2_s0_1 :
    pcp102_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od2_s0_2 :
    pcp102_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od2_s0_3 :
    pcp102_odBoxOk 2
      ⟨51, 52, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od2_s0_4 :
    pcp102_odBoxOk 2
      ⟨52, 53, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od2_s0_5 :
    pcp102_odBoxOk 2
      ⟨106, 107, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od2_s0_6 :
    pcp102_odBoxOk 2
      ⟨107, 108, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od2_s0_7 :
    pcp102_odBoxOk 2
      ⟨108, 109, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od2_s0_8 :
    pcp102_odBoxOk 2
      ⟨109, 110, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od2_s0_9 :
    pcp102_odBoxOk 2
      ⟨110, 111, 32, 45, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp102_od2_s0_10 :
    pcp102_odBoxOk 2
      ⟨222, 223, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od2_s0_11 :
    pcp102_odBoxOk 2
      ⟨223, 224, 64, 45, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp102_od2_s0_12 :
    pcp102_odBoxOk 2
      ⟨3584, 3585, 1024, 51, 17, 2, false⟩ = true := by
  decide +kernel
def pcp102_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 10, 1, true⟩, ⟨49, 50, 16, 45, 11, 1, true⟩, ⟨50, 51, 16, 45, 11, 1, true⟩,
   ⟨51, 52, 16, 45, 12, 1, true⟩, ⟨52, 53, 16, 45, 13, 1, true⟩, ⟨106, 107, 32, 45, 12, 1, true⟩,
   ⟨107, 108, 32, 45, 12, 1, true⟩, ⟨108, 109, 32, 45, 13, 1, true⟩,
   ⟨109, 110, 32, 45, 13, 1, true⟩, ⟨110, 111, 32, 45, 14, 4, true⟩,
   ⟨222, 223, 64, 45, 15, 1, true⟩, ⟨223, 224, 64, 45, 15, 4, true⟩,
   ⟨3584, 3585, 1024, 51, 17, 2, false⟩]
theorem pcp102_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 2 48 1 3585 1024 48 16 pcp102_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp102_od2_s0 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 2
        48 16 3585 1024) :=
  pcp102_oddSeg 2 48 16 (by decide) 3585 1024 (by decide)
    pcp102_od2_s0_boxes rfl pcp102_od2_s0_ok

theorem pcp102_od2_s1_0 :
    pcp102_odBoxOk 2
      ⟨4817, 4819, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_1 :
    pcp102_odBoxOk 2
      ⟨4819, 4823, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_2 :
    pcp102_odBoxOk 2
      ⟨4823, 4831, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_3 :
    pcp102_odBoxOk 2
      ⟨4831, 4847, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_4 :
    pcp102_odBoxOk 2
      ⟨4847, 4863, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_5 :
    pcp102_odBoxOk 2
      ⟨4863, 4879, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_6 :
    pcp102_odBoxOk 2
      ⟨4879, 4895, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_7 :
    pcp102_odBoxOk 2
      ⟨4895, 4911, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_8 :
    pcp102_odBoxOk 2
      ⟨4911, 4927, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_9 :
    pcp102_odBoxOk 2
      ⟨4927, 4959, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_10 :
    pcp102_odBoxOk 2
      ⟨4959, 4991, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_11 :
    pcp102_odBoxOk 2
      ⟨4991, 5023, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_12 :
    pcp102_odBoxOk 2
      ⟨5023, 5055, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_13 :
    pcp102_odBoxOk 2
      ⟨5055, 5087, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_14 :
    pcp102_odBoxOk 2
      ⟨5087, 5119, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_15 :
    pcp102_odBoxOk 2
      ⟨5119, 5151, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_16 :
    pcp102_odBoxOk 2
      ⟨5151, 5183, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_17 :
    pcp102_odBoxOk 2
      ⟨5183, 5215, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_18 :
    pcp102_odBoxOk 2
      ⟨5215, 5247, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_19 :
    pcp102_odBoxOk 2
      ⟨5247, 5279, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_20 :
    pcp102_odBoxOk 2
      ⟨5279, 5311, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_21 :
    pcp102_odBoxOk 2
      ⟨5311, 5343, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_22 :
    pcp102_odBoxOk 2
      ⟨5343, 5375, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_23 :
    pcp102_odBoxOk 2
      ⟨5375, 5407, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_24 :
    pcp102_odBoxOk 2
      ⟨5407, 5439, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_25 :
    pcp102_odBoxOk 2
      ⟨5439, 5471, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_26 :
    pcp102_odBoxOk 2
      ⟨5471, 5503, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_27 :
    pcp102_odBoxOk 2
      ⟨5503, 5567, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_28 :
    pcp102_odBoxOk 2
      ⟨5567, 5631, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_29 :
    pcp102_odBoxOk 2
      ⟨5631, 5695, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_30 :
    pcp102_odBoxOk 2
      ⟨5695, 5759, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_31 :
    pcp102_odBoxOk 2
      ⟨5759, 5823, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_32 :
    pcp102_odBoxOk 2
      ⟨5823, 5887, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_33 :
    pcp102_odBoxOk 2
      ⟨5887, 5951, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_34 :
    pcp102_odBoxOk 2
      ⟨5951, 6015, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_35 :
    pcp102_odBoxOk 2
      ⟨6015, 6079, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_36 :
    pcp102_odBoxOk 2
      ⟨6079, 6143, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_37 :
    pcp102_odBoxOk 2
      ⟨6143, 6207, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_38 :
    pcp102_odBoxOk 2
      ⟨6207, 6271, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_39 :
    pcp102_odBoxOk 2
      ⟨6271, 6335, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_40 :
    pcp102_odBoxOk 2
      ⟨6335, 6399, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_41 :
    pcp102_odBoxOk 2
      ⟨6399, 6463, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_42 :
    pcp102_odBoxOk 2
      ⟨6463, 6527, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_43 :
    pcp102_odBoxOk 2
      ⟨6527, 6591, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_44 :
    pcp102_odBoxOk 2
      ⟨6591, 6655, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_45 :
    pcp102_odBoxOk 2
      ⟨6655, 6719, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_46 :
    pcp102_odBoxOk 2
      ⟨6719, 6783, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_47 :
    pcp102_odBoxOk 2
      ⟨6783, 6847, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_48 :
    pcp102_odBoxOk 2
      ⟨6847, 6911, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_49 :
    pcp102_odBoxOk 2
      ⟨6911, 6975, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_50 :
    pcp102_odBoxOk 2
      ⟨6975, 7039, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_51 :
    pcp102_odBoxOk 2
      ⟨7039, 7103, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_52 :
    pcp102_odBoxOk 2
      ⟨7103, 7167, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_53 :
    pcp102_odBoxOk 2
      ⟨7167, 7231, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_54 :
    pcp102_odBoxOk 2
      ⟨7231, 7295, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_55 :
    pcp102_odBoxOk 2
      ⟨7295, 7359, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_56 :
    pcp102_odBoxOk 2
      ⟨7359, 7423, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_57 :
    pcp102_odBoxOk 2
      ⟨7423, 7487, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_58 :
    pcp102_odBoxOk 2
      ⟨7487, 7551, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_59 :
    pcp102_odBoxOk 2
      ⟨7551, 7615, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_60 :
    pcp102_odBoxOk 2
      ⟨7615, 7679, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_61 :
    pcp102_odBoxOk 2
      ⟨7679, 7743, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_62 :
    pcp102_odBoxOk 2
      ⟨7743, 7807, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_63 :
    pcp102_odBoxOk 2
      ⟨7807, 7871, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_64 :
    pcp102_odBoxOk 2
      ⟨7871, 7935, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_65 :
    pcp102_odBoxOk 2
      ⟨7935, 7999, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_66 :
    pcp102_odBoxOk 2
      ⟨7999, 8063, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_67 :
    pcp102_odBoxOk 2
      ⟨8063, 8127, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_68 :
    pcp102_odBoxOk 2
      ⟨8127, 8191, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_69 :
    pcp102_odBoxOk 2
      ⟨8191, 8255, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_70 :
    pcp102_odBoxOk 2
      ⟨8255, 8383, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_71 :
    pcp102_odBoxOk 2
      ⟨8383, 8511, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_72 :
    pcp102_odBoxOk 2
      ⟨8511, 8639, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_73 :
    pcp102_odBoxOk 2
      ⟨8639, 8767, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_74 :
    pcp102_odBoxOk 2
      ⟨8767, 8895, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_75 :
    pcp102_odBoxOk 2
      ⟨8895, 9023, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_76 :
    pcp102_odBoxOk 2
      ⟨9023, 9151, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_77 :
    pcp102_odBoxOk 2
      ⟨9151, 9279, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_78 :
    pcp102_odBoxOk 2
      ⟨9279, 9407, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_79 :
    pcp102_odBoxOk 2
      ⟨9407, 9535, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_80 :
    pcp102_odBoxOk 2
      ⟨9535, 9663, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_81 :
    pcp102_odBoxOk 2
      ⟨9663, 9791, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_82 :
    pcp102_odBoxOk 2
      ⟨9791, 9919, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_83 :
    pcp102_odBoxOk 2
      ⟨9919, 10047, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_84 :
    pcp102_odBoxOk 2
      ⟨10047, 10175, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_85 :
    pcp102_odBoxOk 2
      ⟨10175, 10431, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_86 :
    pcp102_odBoxOk 2
      ⟨10431, 10687, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_87 :
    pcp102_odBoxOk 2
      ⟨10687, 10943, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_88 :
    pcp102_odBoxOk 2
      ⟨10943, 11199, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_89 :
    pcp102_odBoxOk 2
      ⟨11199, 11455, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_90 :
    pcp102_odBoxOk 2
      ⟨11455, 11711, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_91 :
    pcp102_odBoxOk 2
      ⟨11711, 11967, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_92 :
    pcp102_odBoxOk 2
      ⟨11967, 12223, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_93 :
    pcp102_odBoxOk 2
      ⟨12223, 12479, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_94 :
    pcp102_odBoxOk 2
      ⟨12479, 12735, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_95 :
    pcp102_odBoxOk 2
      ⟨12735, 12991, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_96 :
    pcp102_odBoxOk 2
      ⟨12991, 13247, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_97 :
    pcp102_odBoxOk 2
      ⟨13247, 13759, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_98 :
    pcp102_odBoxOk 2
      ⟨13759, 14271, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_99 :
    pcp102_odBoxOk 2
      ⟨14271, 14783, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_100 :
    pcp102_odBoxOk 2
      ⟨14783, 15295, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_101 :
    pcp102_odBoxOk 2
      ⟨15295, 15807, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_102 :
    pcp102_odBoxOk 2
      ⟨15807, 16319, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_103 :
    pcp102_odBoxOk 2
      ⟨16319, 16831, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_104 :
    pcp102_odBoxOk 2
      ⟨16831, 17343, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_105 :
    pcp102_odBoxOk 2
      ⟨17343, 17855, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_106 :
    pcp102_odBoxOk 2
      ⟨17855, 18367, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_107 :
    pcp102_odBoxOk 2
      ⟨18367, 18879, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_108 :
    pcp102_odBoxOk 2
      ⟨18879, 19903, 1024, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_109 :
    pcp102_odBoxOk 2
      ⟨19903, 20927, 1024, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_110 :
    pcp102_odBoxOk 2
      ⟨20927, 21951, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_111 :
    pcp102_odBoxOk 2
      ⟨21951, 22975, 1024, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_112 :
    pcp102_odBoxOk 2
      ⟨22975, 23999, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_113 :
    pcp102_odBoxOk 2
      ⟨23999, 25023, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_114 :
    pcp102_odBoxOk 2
      ⟨25023, 26047, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_115 :
    pcp102_odBoxOk 2
      ⟨26047, 27071, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_116 :
    pcp102_odBoxOk 2
      ⟨27071, 28095, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_117 :
    pcp102_odBoxOk 2
      ⟨28095, 29119, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_118 :
    pcp102_odBoxOk 2
      ⟨29119, 31167, 1024, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_119 :
    pcp102_odBoxOk 2
      ⟨31167, 33215, 1024, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_120 :
    pcp102_odBoxOk 2
      ⟨33215, 35263, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_121 :
    pcp102_odBoxOk 2
      ⟨35263, 37311, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_122 :
    pcp102_odBoxOk 2
      ⟨37311, 39359, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_123 :
    pcp102_odBoxOk 2
      ⟨39359, 41407, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_124 :
    pcp102_odBoxOk 2
      ⟨41407, 43455, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_125 :
    pcp102_odBoxOk 2
      ⟨43455, 45503, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od2_s1_126 :
    pcp102_odBoxOk 2
      ⟨45503, 49152, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp102_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨4817, 4819, 1024, 50, 14, 1, false⟩, ⟨4819, 4823, 1024, 50, 14, 1, false⟩,
   ⟨4823, 4831, 1024, 44, 14, 1, false⟩, ⟨4831, 4847, 1024, 44, 15, 1, false⟩,
   ⟨4847, 4863, 1024, 44, 13, 1, false⟩, ⟨4863, 4879, 1024, 44, 13, 1, false⟩,
   ⟨4879, 4895, 1024, 44, 13, 1, false⟩, ⟨4895, 4911, 1024, 44, 13, 1, false⟩,
   ⟨4911, 4927, 1024, 44, 12, 1, false⟩, ⟨4927, 4959, 1024, 44, 15, 1, false⟩,
   ⟨4959, 4991, 1024, 44, 13, 1, false⟩, ⟨4991, 5023, 1024, 44, 13, 1, false⟩,
   ⟨5023, 5055, 1024, 44, 12, 1, false⟩, ⟨5055, 5087, 1024, 44, 12, 1, false⟩,
   ⟨5087, 5119, 1024, 44, 11, 1, false⟩, ⟨5119, 5151, 1024, 44, 11, 1, false⟩,
   ⟨5151, 5183, 1024, 43, 11, 1, false⟩, ⟨5183, 5215, 1024, 43, 11, 1, false⟩,
   ⟨5215, 5247, 1024, 43, 11, 1, false⟩, ⟨5247, 5279, 1024, 43, 11, 1, false⟩,
   ⟨5279, 5311, 1024, 43, 11, 1, false⟩, ⟨5311, 5343, 1024, 43, 11, 1, false⟩,
   ⟨5343, 5375, 1024, 43, 11, 1, false⟩, ⟨5375, 5407, 1024, 43, 11, 1, false⟩,
   ⟨5407, 5439, 1024, 43, 10, 1, false⟩, ⟨5439, 5471, 1024, 43, 10, 1, false⟩,
   ⟨5471, 5503, 1024, 43, 10, 1, false⟩, ⟨5503, 5567, 1024, 43, 13, 1, false⟩,
   ⟨5567, 5631, 1024, 43, 12, 1, false⟩, ⟨5631, 5695, 1024, 43, 11, 1, false⟩,
   ⟨5695, 5759, 1024, 43, 11, 1, false⟩, ⟨5759, 5823, 1024, 43, 11, 1, false⟩,
   ⟨5823, 5887, 1024, 43, 11, 1, false⟩, ⟨5887, 5951, 1024, 43, 11, 1, false⟩,
   ⟨5951, 6015, 1024, 43, 11, 1, false⟩, ⟨6015, 6079, 1024, 43, 10, 1, false⟩,
   ⟨6079, 6143, 1024, 43, 10, 1, false⟩, ⟨6143, 6207, 1024, 43, 10, 1, false⟩,
   ⟨6207, 6271, 1024, 42, 10, 1, false⟩, ⟨6271, 6335, 1024, 42, 10, 1, false⟩,
   ⟨6335, 6399, 1024, 42, 10, 1, false⟩, ⟨6399, 6463, 1024, 42, 10, 1, false⟩,
   ⟨6463, 6527, 1024, 42, 10, 1, false⟩, ⟨6527, 6591, 1024, 42, 10, 1, false⟩,
   ⟨6591, 6655, 1024, 42, 9, 1, false⟩, ⟨6655, 6719, 1024, 42, 9, 1, false⟩,
   ⟨6719, 6783, 1024, 42, 9, 1, false⟩, ⟨6783, 6847, 1024, 42, 9, 1, false⟩,
   ⟨6847, 6911, 1024, 42, 9, 1, false⟩, ⟨6911, 6975, 1024, 42, 9, 1, false⟩,
   ⟨6975, 7039, 1024, 42, 9, 1, false⟩, ⟨7039, 7103, 1024, 42, 9, 1, false⟩,
   ⟨7103, 7167, 1024, 42, 9, 1, false⟩, ⟨7167, 7231, 1024, 42, 9, 1, false⟩,
   ⟨7231, 7295, 1024, 41, 9, 1, false⟩, ⟨7295, 7359, 1024, 41, 9, 1, false⟩,
   ⟨7359, 7423, 1024, 41, 9, 1, false⟩, ⟨7423, 7487, 1024, 41, 9, 1, false⟩,
   ⟨7487, 7551, 1024, 41, 9, 1, false⟩, ⟨7551, 7615, 1024, 41, 9, 1, false⟩]
def pcp102_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨7615, 7679, 1024, 41, 9, 1, false⟩, ⟨7679, 7743, 1024, 41, 9, 1, false⟩,
   ⟨7743, 7807, 1024, 41, 9, 1, false⟩, ⟨7807, 7871, 1024, 41, 9, 1, false⟩,
   ⟨7871, 7935, 1024, 41, 8, 1, false⟩, ⟨7935, 7999, 1024, 41, 8, 1, false⟩,
   ⟨7999, 8063, 1024, 41, 8, 1, false⟩, ⟨8063, 8127, 1024, 41, 8, 1, false⟩,
   ⟨8127, 8191, 1024, 41, 8, 1, false⟩, ⟨8191, 8255, 1024, 41, 7, 1, false⟩,
   ⟨8255, 8383, 1024, 40, 11, 1, false⟩, ⟨8383, 8511, 1024, 40, 9, 1, false⟩,
   ⟨8511, 8639, 1024, 40, 9, 1, false⟩, ⟨8639, 8767, 1024, 40, 9, 1, false⟩,
   ⟨8767, 8895, 1024, 40, 8, 1, false⟩, ⟨8895, 9023, 1024, 40, 8, 1, false⟩,
   ⟨9023, 9151, 1024, 40, 7, 1, false⟩, ⟨9151, 9279, 1024, 40, 7, 1, false⟩,
   ⟨9279, 9407, 1024, 39, 7, 1, false⟩, ⟨9407, 9535, 1024, 39, 7, 1, false⟩,
   ⟨9535, 9663, 1024, 39, 7, 1, false⟩, ⟨9663, 9791, 1024, 39, 7, 1, false⟩,
   ⟨9791, 9919, 1024, 39, 7, 1, false⟩, ⟨9919, 10047, 1024, 39, 7, 1, false⟩,
   ⟨10047, 10175, 1024, 39, 6, 1, false⟩, ⟨10175, 10431, 1024, 39, 9, 1, false⟩,
   ⟨10431, 10687, 1024, 38, 7, 1, false⟩, ⟨10687, 10943, 1024, 38, 7, 1, false⟩,
   ⟨10943, 11199, 1024, 38, 7, 1, false⟩, ⟨11199, 11455, 1024, 38, 7, 1, false⟩,
   ⟨11455, 11711, 1024, 37, 6, 1, false⟩, ⟨11711, 11967, 1024, 37, 6, 1, false⟩,
   ⟨11967, 12223, 1024, 37, 5, 1, false⟩, ⟨12223, 12479, 1024, 37, 5, 1, false⟩,
   ⟨12479, 12735, 1024, 36, 5, 1, false⟩, ⟨12735, 12991, 1024, 36, 5, 1, false⟩,
   ⟨12991, 13247, 1024, 36, 5, 1, false⟩, ⟨13247, 13759, 1024, 36, 8, 1, false⟩,
   ⟨13759, 14271, 1024, 35, 7, 1, false⟩, ⟨14271, 14783, 1024, 35, 6, 1, false⟩,
   ⟨14783, 15295, 1024, 34, 5, 1, false⟩, ⟨15295, 15807, 1024, 34, 5, 1, false⟩,
   ⟨15807, 16319, 1024, 33, 5, 1, false⟩, ⟨16319, 16831, 1024, 33, 5, 1, false⟩,
   ⟨16831, 17343, 1024, 32, 5, 1, false⟩, ⟨17343, 17855, 1024, 32, 5, 1, false⟩,
   ⟨17855, 18367, 1024, 31, 5, 1, false⟩, ⟨18367, 18879, 1024, 31, 5, 1, false⟩,
   ⟨18879, 19903, 1024, 30, 7, 1, false⟩, ⟨19903, 20927, 1024, 29, 6, 1, false⟩,
   ⟨20927, 21951, 1024, 28, 5, 1, false⟩, ⟨21951, 22975, 1024, 27, 6, 0, false⟩,
   ⟨22975, 23999, 1024, 26, 5, 0, false⟩, ⟨23999, 25023, 1024, 25, 5, 0, false⟩,
   ⟨25023, 26047, 1024, 24, 5, 0, false⟩, ⟨26047, 27071, 1024, 23, 5, 0, false⟩,
   ⟨27071, 28095, 1024, 22, 4, 0, false⟩, ⟨28095, 29119, 1024, 21, 4, 0, false⟩,
   ⟨29119, 31167, 1024, 20, 7, 1, false⟩, ⟨31167, 33215, 1024, 18, 6, 0, false⟩]
def pcp102_od2_s1_boxes_c2 : List OddFastBox :=
  [⟨33215, 35263, 1024, 16, 5, 0, false⟩, ⟨35263, 37311, 1024, 14, 5, 0, false⟩,
   ⟨37311, 39359, 1024, 12, 5, 0, false⟩, ⟨39359, 41407, 1024, 10, 5, 0, false⟩,
   ⟨41407, 43455, 1024, 8, 4, 0, false⟩, ⟨43455, 45503, 1024, 6, 4, 0, false⟩,
   ⟨45503, 49152, 1024, 4, 4, 0, false⟩]
def pcp102_od2_s1_boxes : List OddFastBox :=
  pcp102_od2_s1_boxes_c0 ++ pcp102_od2_s1_boxes_c1 ++ pcp102_od2_s1_boxes_c2
private theorem pcp102_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 2 48 1 49152 1024
      7615 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 2 48 1 49152 1024
      4817 1024 (pcp102_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_59 <|
  hr
private theorem pcp102_od2_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 2 48 1 49152 1024
      33215 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 2 48 1 49152 1024
      7615 1024 (pcp102_od2_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_119 <|
  hr
private theorem pcp102_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 2 48 1 49152 1024
      33215 1024 pcp102_od2_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od2_s1_126 <|
  checkOddSegFast_nil (by decide)
theorem pcp102_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 2 48 1 49152 1024
      4817 1024 pcp102_od2_s1_boxes = true :=
  pcp102_od2_s1_ok_s0 <|
  pcp102_od2_s1_ok_s1 <|
  pcp102_od2_s1_ok_last

theorem pcp102_od2_s1 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 2
        4817 1024 49152 1024) :=
  pcp102_oddSeg 2 4817 1024 (by decide) 49152 1024 (by decide)
    pcp102_od2_s1_boxes rfl pcp102_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
